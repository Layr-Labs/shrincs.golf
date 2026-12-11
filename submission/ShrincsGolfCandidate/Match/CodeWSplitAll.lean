import ShrincsGolfCandidate.Match.CodeWSheetSplit
import ShrincsGolfCandidate.Match.CodeWPairAll
import ShrincsGolfCandidate.Match.CodeWSplitThy
import ShrincsGolfCandidate.Match.CodeWSL13_16
import ShrincsGolfCandidate.Match.CodeWSL17_19
import ShrincsGolfCandidate.Match.CodeWSL20_22
import ShrincsGolfCandidate.Match.CodeWSL23
import ShrincsGolfCandidate.Match.CodeWSL24
import ShrincsGolfCandidate.Match.CodeWSL25
import ShrincsGolfCandidate.Match.CodeWSL26
import ShrincsGolfCandidate.Match.CodeWSL27
import ShrincsGolfCandidate.Match.CodeWSL28
/-! # Combined `B-FRAC` + `B2-AMGM` split certificate (`table_split_all`). -/
set_option maxRecDepth 1000000
namespace PWK
open ShrincsGolfCandidate.CodeW

private theorem pu0_eq : ∀ q ≤ 12, Sheet.at2 SheetSplit.Pu 0 q = Sheet.at2 Sheet.Pu 0 q := by decide
private theorem pu1_eq : ∀ q ≤ 28, Sheet.at2 SheetSplit.Pu 1 q = Sheet.at2 Sheet.Pu 1 q := by decide
private theorem pu2_eq : ∀ q ≤ 28, Sheet.at2 SheetSplit.Pu 2 q = Sheet.at2 Sheet.Pu 2 q := by decide

theorem table_split_all :
    (∀ q ≤ 28, SplitLe 16 q (Sheet.at2 SheetSplit.Hc 0 q / 2 ^ 140) (Sheet.at2 SheetSplit.Lc 0 q / 2 ^ 165) (Sheet.at2 SheetSplit.Pu 0 q / 2 ^ 320)) ∧
    (∀ q ≤ 28, SplitLe 32 q (Sheet.at2 SheetSplit.Hc 1 q / 2 ^ 140) (Sheet.at2 SheetSplit.Lc 1 q / 2 ^ 165) (Sheet.at2 SheetSplit.Pu 1 q / 2 ^ 320)) ∧
    (∀ q ≤ 28, SplitLe 64 q (Sheet.at2 SheetSplit.Hc 2 q / 2 ^ 140) (Sheet.at2 SheetSplit.Lc 2 q / 2 ^ 165) (Sheet.at2 SheetSplit.Pu 2 q / 2 ^ 320)) := by
  have hPair := table_pair_all
  refine ⟨fun q hq => ?_, fun q hq => ?_, fun q hq => ?_⟩
  · rcases Nat.lt_or_ge q 13 with h13 | h13
    · rw [pu0_eq q (by omega)]
      rcases Nat.lt_or_ge q 2 with h2 | h2
      · exact SplitLe.of_path_pair (PWF.all01 q (by omega)).1 (hPair.1 q hq)
      · exact (PWF.all28_frac q h2 hq).1.to_split_of_pair (hPair.1 q hq)
    · interval_cases q
      · exact PWP.splitLe_of_light PWF.c16 (by decide) (by decide) (by decide) PWE.hD_frac PWE.ht_frac.1 PWE.MB13a ckVL13 P512V.Lr_ok P512V.L0_all (PWF.all28_frac 13 (by omega) (by omega)).1 (PWE.lo16_13 (Fintype.card_fin 13)) (certL_of_ldG1 (by decide) (Or.inl rfl) (Or.inl ⟨rfl, rfl⟩) R13L.ldL) (by decide +kernel)
      · exact PWP.splitLe_of_light PWF.c16 (by decide) (by decide) (by decide) PWE.hD_frac PWE.ht_frac.1 PWE.MB14a ckVL14 P512V.Lr_ok P512V.L0_all (PWF.all28_frac 14 (by omega) (by omega)).1 (PWE.lo16_14 (Fintype.card_fin 14)) (certL_of_ldG1 (by decide) (Or.inl rfl) (Or.inl ⟨rfl, rfl⟩) R14L.ldL) (by decide +kernel)
      · exact PWP.splitLe_of_light PWF.c16 (by decide) (by decide) (by decide) PWE.hD_frac PWE.ht_frac.1 PWE.MB15a ckVL15 P512V.Lr_ok P512V.L0_all (PWF.all28_frac 15 (by omega) (by omega)).1 (PWE.lo16_15 (Fintype.card_fin 15)) (certL_of_ldG1 (by decide) (Or.inl rfl) (Or.inl ⟨rfl, rfl⟩) R15L.ldL) (by decide +kernel)
      · exact PWP.splitLe_of_light PWF.c16 (by decide) (by decide) (by decide) PWE.hD_frac PWE.ht_frac.1 PWE.MB16a ckVL16 P512V.Lr_ok P512V.L0_all (PWF.all28_frac 16 (by omega) (by omega)).1 (PWE.lo16_16 (Fintype.card_fin 16)) (certL_of_ldG1 (by decide) (Or.inl rfl) (Or.inl ⟨rfl, rfl⟩) R16L.ldL) (by decide +kernel)
      · exact PWP.splitLe_of_light PWF.c16 (by decide) (by decide) (by decide) PWE.hD_frac PWE.ht_frac.1 PWE.MB17a ckVL17 P512V.Lr_ok P512V.L0_all (PWF.all28_frac 17 (by omega) (by omega)).1 (PWE.lo16_17 (Fintype.card_fin 17)) (certL_of_ldG1 (by decide) (Or.inl rfl) (Or.inl ⟨rfl, rfl⟩) R17L.ldL) (by decide +kernel)
      · exact PWP.splitLe_of_light PWF.c16 (by decide) (by decide) (by decide) PWE.hD_frac PWE.ht_frac.1 PWE.MB18a ckVL18 P512V.Lr_ok P512V.L0_all (PWF.all28_frac 18 (by omega) (by omega)).1 (PWE.lo16_18 (Fintype.card_fin 18)) (certL_of_ldG1 (by decide) (Or.inl rfl) (Or.inl ⟨rfl, rfl⟩) R18L.ldL) (by decide +kernel)
      · exact PWP.splitLe_of_light PWF.c16 (by decide) (by decide) (by decide) PWE.hD_frac PWE.ht_frac.1 PWE.MB19a ckVL19 P512V.Lr_ok P512V.L0_all (PWF.all28_frac 19 (by omega) (by omega)).1 (PWE.lo16_19 (Fintype.card_fin 19)) (certL_of_ldG1 (by decide) (Or.inl rfl) (Or.inl ⟨rfl, rfl⟩) R19L.ldL) (by decide +kernel)
      · exact PWP.splitLe_of_light PWF.c16 (by decide) (by decide) (by decide) PWE.hD_frac PWE.ht_frac.1 PWE.MB20a ckVL20 P512V.Lr_ok P512V.L0_all (PWF.all28_frac 20 (by omega) (by omega)).1 (PWE.lo16_20 (Fintype.card_fin 20)) (certL_of_ldG1 (by decide) (Or.inl rfl) (Or.inl ⟨rfl, rfl⟩) R20L.ldL) (by decide +kernel)
      · exact PWP.splitLe_of_light PWF.c16 (by decide) (by decide) (by decide) PWE.hD_frac PWE.ht_frac.1 PWE.MB21a ckVL21 P512V.Lr_ok P512V.L0_all (PWF.all28_frac 21 (by omega) (by omega)).1 (PWE.lo16_21 (Fintype.card_fin 21)) (certL_of_ldG1 (by decide) (Or.inl rfl) (Or.inl ⟨rfl, rfl⟩) R21L.ldL) (by decide +kernel)
      · exact PWP.splitLe_of_light PWF.c16 (by decide) (by decide) (by decide) PWE.hD_frac PWE.ht_frac.1 PWE.MB22a ckVL22 P512V.Lr_ok P512V.L0_all (PWF.all28_frac 22 (by omega) (by omega)).1 (PWE.lo16_22 (Fintype.card_fin 22)) (certL_of_ldG1 (by decide) (Or.inl rfl) (Or.inl ⟨rfl, rfl⟩) R22L.ldL) (by decide +kernel)
      · exact PWP.splitLe_of_light PWF.c16 (by decide) (by decide) (by decide) PWE.hD_frac PWE.ht_frac.1 PWE.MB23a ckVL23 P512V.Lr_ok P512V.L0_all (PWF.all28_frac 23 (by omega) (by omega)).1 (PWE.lo16_23 (Fintype.card_fin 23)) (certL_of_ldG1 (by decide) (Or.inl rfl) (Or.inl ⟨rfl, rfl⟩) R23L.ldL) (by decide +kernel)
      · exact PWP.splitLe_of_light PWF.c16 (by decide) (by decide) (by decide) PWE.hD_frac PWE.ht_frac.1 PWE.MB24a ckVL24 P512V.Lr_ok P512V.L0_all (PWF.all28_frac 24 (by omega) (by omega)).1 (PWE.lo16_24 (Fintype.card_fin 24)) (certL_of_ldG1 (by decide) (Or.inl rfl) (Or.inl ⟨rfl, rfl⟩) R24L.ldL) (by decide +kernel)
      · exact PWP.splitLe_of_light PWF.c16 (by decide) (by decide) (by decide) PWE.hD_frac PWE.ht_frac.1 PWE.MB25a ckVL25 P512V.Lr_ok P512V.L0_all (PWF.all28_frac 25 (by omega) (by omega)).1 (PWE.lo16_25 (Fintype.card_fin 25)) (certL_of_ldG1 (by decide) (Or.inl rfl) (Or.inl ⟨rfl, rfl⟩) R25L.ldL) (by decide +kernel)
      · exact PWP.splitLe_of_light PWF.c16 (by decide) (by decide) (by decide) PWE.hD_frac PWE.ht_frac.1 PWE.MB26a ckVL26 P512V.Lr_ok P512V.L0_all (PWF.all28_frac 26 (by omega) (by omega)).1 (PWE.lo16_26 (Fintype.card_fin 26)) (certL_of_ldG1 (by decide) (Or.inl rfl) (Or.inl ⟨rfl, rfl⟩) R26L.ldL) (by decide +kernel)
      · exact PWP.splitLe_of_light PWF.c16 (by decide) (by decide) (by decide) PWE.hD_frac PWE.ht_frac.1 PWE.MB27a ckVL27 P512V.Lr_ok P512V.L0_all (PWF.all28_frac 27 (by omega) (by omega)).1 (PWE.lo16_27 (Fintype.card_fin 27)) (certL_of_ldG1 (by decide) (Or.inl rfl) (Or.inl ⟨rfl, rfl⟩) R27L.ldL) (by decide +kernel)
      · exact PWP.splitLe_of_light PWF.c16 (by decide) (by decide) (by decide) PWE.hD_frac PWE.ht_frac.1 PWE.MB28a ckVL28 P512V.Lr_ok P512V.L0_all (PWF.all28_frac 28 (by omega) (by omega)).1 (PWE.lo16_28 (Fintype.card_fin 28)) (certL_of_ldG1 (by decide) (Or.inl rfl) (Or.inl ⟨rfl, rfl⟩) R28L.ldL) (by decide +kernel)
  · rw [pu1_eq q hq]
    rcases Nat.lt_or_ge q 2 with h | h
    · exact SplitLe.of_path_pair (PWF.all01 q (by omega)).2.1 (hPair.2.1 q hq)
    · exact (PWF.all28_frac q h hq).2.1.to_split_of_pair (hPair.2.1 q hq)
  · rw [pu2_eq q hq]
    rcases Nat.lt_or_ge q 2 with h | h
    · exact SplitLe.of_path_pair (PWF.all01 q (by omega)).2.2 (hPair.2.2 q hq)
    · exact (PWF.all28_frac q h hq).2.2.to_split_of_pair (hPair.2.2 q hq)

end PWK
