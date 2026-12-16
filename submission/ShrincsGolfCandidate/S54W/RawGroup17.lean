-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S54W.WideGroup17
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
namespace Pair54.Local11
open P512G P512K

open Fan

/-- Check consecutive load rows together. The same weight vector and kernel
are computed once per pair. Membership recovers either of the two rows. -/
theorem twoSlices16 {e d : ℕ} (W : List ℕ) (G : List T4) (C : List (List T4)) (T : P512K.T2)
    (base : ok0 8 512 28 Split.big e W = true)
    (small : ∀ i, i ≤ 3 →
      (let B := Split.big
       let R := Nat.pow B 29
       let S := Nat.pow P64 29
       let W' := mk W e R B
       let U := mk W e 0 0
       fL3 (kyU 8 29 W' U e d G C) fun K => fL (msW W' e) fun ms =>
         al (fun a => fL (rowT (cc 29 28 a) a ms K) fun l => al (fun b =>
           fN (Nat.mul (Nat.pow 512 (Nat.add a 2)) (Nat.pow 16384 (Nat.add a b))) fun den =>
           fN (get 0 l b) fun N => ck2 B P64 den R S (Nat.add a b) Q40 N (get 0 (get [] T a) b)) (cols 29 28 a)) [2*i,2*i+1]) = true)
    (large : (let B := Split.big
              let R := Nat.pow B 29
              let S := Nat.pow P64 29
              let W' := mk W e R B
              al (fun s => fN (Nat.pow 16384 s) fun den => fN (Nat.pow (sm W') s) fun N =>
                ck2 B P64 den R S s Q40 N (get 0 (get [] T 8) s)) (List.range 29)) = true) :
    chT 8 29 28 512 Split.big P64 Q40 W e d G C T = true := by
  apply slices16 W G C T base _ large
  intro a ha
  have v := small (a / 2) (by omega)
  dsimp only at v ⊢
  rw [fL3_eq, fL_eq] at v ⊢
  exact P512G.al_ok v a (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)

private theorem hcp_raw : (V4.ofList [6,6,7,5]).le 7 := by
  change 6 ≤ 7 ∧ 6 ≤ 7 ∧ 7 ≤ 7 ∧ 5 ≤ 7; decide

-- Reuse each generated grid locally. Only the shared lists are needed by the kernel.
run_cmd do
  let gB3 := gTBComp Split.ranks0 [6,6,7,5] 3
  Pair54.Split.proofTable `gB3 (gB3)
  let gC3 := gTCComp Split.ranks0 [6,6,7,5] 3
  Pair54.Split.proofTable `gC3 (gC3)
  Pair54.Split.proofTable `jointT1 (max13 (gnTComp sw1 1 3 gB3 gC3)
    (gnTComp sw1 1 3 (gTBComp Split.ranks1 [5,6,7,5] 3) (gTCComp Split.ranks1 [5,6,7,5] 3)))

private theorem gB3_eq_aux : gTB Split.ranks0 [6,6,7,5] 3 = gB3 :=
  (gTBA_eq Split.ranks0 [6,6,7,5] hcp_raw (by norm_num)).symm.trans (e5_eq _ _ (by decide +kernel))

theorem gB3parts (i : Nat) (hi : i < 8) :
    gAs Split.ranks0 [6,6,7,5] 3 (get [] (sbs (List.range 3)) i) = get [] gB3 i := by
  rw [← gB3_eq_aux]; exact (get_mp [] [] _ (sbs (List.range 3)) hi).symm

theorem gB3_eq : gTB Split.ranks0 [6,6,7,5] 3 = gB3 := gB3_eq_aux

theorem gC3_eq : gTC Split.ranks0 [6,6,7,5] 3 = gC3 :=
  (gTCA_eq Split.ranks0 [6,6,7,5] hcp_raw (by norm_num)).symm.trans (e6_eq _ _ (by decide +kernel))

theorem gok1 : chT 8 29 28 512 Split.big P64 Q40 sw1 1 3 gB3 gC3 jointT1 = true :=
  chT_of_fast3 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

theorem gleaf1 {T : ℕ → T2} (h : T 1 = jointT1) :
    leafTest16 Split.ranks0 [6,6,7,5] T 1 3 sw1 := by
  unfold leafTest16
  rw [gB3_eq,gC3_eq,h]
  exact gok1

run_cmd do
  let gB2 := gTBComp Split.ranks0 [6,6,7,5] 2
  Pair54.Split.proofTable `gB2 (gB2)
  let gC2 := gTCComp Split.ranks0 [6,6,7,5] 2
  Pair54.Split.proofTable `gC2 (gC2)
  Pair54.Split.proofTable `jointT2 (max13 (gnTComp sw2 2 2 gB2 gC2)
    (gnTComp sw2 2 2 (gTBComp Split.ranks1 [5,6,7,5] 2) (gTCComp Split.ranks1 [5,6,7,5] 2)))

private theorem gB2_eq_aux : gTB Split.ranks0 [6,6,7,5] 2 = gB2 :=
  (gTBA_eq Split.ranks0 [6,6,7,5] hcp_raw (by norm_num)).symm.trans (e5_eq _ _ (by decide +kernel))

theorem gB2parts (i : Nat) (hi : i < 4) :
    gAs Split.ranks0 [6,6,7,5] 2 (get [] (sbs (List.range 2)) i) = get [] gB2 i := by
  rw [← gB2_eq_aux]; exact (get_mp [] [] _ (sbs (List.range 2)) hi).symm

theorem gB2_eq : gTB Split.ranks0 [6,6,7,5] 2 = gB2 := gB2_eq_aux

theorem gC2_eq : gTC Split.ranks0 [6,6,7,5] 2 = gC2 :=
  (gTCA_eq Split.ranks0 [6,6,7,5] hcp_raw (by norm_num)).symm.trans (e6_eq _ _ (by decide +kernel))

theorem gok2 : chT 8 29 28 512 Split.big P64 Q40 sw2 2 2 gB2 gC2 jointT2 = true :=
  chT_of_fast3 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

theorem gleaf2 {T : ℕ → T2} (h : T 2 = jointT2) :
    leafTest16 Split.ranks0 [6,6,7,5] T 2 2 sw2 := by
  unfold leafTest16
  rw [gB2_eq,gC2_eq,h]
  exact gok2

run_cmd do
  let gB1 := gTBComp Split.ranks0 [6,6,7,5] 1
  Pair54.Split.proofTable `gB1 (gB1)
  let gC1 := gTCComp Split.ranks0 [6,6,7,5] 1
  Pair54.Split.proofTable `gC1 (gC1)
  Pair54.Split.proofTable `jointT4 (max13 (gnTComp sw4 4 1 gB1 gC1)
    (gnTComp sw4 4 1 (gTBComp Split.ranks1 [5,6,7,5] 1) (gTCComp Split.ranks1 [5,6,7,5] 1)))
  Pair54.Split.proofTable `jointT12 (max13 (gnTComp sw12 12 0 gB0 gC0)
    (gnTComp sw12 12 0 hB0 hC0))
  Pair54.Split.proofTable `jointT10 (max13 (gnTComp sw10 10 0 gB0 gC0)
    (gnTComp sw10 10 0 hB0 hC0))
  Pair54.Split.proofTable `jointT9 (max13 (gnTComp sw9 9 0 gB0 gC0)
    (gnTComp sw9 9 0 hB0 hC0))

private theorem gB1_eq_aux : gTB Split.ranks0 [6,6,7,5] 1 = gB1 :=
  (gTBA_eq Split.ranks0 [6,6,7,5] hcp_raw (by norm_num)).symm.trans (e5_eq _ _ (by decide +kernel))

theorem gB1parts (i : Nat) (hi : i < 2) :
    gAs Split.ranks0 [6,6,7,5] 1 (get [] (sbs (List.range 1)) i) = get [] gB1 i := by
  rw [← gB1_eq_aux]; exact (get_mp [] [] _ (sbs (List.range 1)) hi).symm

theorem gB1_eq : gTB Split.ranks0 [6,6,7,5] 1 = gB1 := gB1_eq_aux

theorem gC1_eq : gTC Split.ranks0 [6,6,7,5] 1 = gC1 :=
  (gTCA_eq Split.ranks0 [6,6,7,5] hcp_raw (by norm_num)).symm.trans (e6_eq _ _ (by decide +kernel))

theorem gok4 : chT 8 29 28 512 Split.big P64 Q40 sw4 4 1 gB1 gC1 jointT4 = true :=
  chT_of_fast3 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

theorem gleaf4 {T : ℕ → T2} (h : T 4 = jointT4) :
    leafTest16 Split.ranks0 [6,6,7,5] T 4 1 sw4 := by
  unfold leafTest16
  rw [gB1_eq,gC1_eq,h]
  exact gok4

theorem gok12 : chT 8 29 28 512 Split.big P64 Q40 sw12 12 0 gB0 gC0 jointT12 = true :=
  chT_of_fast3 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

theorem gleaf12 {T : ℕ → T2} (h : T 12 = jointT12) :
    leafTest16 Split.ranks0 [6,6,7,5] T 12 0 sw12 := by
  unfold leafTest16
  rw [gB0_eq,gC0_eq,h]
  exact gok12

theorem gok10 : chT 8 29 28 512 Split.big P64 Q40 sw10 10 0 gB0 gC0 jointT10 = true :=
  chT_of_fast3 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

theorem gleaf10 {T : ℕ → T2} (h : T 10 = jointT10) :
    leafTest16 Split.ranks0 [6,6,7,5] T 10 0 sw10 := by
  unfold leafTest16
  rw [gB0_eq,gC0_eq,h]
  exact gok10

theorem gok9 : chT 8 29 28 512 Split.big P64 Q40 sw9 9 0 gB0 gC0 jointT9 = true :=
  chT_of_fast3 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

theorem gleaf9 {T : ℕ → T2} (h : T 9 = jointT9) :
    leafTest16 Split.ranks0 [6,6,7,5] T 9 0 sw9 := by
  unfold leafTest16
  rw [gB0_eq,gC0_eq,h]
  exact gok9

noncomputable def jointBook16 : ℕ → P512K.T2
  | 4 => jointT4
  | 2 => jointT2
  | 1 => jointT1
  | 12 => jointT12
  | 10 => jointT10
  | 9 => jointT9
  | _ => []

private theorem jointRates16_all :
    al (fun i => check14FarFast jointT4 jointT2 jointT1 jointT12 jointT10 jointT9 Split.Lcr.T i) (List.range 9) = true := by
  decide +kernel

theorem jointRates16 (i : ℕ) (hi : i ≤ 8) :
    check14 (farNat14 jointBook16) Split.Lcr.T i = true :=
  check14_of_farFast (T := jointBook16) hi (al_ok jointRates16_all i (List.mem_range.mpr (by omega)))

theorem rawSix17 : Six16 Split.ranks0 [6,6,7,5] jointBook16 := ⟨gleaf4 rfl,gleaf2 rfl,gleaf1 rfl,gleaf12 rfl,gleaf10 rfl,gleaf9 rfl⟩
end Pair54.Local11
