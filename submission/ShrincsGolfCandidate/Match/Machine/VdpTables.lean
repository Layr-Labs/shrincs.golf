-- Modified 2026-12-17 (Yukon, pad chain on PR 993): the verifier code behind the path core moved down by 50 words; addresses and jump words follow.
-- Modified 2026-12-17 (Yukon, path links on PR 993): the verifier code behind the path routes moved down by 164 words; addresses and jump words follow.
-- PiHiker 2026-12-16. Share verifier chain setup just before the two walk loops.
-- Modified 2026-12-16 by PiHiker. Batch row copies in groups of four.
-- Modified 2026-12-16 by PiHiker. Verifier packing after Sikloon-btc PR 980 (f26e9c78aa8), on hashsmasher420 PR 979. Repack the reflected decoder and three helpers.
-- Modified 2026-12-16 by PiHiker. Share the verifier's two WOTS loop bodies with an x1 return link.
-- Modified 2026-12-16 by PiHiker. Build the three verifier row groups.
import ShrincsGolfCandidate.Match.Machine.VdpGroups

namespace ShrincsGolfCandidate.S2769.Machine.Vdp

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive WDp
open DpBoot (saved ScanRegs Apart read_away Pad CellRow scratch window runVal pad_write
  segment emit_segment spanBounds segment_length last)

set_option maxRecDepth 8000
set_option maxHeartbeats 1800000



variable {im : Image} {s : MachineState}

def middle : List Byte := (dpBytes 43 2 11).drop 7640

theorem tail_start : middle = chunks 43 9 9 2 := by
  have d : dpBytes 43 2 11 = dpPack 43 9 (widths 43 9 (9+2)) := rfl
  have l : (dpPack 43 9 (widths 43 9 9)).length = 7640 := by
    rw [dpPack_length,widths_length]
    rfl
  rw [middle,d,chunks_pack,← l,List.drop_left]

theorem plain_run (h : Schedule im) (hp : s.pc = 0x310c)
    (ha : s.getReg .x11 = W (scratch 0)) (hd : s.getReg .x9 = W 0xff4a40)
    (z : CellRow s 43 11 0) (pad : Pad s)
    (zt : ∀ k, 1 ≤ k → k ≤ 11 → ∀ i < 444, s.getMem (W (scratch k + 8*i)) = 0#64) :
    ∃ t, Steps im s 22672 22672 t ∧ t.pc = 0x3198 ∧ t.getReg .x9 = W 0xff7b28 ∧ Pad t ∧
      (∀ j, j ≤ 11 → CellRow t 43 11 j) ∧ DataAt (dpBytes 43 0 11) 0xff4a40 t ∧ Work 0xff4a40 0xff7b28 s t := by
  have su := symRun_sound seedABlock h.seedA s hp trivial
  obtain ⟨t,ut,tp,t9,tz,tr,td,tm⟩ := table_rows (s:=seedABlock.res.toState s)
    h.engine h.plain plain_calls rfl (by rw [show (seedABlock.res.toState s).getReg .x1 = 0x3114#64 from rfl];rfl) ha hd rfl z pad
    (fun m hm j _ hj => zt (0+m+1) (by omega) (by omega) j hj)
    (by decide) (by decide) (by decide) (by decide) (by decide) plain_length
  rw [plain_cycles] at ut
  exact ⟨t,su.trans ut,tp,t9,tz,tr,td,tm⟩

theorem middle_run (h : Schedule im) (hp : s.pc = 0x3198)
    (hd : s.getReg .x9 = W 0xff7b28) (z : ∀ j, j ≤ 11 → CellRow s 43 11 j) (pad : Pad s) :
    ∃ t, Steps im s 7312 7312 t ∧ t.pc = 0x31b8 ∧ t.getReg .x9 = W 0xff8e30 ∧ Pad t ∧
      (∀ j, 1 ≤ j → j ≤ 9 → CellRow t 43 11 j) ∧
      DataAt middle 0xff7b28 t ∧ Work 0xff7b28 0xff8e30 s t := by
  have su := symRun_sound resumeBBlock h.resumeB s hp trivial
  have z9 : CellRow s 43 9 9 := z 9 (by decide)
  have zt : ∀ m < 2, ∀ j, evalCells 43 9 (9+m) ≤ j → j < 444 → s.getMem (W (scratch (9+m+1) + 8*j)) = 0#64 := by
    intro m hm j hj1 hj2
    have hcell := z (9+m+1) (by omega) j hj2
    have hgt : dpDegree 43 11 (9+m+1) < j := by
      interval_cases m
      · have : evalCells 43 9 (9 + 0) = 424 := by decide
        have : dpDegree 43 11 (9 + 0 + 1) = 420 := by decide
        omega
      · have : evalCells 43 9 (9 + 1) = 444 := by decide
        omega
    rw [hcell, count_zero_of_gt (by decide) 11 (9+m+1) j hgt]
  obtain ⟨t,ut,tp,_,t9,_,tz,td,tm⟩ := rows (s:=resumeBBlock.res.toState s)
    h.engine h.tailB 2 tailB_calls rfl rfl hd z9 pad zt (by decide) (by decide)
    (by decide) (by decide) (by decide) (by rw [tailB_length];decide)
  rw [tailB_cycles] at ut
  rw [tailB_length] at t9 tm
  rw [tail_start]
  refine ⟨t,su.trans ut,tp,t9,tz,?_,td,?_⟩
  · intro j hj1 hj2 i hi
    have eq := tm (W (scratch j + 8*i)) (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, W]
      rw [bv_ofNat_toNat_of_lt (by unfold scratch; omega)]
      exact ⟨Or.inl (by unfold scratch; omega), Or.inl (by unfold scratch; omega)⟩)
    exact eq.trans (z j (by omega) i hi)
  · intro x hx
    apply tm
    simp [scratch] at hx ⊢
    omega

theorem broad_run (h : Schedule im) (hp : s.pc = 0x31b8) (hd : s.getReg .x9 = W 0xff8e30)
    (z : CellRow s 54 10 0) (old : ∀ j, 1 ≤ j → j ≤ 9 → CellRow s 43 11 j) (pad : Pad s) :
    ∃ t, Steps im s 27179 27179 t ∧ t.pc = 0x324c ∧ t.getReg .x9 = W 0xffcf70 ∧
      DataAt (dpBytes 54 1 11) 0xff8e30 t ∧ Work 0xff8e30 0xffcf70 s t := by
  have sb := symRun_sound resumeCBlock h.resumeC s hp trivial
  let b := resumeCBlock.res.toState s
  have bu := symRun_sound seedCBlock h.seedC b rfl trivial
  have zt : ∀ m < 11, ∀ j, evalCells 54 10 (0+m) ≤ j → j < 444 → s.getMem (W (scratch (0+m+1) + 8*j)) = 0#64 := by
    intro m hm j hj1 hj2
    have h444 : m < 8 → dpDegree 43 11 (m+1) < evalCells 54 10 m := by
      intro h8; interval_cases m <;> decide
    have hge8 : 8 ≤ m → evalCells 54 10 m = 444 := by
      intro h8; interval_cases m <;> decide
    by_cases h8 : m < 8
    · have hgt : dpDegree 43 11 (m+1) < j := lt_of_lt_of_le (h444 h8) (by simpa using hj1)
      have hc := old (m+1) (by omega) (by omega) j hj2
      rw [show 0+m+1 = m+1 by omega, hc, count_zero_of_gt (by decide) 11 (m+1) j hgt]
    · have := hge8 (by omega)
      simp only [Nat.zero_add] at hj1
      omega
  obtain ⟨t,ut,tp,t9,_,_,td,tm⟩ := table_rows (s:=seedCBlock.res.toState b)
    h.engine h.broad broad_calls rfl (by rw [show (seedCBlock.res.toState b).getReg .x1 = 0x31c8#64 from rfl];rfl) rfl hd rfl z pad zt
    (by decide) (by decide) (by decide) (by decide) (by decide) broad_length
  rw [broad_cycles] at ut
  exact ⟨t,(sb.trans bu).trans ut,tp,t9,td,tm⟩


end ShrincsGolfCandidate.S2769.Machine.Vdp
