-- Modified 2026-12-18 by Kasimir for the paired HT0 signer.
-- Modified 2026-12-17. Use PiHiker's shared conversion from Sikloon-btc PR 1002 and expose the existing fold code to both images.
-- PiHiker, 2026-12-16. One coefficient decoder for all four signer layers.
-- The proof follows TreeLeafFieldDiv.conversion_run and TreeLeafFieldPrf.PrfAnswers.convert_run.
import ShrincsGolfCandidate.Match.Machine.TreeLeafFieldPrf
set_option debug.skipKernelTC true

namespace ShrincsGolfCandidate.S2769.Machine.TreeField

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM)
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2769.Scheme (htCoefQuery htCoefM htCoefM_eq)
open ShrincsGolfCandidate.S2769 (wireHtCall htCalls coefsOf htCoefs)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open FieldRun (read_reg wof)

set_option maxRecDepth 8000



set_option maxHeartbeats 1200000

/-- Only the stop address and digit count depend on the layer. The fourth
instruction jumps over the other entry stubs to the common six-word setup. -/
abbrev sharedEntry (l : Fin 4) : Word := BitVec.ofNat 64 (0x1444 + 16*l.val)

def shortHead (l : Fin 4) : List (BitVec 32) :=
  [![0x00041ab7#32, 0x00042ab7#32, 0x00041ab7#32, 0x00041ab7#32] l,
   ![0x340a8a93#32, 0x760a8a93#32, 0x1a0a8a93#32, 0x4c0a8a93#32] l,
   ![0x13200b93#32, 0x27300b93#32, 0x11800b93#32, 0x14900b93#32] l,
   ![0x0340006f#32, 0x0240006f#32, 0x0140006f#32, 0x0040006f#32] l]

def shortInit : List (BitVec 32) :=
  [0x00040a37#32,0x000a0a13#32,0x00044b37#32,0x00200c37#32,0xfffc0c13#32,0x08700c93#32]

shrincs_block fixedInit := symRun {} shortInit 0x1484#64 6
shrincs_block cfgHead0 := symRun {} (shortHead 0) 0x1444#64 4
shrincs_block cfgHead1 := symRun {} (shortHead 1) 0x1454#64 4
shrincs_block cfgHead2 := symRun {} (shortHead 2) 0x1464#64 4
shrincs_block cfgHead3 := symRun {} (shortHead 3) 0x1474#64 4

private theorem short_setup {image : Image} (l : Fin 4)
    (hc : CodeAt image (sharedEntry l) (shortHead l)) (hm : CodeAt image 0x1484 shortInit)
    (s : MachineState) (hs : s.pc = sharedEntry l) :
    ∃ t, Steps image s 10 10 t ∧ t.pc = 0x149c ∧
      ConversionRegs t (8 * prfCalls l) 0 (coefficients l) ∧
      RegsPreserved [.x20,.x21,.x22,.x23,.x24,.x25] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  fin_cases l
  · let t := cfgHead0.res.toState s
    have a : Steps image s 4 4 t := symRun_sound cfgHead0 hc s hs trivial
    have b := symRun_sound fixedInit hm t rfl trivial
    refine ⟨_,a.trans b,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,?_,fun _ => rfl⟩
    intro r hr
    cases r <;> first | rfl | simp at hr
  · let t := cfgHead1.res.toState s
    have a : Steps image s 4 4 t := symRun_sound cfgHead1 hc s hs trivial
    have b := symRun_sound fixedInit hm t rfl trivial
    refine ⟨_,a.trans b,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,?_,fun _ => rfl⟩
    intro r hr
    cases r <;> first | rfl | simp at hr
  · let t := cfgHead2.res.toState s
    have a : Steps image s 4 4 t := symRun_sound cfgHead2 hc s hs trivial
    have b := symRun_sound fixedInit hm t rfl trivial
    refine ⟨_,a.trans b,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,?_,fun _ => rfl⟩
    intro r hr
    cases r <;> first | rfl | simp at hr
  · let t := cfgHead3.res.toState s
    have a : Steps image s 4 4 t := symRun_sound cfgHead3 hc s hs trivial
    have b := symRun_sound fixedInit hm t rfl trivial
    refine ⟨_,a.trans b,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,?_,fun _ => rfl⟩
    intro r hr
    cases r <;> first | rfl | simp at hr

private theorem shortWordLt {s : MachineState} {i : Nat} {ws : List Nat}
    (h : ConversionWords s i ws) : ∀ w ∈ ws, w < 2 ^ 32 := by
  intro w hm
  obtain ⟨j, hj, eq⟩ := List.mem_iff_getElem.mp hm
  rw [← eq, ← List.getD_eq_getElem _ _ hj, ← h j hj]
  exact (s.getWord32 _).isLt

private theorem short_run {image : Image} (l : Fin 4)
    (hc : CodeAt image (sharedEntry l) (shortHead l))
    (hm : CodeAt image 0x1484 shortInit) (digits : CodeAt image 0x149c conversionDigitCode)
    (s : MachineState) (hp : s.pc = sharedEntry l)
    (ws : List Nat) (hlen : ws.length = 8 * prfCalls l) (hw : ConversionWords s 0 ws) :
    let visits := conversionVisits (coefficients l) ws.length
    ∃ t, Steps image s (10 + 14 * coefficients l + 37 * visits)
        (10 + 14 * coefficients l + 46 * visits) t ∧
      t.pc = 0x1568 ∧ RegsPreserved conversionClob s t ∧
      CoefficientsAt t 0 (ShrincsGolfCandidate.S2769.coefsOf (coefficients l) (wordValue ws)) ∧
      MemEqOutside [(rawBase, coefBase), (coefBase, coefBase + 24 * coefficients l)] s t := by
  intro visits
  obtain ⟨u,su,up,ur,urg,um⟩ := short_setup l hc hm s hp
  have hpos : 0 < coefficients l := by fin_cases l <;> decide
  obtain ⟨n, hn⟩ : ∃ n, coefficients l = n + 1 := ⟨coefficients l - 1, by omega⟩
  have hraw : ws.length ≤ (coefBase - rawBase) / 4 := by rw [hlen]; fin_cases l <;> decide
  have hwidth : 4 * (n + 1) ≤ ws.length := by rw [← hn, hlen]; fin_cases l <;> decide
  have hcoef : coefBase + 24 * (0 + (n + 1)) ≤ workBase := by rw [← hn]; fin_cases l <;> decide
  have uw : ConversionWords u 0 ws := by
    intro j hj
    simpa only [conversionWord, MachineState.getWord32, um] using hw j hj
  rw [← hlen, hn] at ur
  obtain ⟨t, ut, tp, tr, tc, tf⟩ := conversion_digits digits u up ws 0 n hraw hwidth hcoef ur uw
  rw [conversionCoefficients_eq _ _ (shortWordLt uw) hwidth, ← hn] at tc
  refine ⟨t, (su.trans ut).of_eq ?_ ?_, tp,
    urg.trans tr (by intro r; cases r <;> decide) (by intro r; cases r <;> decide), tc, ?_⟩
  · rw [← hn]; unfold visits; omega
  · rw [← hn]; unfold visits; omega
  · intro a ha
    rw [tf, um]
    simpa only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, ← hn] using ha

theorem PrfAnswers.convert_shared {image : Image} {s : MachineState}
    {as : List (BitVec 256)} (l : Fin 4) (hc : CodeAt image (sharedEntry l) (shortHead l))
    (hm : CodeAt image 0x1484 shortInit) (digits : CodeAt image 0x149c conversionDigitCode)
    (hpc : s.pc = sharedEntry l) (ha : PrfAnswers s 0 as) (hlen : as.length = prfCalls l) :
    ∃ t, Steps image s (conversionSteps l) (conversionCycles l) t ∧
      t.pc = 0x1568 ∧ RegsPreserved conversionClob s t ∧
      CoefficientsAt t 0 (coefsOf (PairedVerify.NewRow.count l) (ShrincsGolfCandidate.S2795.joinAns as)) ∧
      MemEqOutside [(rawBase, coefBase), (coefBase, coefBase + 24 * coefficients l)] s t := by
  let ws := List.ofFn fun i : Fin (8 * as.length) => conversionWord s i
  have hw : ConversionWords s 0 ws := by
    intro i hi
    have him : i < 8 * as.length := by simpa [ws] using hi
    simp only [Nat.zero_add, ws, List.getD_eq_getElem _ _ hi, List.getElem_ofFn]
  have hwlen : ws.length = 8 * prfCalls l := by simp [ws, hlen]
  obtain ⟨t, st, tp, tr, tc, tf⟩ := short_run l hc hm digits s hpc ws hwlen hw
  have hnum : wordValue ws = ShrincsGolfCandidate.S2795.joinAns as :=
    ha.conversion_input (hlen ▸ (by fin_cases l <;> decide : prfCalls l ≤ 315))
  have hcoef : coefficients l = PairedVerify.NewRow.count l := by fin_cases l <;> decide
  rw [hnum, hcoef] at tc
  exact ⟨t, st.of_eq (by simp only [conversionSteps, hwlen]) (by simp only [conversionCycles, hwlen]),
    tp, tr, tc, tf⟩

end ShrincsGolfCandidate.S2769.Machine.TreeField

-- The PR 998 table generator by RKursatV, as used in Sikloon-btc PR 1008.
-- Both images need its instruction list before FoldGen proves its behavior.
namespace ShrincsGolfCandidate.S2769.Machine.FoldGen

def tabCode : List (BitVec 32) := [
  0x00900713#32, 0x00015283#32, 0x00210113#32, 0x00052023#32, 0x00450513#32, 0x00003337#32, 0x5c030313#32, 0x00060393#32,
  0x00000e13#32, 0x02de7e33#32, 0x001e0e13#32, 0x00f2fe93#32, 0x01de0e33#32, 0x00fe7e13#32, 0x0042d293#32, 0x01cf1eb3#32,
  0x01d36333#32, 0x03fe0eb3#32, 0x006e8eb3#32, 0x01d52023#32, 0x00450513#32, 0xfff38393#32, 0xfc0396e3#32, 0xfff70713#32,
  0xfa0712e3#32, 0x00052023#32, 0x00450513#32, 0x00008067#32]

theorem tabCode_length : tabCode.length = 28 := rfl

end ShrincsGolfCandidate.S2769.Machine.FoldGen
