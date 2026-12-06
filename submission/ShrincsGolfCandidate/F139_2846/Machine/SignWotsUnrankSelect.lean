import ShrincsGolfCandidate.F139_2846.Machine.SignWotsCumulative
import ShrincsGolfCandidate.F139_2846.Machine.SignWotsUnrankDigit

namespace ShrincsGolfCandidate.F139_2846.Machine.SignWotsUnrankSelect

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Digits
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsUnrankLoop
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsCumulative

open private rankBits from ShrincsGolfCandidate.F139_2846.Machine.SignWotsUnrankLoop
open private ways waysRow digitChoices bucket from ShrincsGolfCandidate.F139_2846.Digits
open private bisect bisect_bounds prefixCount prefix_mono from ShrincsGolfCandidate.F139_2846.Machine.SignWotsUnrank
open private prefix_hi prefix_lo prefix_cumulative from ShrincsGolfCandidate.F139_2846.Machine.SignWotsCumulative

set_option maxHeartbeats 250000

abbrev selectClobbers := searchClobbers ++ SignWotsUnrankDigit.commitClobbers

/-- After the initial cumulative call, the binary-search and digit-store
    code select the canonical bucket and carry its residual rank forward. -/
theorem select (origin s : MachineState) (p dst : Word) (scratch : List (Nat × Nat))
    (gas w k sum rank bound : Nat)
    (hCum : Cumulative origin scratch gas w k sum (cumulative w bound k))
    (hOrgSp : s.getReg .x2 = origin.getReg .x2) (hFrame : MemEqOutside scratch origin s)
    (hSp : s.getReg .x2 = p) (hPtr : s.getMem p = dst)
    (hStack : accessValid p 8 = true) (hDst : accessValid dst 1 = true)
    (hAligned : ∀ r ∈ scratch, r.1 % 8 = 0 ∧ r.2 % 8 = 0)
    (hSavedOutside : ∀ r ∈ scratch, p.toNat < r.1 ∨ r.2 ≤ p.toNat)
    (hw : w ≤ 70) (hs : sum ≤ bound) (hSum : sum ≤ 506)
    (hr : rank < ways w bound (k + 1) sum) (hRank : rank < 2 ^ 128)
    (hBase : cumulative w bound k (sum - (sum - k * (w - 1))) < 2 ^ 128)
    (h : SearchAt s (sum - k * (w - 1)) (min w (sum + 1)) w k sum rank
      (cumulative w bound k (sum - (sum - k * (w - 1)))) 0) :
    let b := bucket (digitChoices (waysRow w bound k) sum) w rank
    ∃ n c t, n ≤ 7 * (gas + 20) + 11 ∧ c ≤ 7 * (gas + 20) + 11 ∧ Steps signImage s n c t ∧ t.pc = 0x216c#64 ∧
      rankBits t = BitVec.ofNat 128 b.2 ∧ t.getReg .x23 = BitVec.ofNat 64 (sum - b.1) ∧
      t.getReg .x13 = dst + 1#64 ∧ t.getByte dst = BitVec.ofNat 8 b.1 ∧
      RegsPreserved selectClobbers s t ∧
      (∀ a, a ≠ alignToDword dst → (∀ r ∈ scratch, a.toNat < r.1 ∨ r.2 ≤ a.toNat) →
        t.getMem a = s.getMem a) ∧
      (∀ a, a ≠ dst → (∀ r ∈ scratch, a.toNat < r.1 ∨ r.2 ≤ a.toNat) → t.getByte a = s.getByte a) := by
  let lo := sum - k * (w - 1)
  let hi := min w (sum + 1)
  let counts := digitChoices (waysRow w bound k) sum
  let b := bucket counts w rank
  let base := cumulative w bound k (sum - lo)
  have hlo : prefixCount counts lo = 0 := prefix_lo w bound k sum hs
  have hhi : prefixCount counts hi = ways w bound (k + 1) sum := prefix_hi w bound k sum hs
  have hhiW : hi ≤ w := Nat.min_le_left ..
  have hhiS : hi ≤ sum + 1 := Nat.min_le_right ..
  have hlt : lo < hi := by
    by_contra! hle
    have hh := prefix_mono counts hle
    omega
  have hCount (i : Nat) (hl : lo < i) (hh : i < hi) :
      cumulative w bound k (sum - i) + prefixCount counts i = base := by
    have hc := prefix_cumulative w bound k sum i hs (by omega)
    have hlc := prefix_cumulative w bound k sum lo hs (Nat.sub_le ..)
    change prefixCount counts lo + base = _ at hlc
    linarith
  have hAt : SearchAt s lo hi w k sum rank base (prefixCount counts lo) := hlo.symm ▸ h
  obtain ⟨n, c, u, hn, hc, hsu, huPc, huDigit, huSkip, huReg, huMem⟩ :=
    search origin s scratch (cumulative w bound k) (prefixCount counts) gas 7 lo hi w k sum rank base
      hCum hOrgSp hFrame (by omega) hhiS hSum hlt hRank hBase (by omega) hCount hAt
  let d := bisect (prefixCount counts) rank 7 lo hi
  have ⟨_, hd, hSkip, _⟩ := bisect_bounds (prefixCount counts) rank 7 lo hi (by omega)
    (by omega) hlt (by omega)
  have hRankU : rankBits u = BitVec.ofNat 128 rank := by
    unfold rankBits
    rw [huReg .x18 (by decide), huReg .x9 (by decide)]
    exact h.rankReg
  obtain ⟨t, hut, htPc, htRank, htSum, htPtr, htDigit, htReg, htMem, htByte⟩ :=
    SignWotsUnrankDigit.commit u p dst sum d (BitVec.ofNat 128 rank) (BitVec.ofNat 128 (prefixCount counts d))
      huPc ((huReg .x2 (by decide)).trans hSp) ((huMem _ hSavedOutside).trans hPtr) hStack hDst huDigit
      ((huReg .x23 (by decide)).trans h.sumReg) (by change d < hi at hd; omega) hSum hRankU huSkip
  have hb : (d, rank - prefixCount counts d) = b := clipped_digit w bound k sum rank hs hw hr
  have hb1 : d = b.1 := congrArg Prod.fst hb
  have hb2 : rank - prefixCount counts d = b.2 := congrArg Prod.snd hb
  have hSub : BitVec.ofNat 128 rank - BitVec.ofNat 128 (prefixCount counts d) =
      BitVec.ofNat 128 b.2 := by
    rw [← hb2, eq_comm]
    apply BitVec.eq_sub_iff_add_eq.mpr
    rw [← BitVec.ofNat_add, Nat.sub_add_cancel hSkip]
  refine ⟨n + 9, c + 9, t, by omega, by omega, hsu.trans hut, htPc, htRank.trans hSub, ?_, htPtr, ?_,
    huReg.trans htReg (fun _ x => List.mem_append_left _ x) (fun _ x => List.mem_append_right _ x),
    ?_, ?_⟩
  · rw [htSum, hb1]
  · rw [htDigit, hb1]
  · intro a ha hOut
    exact (htMem a ha).trans (huMem a hOut)
  · intro a ha hout
    exact (htByte a ha).trans (huMem.getByte hAligned a hout)

end ShrincsGolfCandidate.F139_2846.Machine.SignWotsUnrankSelect
