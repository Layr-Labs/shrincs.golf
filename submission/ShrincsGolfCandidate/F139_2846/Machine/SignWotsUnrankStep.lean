import ShrincsGolfCandidate.F139_2846.Machine.SignWotsCumulativeRun
import ShrincsGolfCandidate.F139_2846.Machine.SignWotsUnrankBase
import ShrincsGolfCandidate.F139_2846.Machine.SignWotsUnrankFrame

namespace ShrincsGolfCandidate.F139_2846.Machine.SignWotsUnrankStep

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Digits
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsCumulativeFrame (TablesAt stackRange StackValid)
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsCumulative (cumulative fits)
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsCumulativeRun (gas)
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsUnrankLoop (SearchAt cumulativeClobbers)
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsUnrankBase (initClobbers)
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsUnrankSelect (selectClobbers)
open private tables_eq from ShrincsGolfCandidate.F139_2846.Machine.SignWotsCumulativeRun
open private rankBits baseBits resultBits remembered from ShrincsGolfCandidate.F139_2846.Machine.SignWotsUnrankLoop
open private ways waysRow digitChoices bucket from ShrincsGolfCandidate.F139_2846.Digits

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

abbrev stepClobbers := Reg.x20 :: initClobbers ++ [Reg.x21, .x22, .x24, .x27] ++ selectClobbers
abbrev pointerRange (p : Word) : List (Nat × Nat) := [(p.toNat, p.toNat + 8)]
abbrev digitRange (dst : Word) : List (Nat × Nat) :=
  [((alignToDword dst).toNat, (alignToDword dst).toNat + 8)]
abbrev frame (q p dst : Word) := stackRange q ++ pointerRange p ++ digitRange dst

private theorem eqMem_frame {s t : MachineState} {rs : List (Nat × Nat)} (h : t.mem = s.mem) :
    MemEqOutside rs s t := by
  intro _
  simp only [MachineState.getMem, h]
  tauto

private theorem rank_kept {s t : MachineState} {rs : List Reg} (h : RegsPreserved rs s t)
    (ha : .x18 ∉ rs) (hb : .x9 ∉ rs) : rankBits t = rankBits s := by
  unfold rankBits
  rw [h _ ha, h _ hb]

private theorem table_gap (l : Fin 4) (k s : Nat) (hk : k < htL l) (hs : s ≤ htTargetSum l) :
    s + k ≤ 526 := by fin_cases l <;> simp [htL, htTargetSum] at * <;> omega

/-- Execute one complete nonterminal digit step, including the first
    cumulative count and every midpoint call. -/
theorem step (s : MachineState) (p q dst : Word) (l : Fin 4) (k sum rank : Nat)
    (hQ : StackValid q) (hQlo : 0xd610 ≤ q.toNat) (hQhi : q.toNat + 32 ≤ 0xfffb80)
    (hQP : q + 32#64 = p) (hQPnat : q.toNat + 32 = p.toNat)
    (hP : accessValid p 8 = true) (hPHi : p.toNat + 8 ≤ 0xfffb80)
    (hDst : accessValid dst 1 = true) (hDstLo : p.toNat + 112 ≤ dst.toNat)
    (hDstHi : dst.toNat < 0xfffb80)
    (hk : 1 ≤ k ∧ k < htL l) (hs : sum ≤ htTargetSum l)
    (hr : rank < ways (htW l) (htTargetSum l) (k + 1) sum) (hRank : rank < 2 ^ 128)
    (hpc : s.pc = 0x216c#64) (hSp : s.getReg .x2 = p) (hPtr : s.getReg .x13 = dst)
    (hWidthReg : s.getReg .x19 = BitVec.ofNat 64 (htW l))
    (hNReg : s.getReg .x20 = BitVec.ofNat 64 (k + 1)) (hSumReg : s.getReg .x23 = BitVec.ofNat 64 sum)
    (hRankReg : rankBits s = BitVec.ofNat 128 rank) (hTable : TablesAt s) :
    let b := bucket (digitChoices (waysRow (htW l) (htTargetSum l) k) sum) (htW l) rank
    ∃ n c t, n ≤ 15000 ∧ c ≤ 15000 ∧ Steps signImage s n c t ∧ t.pc = 0x216c#64 ∧
      rankBits t = BitVec.ofNat 128 b.2 ∧ t.getReg .x23 = BitVec.ofNat 64 (sum - b.1) ∧
      t.getReg .x13 = dst + 1#64 ∧ t.getReg .x20 = BitVec.ofNat 64 k ∧
      t.getByte dst = BitVec.ofNat 8 b.1 ∧ RegsPreserved stepClobbers s t ∧
      MemEqOutside (frame q p dst) s t ∧ TablesAt t ∧
      (∀ a, a ≠ dst → p.toNat + 112 ≤ a.toNat → t.getByte a = s.getByte a) := by
  let width := htW l
  let bound := htTargetSum l
  let lo := sum - k * (width - 1)
  let base := cumulative width bound k (sum - lo)
  have hKmax : k ≤ 22 := by have := htL_le_23 l; omega
  have hWidth : 0 < width ∧ width ≤ 70 := by dsimp [width]; fin_cases l <;> decide
  have hSumMax : sum ≤ 506 := by
    have hh : htTargetSum l ≤ 506 := by fin_cases l <;> decide
    omega
  have hGap := table_gap l k sum hk.2 hs
  obtain ⟨u, hsu, huPc, huK, huReg, huMem⟩ := SignWotsUnrankDigit.decrement s (k + 1)
    (by omega) (by omega) hpc hNReg
  rw [if_neg (by omega : k + 1 ≠ 1)] at huPc
  have huK' : u.getReg .x20 = BitVec.ofNat 64 k := by simpa only [Nat.add_sub_cancel] using huK
  obtain ⟨na, v, hna, huv, hvPc, hvRa, hvLo, hvHi, hvW, hvK, hvBound, hvPtr, hvReg, hvMem⟩ :=
    SignWotsUnrankBase.prepare u p dst sum width k hSumMax hWidth hKmax huPc
      ((huReg .x2 (by decide)).trans hSp) ((huReg .x13 (by decide)).trans hPtr) hP
      ((huReg .x23 (by decide)).trans hSumReg) ((huReg .x19 (by decide)).trans hWidthReg) huK'
  have hvFrame : MemEqOutside (pointerRange p) s v := by
    intro a ha
    have hOut := ha _ (List.mem_singleton_self _)
    have hNe : a ≠ p := by
      intro he
      simp only [he, Prod.fst, Prod.snd] at hOut
      omega
    exact (hvMem a hNe).trans (by simp only [MachineState.getMem, huMem])
  have hvTable := SignWotsCumulativeEnter.tables_frame hTable (by
    intro r hr
    rcases List.mem_singleton.mp hr with rfl
    exact ⟨by simp only [Prod.fst]; omega, hPHi⟩) hvFrame
  have hvSp : v.getReg .x2 = p := (hvReg .x2 (by decide)).trans ((huReg .x2 (by decide)).trans hSp)
  have hvTablesBound : sum - lo ≤ bound ∧ sum - lo ≤ 506 ∧ (sum - lo) + k ≤ 526 := by
    dsimp [bound]; omega
  obtain ⟨nb, cb, w, hnb, hcb, hvw, hwPc, hwBase, hwReg, hwMem⟩ :=
    SignWotsCumulativeRun.run v q width k (sum - lo) bound hQ hQlo hQhi hWidth ⟨hk.1, hKmax⟩
      hvTablesBound hvPc (hvSp.trans hQP.symm) hvW hvK hvBound hvTable
  have hwPc' : w.pc = 0x21b0#64 := by rw [hwPc, hvRa]; rfl
  obtain ⟨x, hwx, hxPc, hxBase, hxZero, hxReg, hxMem⟩ := SignWotsUnrankBase.remember_base w hwPc'
  have hsx : RegsPreserved (Reg.x20 :: initClobbers ++ cumulativeClobbers ++ [.x21, .x22, .x24, .x27]) s x :=
    ((huReg.trans hvReg (fun _ x => reg_mem_of_subset (by decide) x)
      (fun _ x => reg_mem_of_subset (by decide) x)).trans hwReg (fun _ x => x)
        (fun _ x => reg_mem_of_subset (by decide) x)).trans hxReg (fun _ x => x)
          (fun _ x => reg_mem_of_subset (by decide) x)
  have hSearch : SearchAt x lo (min width (sum + 1)) width k sum rank base 0 := by
    refine ⟨hxPc, ?_, ?_, (hsx .x19 (by decide)).trans hWidthReg, ?_,
      (hsx .x23 (by decide)).trans hSumReg, (rank_kept hsx (by decide) (by decide)).trans hRankReg,
      hxBase.trans hwBase, hxZero⟩
    · exact (hxReg .x8 (by decide)).trans ((hwReg .x8 (by decide)).trans hvLo)
    · exact (hxReg .x26 (by decide)).trans ((hwReg .x26 (by decide)).trans hvHi)
    · exact (hxReg .x20 (by decide)).trans ((hwReg .x20 (by decide)).trans
        ((hvReg .x20 (by decide)).trans huK'))
  have hxTable : TablesAt x := by
    have hwTable := SignWotsCumulativeEnter.tables_kept hvTable hQlo hQhi hwMem
    exact tables_eq hwTable hxMem
  have hxSp : x.getReg .x2 = p := (hsx .x2 (by decide)).trans hSp
  have hpOut : ∀ r ∈ stackRange q, p.toNat < r.1 ∨ r.2 ≤ p.toNat := by
    intro r hr
    rcases List.mem_singleton.mp hr with rfl
    exact Or.inr hQPnat.le
  have hxPtr : x.getMem p = dst := ((eqMem_frame hxMem) p hpOut).trans ((hwMem p hpOut).trans hvPtr)
  have hCumul := SignWotsCumulativeRun.midpoint x q width k sum bound hQ hQlo hQhi hWidth ⟨hk.1, hKmax⟩
    ⟨hs, hSumMax, hGap⟩ (hxSp.trans hQP.symm) hxTable
  have hAlign : ∀ r ∈ stackRange q, r.1 % 8 = 0 ∧ r.2 % 8 = 0 := by
    intro r hr
    rcases List.mem_singleton.mp hr with rfl
    have := hQ.1
    simp only [Prod.fst, Prod.snd]
    omega
  obtain ⟨nc, cc, t, hnc, hcc, hxt, htPc, htRank, htSum, htPtr, htDigit, htReg, htMem, htByte⟩ :=
    SignWotsUnrankSelect.select x x p dst (stackRange q) gas width k sum rank bound hCumul rfl
      (MemEqOutside.refl _ _) hxSp hxPtr hP hDst hAlign hpOut hWidth.2 hs hSumMax hr hRank
      (fits l k (sum - lo) hk.2 (by omega)) hSearch
  have hFrame : MemEqOutside (frame q p dst) s t := by
    intro a ha
    have hD : a ≠ alignToDword dst := by
      intro he
      have hh := ha ((alignToDword dst).toNat, (alignToDword dst).toNat + 8) (by simp [frame, digitRange])
      simp only [he, Prod.fst, Prod.snd] at hh
      omega
    have hQOut : ∀ r ∈ stackRange q, a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
      intro r hr
      rcases List.mem_singleton.mp hr with rfl
      exact ha _ (by simp [frame])
    have hPOut : ∀ r ∈ pointerRange p, a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
      intro r hr
      rcases List.mem_singleton.mp hr with rfl
      exact ha _ (by simp [frame])
    exact (htMem a hD hQOut).trans ((eqMem_frame hxMem a hQOut).trans
      ((hwMem a hQOut).trans (hvFrame a hPOut)))
  have htTables : TablesAt t := SignWotsCumulativeEnter.tables_frame hTable (by
    intro r hr
    simp only [frame, stackRange, pointerRange, digitRange, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨hQlo, hQhi⟩
    · exact ⟨by simp only [Prod.fst]; omega, hPHi⟩
    · simp only [Prod.fst, Prod.snd, alignToDword_toNat]; omega) hFrame
  have hDigits (a : Word) (ha : a ≠ dst) (hLo : p.toNat + 112 ≤ a.toNat) :
      t.getByte a = s.getByte a := by
    have hQOut : ∀ r ∈ stackRange q, a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
      intro r hr; rcases List.mem_singleton.mp hr with rfl; right; simp only [Prod.snd]; omega
    have hvByte : v.getByte a = s.getByte a := by
      unfold MachineState.getByte
      rw [hvFrame (alignToDword a) ?_]
      intro r hr
      rcases List.mem_singleton.mp hr with rfl
      right; simp only [Prod.snd, alignToDword_toNat]; omega
    exact (htByte a ha hQOut).trans ((eqMem_frame hxMem).getByte hAlign a hQOut |>.trans
      ((hwMem.getByte hAlign a hQOut).trans hvByte))
  refine ⟨2 + na + nb + 4 + nc, 2 + (na + 3) + cb + 4 + cc, t,
    by unfold gas at *; omega, by unfold gas at *; omega, ((((hsu.trans huv).trans hvw).trans hwx).trans hxt),
    htPc, htRank, htSum, htPtr, ?_, htDigit, hsx.trans htReg
      (fun _ x => reg_mem_of_subset (by decide) x) (fun _ x => reg_mem_of_subset (by decide) x),
    hFrame, htTables, hDigits⟩
  exact (htReg .x20 (by decide)).trans ((hxReg .x20 (by decide)).trans ((hwReg .x20 (by decide)).trans
    ((hvReg .x20 (by decide)).trans huK')))

end ShrincsGolfCandidate.F139_2846.Machine.SignWotsUnrankStep
