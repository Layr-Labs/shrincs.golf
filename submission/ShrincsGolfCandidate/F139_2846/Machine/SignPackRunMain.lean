import ShrincsGolfCandidate.F139_2846.Machine.SignPackRunOutput
import ShrincsGolfCandidate.F139_2846.Machine.SignPackRunSaltDigits
import ShrincsGolfCandidate.F139_2846.Machine.SignPackRunEmit

namespace ShrincsGolfCandidate.F139_2846.Machine.SignPackRunMain

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Simplex (rankSimplex4)
open ShrincsGolfCandidate.F139_2846.Wire
open ShrincsGolfCandidate.F139_2846.WireLayout
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.SignPackRunFrame
open ShrincsGolfCandidate.F139_2846.Machine.SignPackRunEntry (limbsBase stackRange)
open ShrincsGolfCandidate.F139_2846.Machine.SignPackRunFields
open ShrincsGolfCandidate.F139_2846.Machine.SignPackRunBatch (batches digit le_batches)
open ShrincsGolfCandidate.F139_2846.Machine.SignPackRunPush (AccAt)
open ShrincsGolfCandidate.F139_2846.Machine.SignTailLimbs (base)

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 3000

abbrev outputBase : Nat := 80
abbrev frames : List (Nat × Nat) := [(0xfff4d0, 0xfff5e0), (80, 2926)]
private abbrev limbAndOutput : List (Nat × Nat) := [(0xfff4d0, 0xfff580), (80, 2926)]
private abbrev alignedFrames : List (Nat × Nat) := [(0xfff4d0, 0xfff5e0), (80, 2928)]
private abbrev alignedLimbAndOutput : List (Nat × Nat) := [(0xfff4d0, 0xfff580), (80, 2928)]

private abbrev word := BitVec.ofNat 64

private theorem cover {r : List (Nat × Nat)} {s t : MachineState} (h : ByteFrame r s t)
    (inFrame : ∀ a ∈ r, (0xfff4d0 ≤ a.1 ∧ a.2 ≤ 0xfff580) ∨ (80 ≤ a.1 ∧ a.2 ≤ 2926)) :
    ByteFrame limbAndOutput s t := by
  apply h.mono
  intro x hx a ha
  have hh := inFrame a ha
  have hl := hx (0xfff4d0, 0xfff580) (by simp [limbAndOutput])
  have ho := hx (80, 2926) (by simp [limbAndOutput])
  omega

private theorem body_word_frame {s t : MachineState} {k c : Nat}
    (h : ByteFrame limbAndOutput s t) (hs : Steps signImage s k c t) :
    MemEqOutside alignedLimbAndOutput s t := by
  apply (h.mono ?_).to_frame hs (by simp [alignedLimbAndOutput])
  intro x hx r hr
  simp only [limbAndOutput, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact hx _ (by simp [alignedLimbAndOutput])
  · have hh := hx (80, 2928) (by simp [alignedLimbAndOutput])
    omega

private theorem keep_rodata {r : List (Nat × Nat)} {s t : MachineState}
    (h : RodataAt signImage s) (hf : MemEqOutside r s t)
    (hb : ∀ rg ∈ r, rg.2 ≤ 0xfff720)
    (hal : ∀ rg ∈ r, rg.1 % 8 = 0 ∧ rg.2 % 8 = 0) : RodataAt signImage t := by
  intro i hi
  rw [← h i hi, dataBase_sign]
  apply hf.getByte hal
  intro rg hrg
  have hh := hb rg hrg
  have hv : i < 2264 := hi
  right
  rw [bv_ofNat_toNat_of_lt (by omega)]
  omega

private theorem readBuffer_eq {s t : MachineState} (addr n : Nat)
    (hb : ∀ i < n, t.getByte (word (addr + i)) = s.getByte (word (addr + i))) :
    readBuffer t addr n = readBuffer s addr n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [readBuffer_getLsbD _ _ _ _ hi, readBuffer_getLsbD _ _ _ _ hi, hb _ (by omega)]

private theorem le_quotients (p : Parts) (n : Nat) : n ≤ quotients p n := by
  have h (i : Fin 5) (m : Nat) : m ≤ insertHigh p i m := by
    have hc : 1 ≤ cap i := by fin_cases i <;> decide
    unfold insertHigh
    calc
      m ≤ m * cap i := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left m hc
      _ ≤ _ := Nat.le_add_right _ _
  exact ((((h 4 n).trans (h 3 _)).trans (h 2 _)).trans (h 1 _)).trans (h 0 _)

/-- Execute the signer's pack routine from its ABI entry through the return instruction.
The output is the canonical 2,846-byte encoding of the structured signature. -/
theorem pack_sig_spec (s : MachineState) (sig : Sig)
    (hp : s.pc = sign_pc_pack_signature) (hsp : s.getReg .x2 = SignStart.stack)
    (hslots : WireSlots.At s (sigParts sig)) (hdata : RodataAt signImage s)
    (hctr : CtrInBounds sig) (hra : s.getReg .x1 &&& (~~~1#64) = s.getReg .x1) :
    ∃ t n c, Steps signImage s n c t ∧ c < 100_000_000 ∧
      t.pc = s.getReg .x1 ∧ t.getReg .x1 = s.getReg .x1 ∧ t.getReg .x2 = s.getReg .x2 ∧
      readBuffer t outputBase WireLayout.SIG_BYTES = WireCodec.encodeSig sig ∧
      MemEqOutside frames s t ∧ ByteFrame frames s t ∧
      SimRun signImage s (pure ()) n (fun u _ cost => u = t ∧ cost = ⟨n, c, 0, 0⟩) := by
  let p := sigParts sig
  let rank := (rankSimplex4 (SignPackRunRank.simplex p hctr)).val
  let rem := SignPackRunCounters.remainders p rank
  let q := quotients p rem
  let start := (q * 2 + saltTop1 p.salt) * 139 + digit p 172
  let tail := batches p 43 start
  obtain ⟨hTailSize, hTailEnc⟩ := tail_encoding sig hctr
  have htail : tail < 2 ^ (8 * WireLayout.TAIL_BYTES) := hTailSize
  have hTailFit : tail < base ^ 44 := htail.trans (by decide)
  have hStartFit : start < base ^ 44 := (le_batches p 43 start).trans_lt hTailFit
  have hqFit : q < base ^ 44 := (by dsimp only [start]; omega : q ≤ start).trans_lt hStartFit
  have hrFit : rem < base ^ 44 := (le_quotients p rem).trans_lt hqFit

  obtain ⟨a, k₁, c₁, xs, ha, hc₁, hArg, hLimb, hLen, hVal, h19, hReturn, hfa⟩ :=
    SignPackRunRank.run s p hctr hp hsp hdata hslots
  have hDataA := keep_rodata hdata hfa (by simp [stackRange]) (by simp [stackRange])
  have hSlotA := hslots.of_frame hfa (by simp [stackRange])
  obtain ⟨b, ys, hb, hbp, hLimbB, hLenB, hValB, hSpB, h8B, hfb⟩ :=
    SignPackRunCounters.run a p xs hctr hArg hDataA hSlotA hLimb hLen h19 (by rwa [hVal])
  rw [hVal] at hValB
  have hDataB := SignPackRunCounters.rodata_of_frame hDataA hfb
  have hSlotB := SignPackRunCounters.slots_of_frame hSlotA hfb
  obtain ⟨d, hd, hdp, hSpD, hAccD, hQuot, hfd⟩ :=
    SignPackRunQuotients.run b p rem hbp hSpB h8B ⟨ys, hLenB, hLimbB, hValB⟩ hDataB hSlotB hqFit
  have hfb' := cover (ByteFrame.of_frame hfb (by simp [limbRange])) (by simp [limbRange])
  have hfd' := cover hfd (by simp [SignPackRunQuotients.byteFrame])
  have hAD := body_word_frame (hfb'.trans hfd') (hb.trans hd)
  have hSlotD := hSlotA.of_frame hAD (by simp [alignedLimbAndOutput])
  obtain ⟨e, he, hep, hSpE, h9E, h18E, hAccE, hfe⟩ :=
    SignPackRunSaltDigits.run d p q hdp hSpD hSlotD hAccD hStartFit
  have hSlotE := SignPackRunCounters.slots_of_frame hSlotD hfe
  obtain ⟨f, k₅, c₅, hf, hc₅, hfp, hSpF, h9F, hAccF, hff⟩ :=
    SignPackRunBatch.run e p start hep hSpE h9E h18E hSlotE hAccE hTailFit
  have hSlotF := SignPackRunCounters.slots_of_frame hSlotE hff
  obtain ⟨g, hg, hgp, hSpG, h9G, h0G, hTail, hZero, hfg⟩ :=
    SignPackRunEmit.run f tail hfp hSpF h9F hAccF htail
  have hfg' := cover hfg (by simp)
  have hfgMem := body_word_frame hfg' hg
  have hSlotG := hSlotF.of_frame hfgMem (by simp [alignedLimbAndOutput])
  obtain ⟨u, hu, hup, hChain, hBits, hSpU, h9U, hfu⟩ :=
    SignPackRunNodeLoops.chain g p hgp h0G hSlotG hZero
  have hfu' := cover hfu (by simp)
  have hfuMem := body_word_frame hfu' hu
  have hSlotU := hSlotG.of_frame hfuMem (by simp [alignedLimbAndOutput])
  obtain ⟨v, hv, hvp, hMerkle, hSpV, h9V, hfv⟩ :=
    SignPackRunNodeLoops.merkle u p hup hSlotU
  have hfv' := cover hfv (by simp)
  have hfvMem := body_word_frame hfv' hv
  have hSlotV := hSlotU.of_frame hfvMem (by simp [alignedLimbAndOutput])
  have hSaved : v.getMem 0xfff5d8#64 = s.getReg .x1 := by
    rw [hfvMem _ (by simp [alignedLimbAndOutput]), hfuMem _ (by simp [alignedLimbAndOutput]),
      hfgMem _ (by simp [alignedLimbAndOutput]), hff _ (by simp [limbRange]),
      hfe _ (by simp [limbRange]), hAD _ (by simp [alignedLimbAndOutput]), hReturn]
  obtain ⟨t, ht, htp, hSpT, hSalt, _, hReturnT, hft⟩ :=
    SignPackRunSalt.finish_framed v (s.getReg .x1) hvp (hSpV.trans (hSpU.trans hSpG))
      (h9V.trans (h9U.trans h9G)) hSaved hra

  have hPackChain (i : Fin 136) (j : Nat) (hj : j < 15) :
      t.getByte (word (80 + 15 * i.val + j)) = SignPackRunNodeLoops.payloadByte p .chain i j := by
    have hi := i.isLt
    have ha' : (word (80 + 15 * i.val + j)).toNat = 80 + 15 * i.val + j := bv_ofNat_toNat_of_lt (by omega)
    rw [hft _ ?_, hfv _ ?_, hChain i j hj]
    all_goals
      intro r hr
      simp only [List.mem_singleton] at hr
      subst r
      left
      rw [ha']
      omega
  have hPackMerkle (i : Fin 36) (j : Nat) (hj : j < 15) :
      t.getByte (word (2120 + 15 * i.val + j)) = SignPackRunNodeLoops.payloadByte p .merkle i j := by
    rw [hft _ ?_, hMerkle i j hj]
    intro r hr
    simp only [List.mem_singleton] at hr
    subst r
    left
    have hi := i.isLt
    rw [bv_ofNat_toNat_of_lt (by omega)]
    omega
  have hPackSalt (j : Fin 15) : t.getByte (word (2660 + j.val)) =
       if j.val < 8 then extractByte (saltLo sig.salt) j.val else extractByte (saltHi sig.salt) (j.val - 8) := by
    change t.getByte (SignPackRunSalt.outputAddress j.val) = _
    rw [hSalt j]
    unfold SignPackRunSalt.saltByte
    rw [hSlotV.salt.1, hSlotV.salt.2.1]
    rfl
  have hPackBits : SignPackRunNodeLoops.BitsAt t p 136 := by
    intro i
    have hi := i.isLt
    rw [hft _ ?_, hfv _ ?_]
    · exact hBits i
    all_goals
      intro r hr
      simp only [List.mem_singleton] at hr
      subst r
      right
      change _ ≤ (word (2675 + i.val / 8)).toNat
      rw [bv_ofNat_toNat_of_lt (by omega)]
      omega
  have hPackQuot (i : Fin 5) (j : Nat) (hj : j < 12) :
      t.getByte (word (2692 + 12 * i.val + j)) = SignPackRunQuotients.lowByte p i j := by
    have hi := i.isLt
    let x := word (2692 + 12 * i.val + j)
    have hx : x.toNat = 2692 + 12 * i.val + j := bv_ofNat_toNat_of_lt (by omega)
    change t.getByte x = _
    rw [hft x ?_, hfv x ?_, hfu x ?_, hfg x ?_,
      hff.getByte (by simp [limbRange]) x ?_, hfe.getByte (by simp [limbRange]) x ?_]
    · exact hQuot i j hj
    all_goals
      intro r hr
      simp only [limbRange, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hr
      rw [hx]
      first
      | (subst r; omega)
      | (rcases hr with rfl | rfl <;> omega)
  have hPackTail : readBuffer t 2752 WireLayout.TAIL_BYTES = (unpackRegions (WireCodec.encodeSig sig)).tail := by
    have eqBytes (i : Nat) (hi : i < WireLayout.TAIL_BYTES) : t.getByte (word (2752 + i)) = g.getByte (word (2752 + i)) := by
      change i < 174 at hi
      have hh : (word (2752 + i)).toNat = 2752 + i := bv_ofNat_toNat_of_lt (by omega)
      rw [hft _ ?_, hfv _ ?_, hfu _ ?_]
      all_goals
        intro r hr
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hr
        rw [hh]
        first
        | (subst r; right; omega)
        | (rcases hr with rfl | rfl <;> right <;> omega)
    exact (readBuffer_eq 2752 WireLayout.TAIL_BYTES eqBytes).trans (hTail.trans hTailEnc.symm)

  have hSteps := ((((((((ha.trans hb).trans hd).trans he).trans hf).trans hg).trans hu).trans hv).trans ht)
  have hSaltCost : SignPackRunSalt.copySalt.res.cycles + 14 < 100 := by decide
  have hLimbFrame := ((((((hfb'.trans hfd').trans
    (cover (ByteFrame.of_frame hfe (by simp [limbRange])) (by simp [limbRange]))).trans
    (cover (ByteFrame.of_frame hff (by simp [limbRange])) (by simp [limbRange]))).trans hfg').trans
    hfu').trans hfv').trans (cover hft (by simp))
  have hBytes : ByteFrame frames s t := by
    refine ((ByteFrame.of_frame hfa (by simp [stackRange])).mono (r₂ := frames) ?_).trans
      (hLimbFrame.mono ?_)
    · intro a hh r hr
      simp only [stackRange, List.mem_singleton] at hr
      subst r
      exact hh _ (by simp [frames])
    · intro a hh r hr
      simp only [limbAndOutput, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · have ho := hh (0xfff4d0, 0xfff5e0) (by simp [frames])
        omega
      · exact hh _ (by simp [frames])
  have hMem : MemEqOutside frames s t := by
    have ham : MemEqOutside alignedFrames s t :=
      (hBytes.mono (by
        intro a ha r hr
        simp only [frames, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact ha _ (by simp [alignedFrames])
        · have hh := ha (80, 2928) (by simp [alignedFrames]); omega)).to_frame hSteps (by simp [alignedFrames])
    intro a ha
    by_cases h : a.toNat % 8 = 0
    · apply ham
      intro r hr
      simp only [alignedFrames, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ha _ (by simp [frames])
      · have hh := ha (80, 2926) (by simp [frames]); omega
    · exact unaligned hSteps a h
  exact ⟨t, _, _, hSteps, by omega, htp, hReturnT, hSpT.trans hsp.symm,
    SignPackRunOutput.encode t sig hctr hPackChain hPackMerkle hPackSalt hPackBits hPackQuot hPackTail,
    hMem, hBytes, SimRun.of_steps hSteps⟩

end ShrincsGolfCandidate.F139_2846.Machine.SignPackRunMain
