import ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeChainWords

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeChainLoop

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Wire
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeChainCert (At clobbers)
open ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeFrame
open ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeDigits (addr)
open ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeCodec (tail)
open ShrincsGolfCandidate.F139_2846.Machine.VerifyInputs (Loaded)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep (SlotAt)

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

def nextPC (i : Nat) : Word := if i = 136 then 0x1938#64 else 0x1898#64
abbrev ranges : List (Nat × Nat) := [(0x2000, 0x2cc0)]

private def branchCode := (verifyCode.drop 589).take 1
private theorem branchAt : CodeAt verifyImage 0x1934#64 branchCode :=
  verify_codeAt_slice 589 1 (by rw [verifyCode_length]; decide)
shrincs_block branch := symRun {} branchCode 0x1934#64 2

private theorem next (s : MachineState) (i : Nat) (hi : i ≤ 136) (hs : At s i 0x1934#64) :
    ∃ t, Steps verifyImage s 1 1 t ∧ At t i (nextPC i) ∧ t.mem = s.mem ∧
      RegsPreserved [] s t := by
  let t := branch.res.toState s
  refine ⟨t, symRun_sound branch branchAt s hs.pc_eq (by simp [branch.res, Result.obligs, Oblig.all]),
    { hs with pc_eq := ?_ }, rfl, SymState.regsPreserved (st := branch.res.st) rfl s _⟩
  change (if s.getReg .x13 != s.getReg .x16 then 0x1898#64 else 0x1938#64) = nextPC i
  rw [hs.index, hs.count, nextPC]
  have h : BitVec.ofNat 64 i = 136#64 ↔ i = 136 := by
    constructor
    · intro he
      simpa only [bv_ofNat_toNat_of_lt (by omega : i < 2 ^ 64), show (136#64 : Word).toNat = 136 from rfl] using
        congrArg BitVec.toNat he
    · rintro rfl
      rfl
  simp only [bne_iff_ne, h, ite_not]

private theorem broadFrame {s t : MachineState} (i : Fin 136)
    (h : MemEqOutside (VerifyDecodeChainCert.ranges i) s t) : MemEqOutside ranges s t := by
  apply h.mono
  intro a ha r hr
  have he := List.mem_singleton.mp hr
  subst r
  have hi := i.isLt
  have hh : a.toNat < 8192 ∨ 11456 ≤ a.toNat := ha (0x2000, 0x2cc0) (by decide)
  simp only
  omega

private theorem slot_addr (i : Fin 136) (off : Nat) (ho : off ≤ 16) :
    (WireSlots.chainAddr i + BitVec.ofNat 64 off).toNat = 8192 + 24 * i.val + off := by
  have hi := i.isLt
  simp only [WireSlots.chainAddr, WireSlots.base, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem preservePrior {s t : MachineState} (i j : Fin 136) (hj : j.val < i.val)
    (hf : MemEqOutside (VerifyDecodeChainCert.ranges i) s t) (node : NodeC)
    (hs : SlotAt s (WireSlots.chainAddr j) node) : SlotAt t (WireSlots.chainAddr j) node := by
  have hm (off : Nat) (hoff : off ≤ 16) :
      t.getMem (WireSlots.chainAddr j + BitVec.ofNat 64 off) =
        s.getMem (WireSlots.chainAddr j + BitVec.ofNat 64 off) := by
    apply hf
    intro r hr
    have he := List.mem_singleton.mp hr
    subst r
    rw [slot_addr j off hoff]
    exact .inl (by simp only; omega)
  have hm0 : t.getMem (WireSlots.chainAddr j) = s.getMem (WireSlots.chainAddr j) := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using hm 0 (by decide)
  exact ⟨hm0.trans hs.1, (hm 8 (by decide)).trans hs.2.1, (hm 16 (by decide)).trans hs.2.2⟩

def Stored (s : MachineState) (raw : Bytes SIG_BYTES) (i : Nat) : Prop :=
  ∀ j : Fin 136, j.val < i → SlotAt s (WireSlots.chainAddr j) ((sigParts (WireCodec.decodeSig raw)).chains j)

/-- Copy all remaining chain nodes, preserving the decoded numeric fields. -/
theorem loop (s : MachineState) (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES)
    (i k : Nat) (hend : i + k = 136) (hs : At s i (nextPC i)) (hl : Loaded s msg pk raw)
    (hd : ∀ j < 173, s.getByte (addr j) = BitVec.ofNat 8 (tail raw / 139 ^ j % 139))
    (hv : (WireCodec.decodeSig raw).validTail = true) (hStored : Stored s raw i) :
    ∃ c t, c ≤ 41 * k ∧ Steps verifyImage s c c t ∧ At t 136 0x1938#64 ∧ Stored t raw 136 ∧
      MemEqOutside ranges s t ∧ RegsPreserved clobbers s t := by
  induction k generalizing s i with
  | zero =>
    have he : i = 136 := by omega
    subst i
    exact ⟨0, s, le_rfl, Steps.refl s, hs, hStored, MemEqOutside.refl _ s, RegsPreserved.refl _ s⟩
  | succ k ih =>
    let j : Fin 136 := ⟨i, by omega⟩
    have hs' : At s i 0x1898#64 := by simpa only [nextPC, if_neg (by omega : i ≠ 136)] using hs
    obtain ⟨a, u, ha, hsu, huAt, huWords, huMem, huReg⟩ := VerifyDecodeChainCert.run s j hs'
    have hSlot := VerifyDecodeChainWords.stored s u msg pk raw j huWords hl (hd i (by omega)) hv
    obtain ⟨v, huv, hvAt, hvMem, hvReg⟩ := next u (i + 1) (by omega) huAt
    have huvFrame : MemEqOutside (VerifyDecodeChainCert.ranges j) s v :=
      fun p hp => (congrFun hvMem p).trans (huMem p hp)
    have hvFrame := broadFrame j huvFrame
    have hvStored : Stored v raw (i + 1) := by
      intro z hz
      by_cases he : z = j
      · subst z
        simpa only [SlotAt, MachineState.getMem, hvMem] using hSlot
      · have hz' : z.val < i := by
          have hne : z.val ≠ i := fun h => he (Fin.ext h)
          omega
        exact preservePrior j z hz' huvFrame _ (hStored z hz')
    have hvDigits (p : Nat) (hp : p < 173) : v.getByte (addr p) = BitVec.ofNat 8 (tail raw / 139 ^ p % 139) := by
      rw [hvFrame.getByte (by decide) _ (by
        intro r hr
        have h := List.mem_singleton.mp hr
        subst r
        rw [VerifyDecodeDigits.addr_nat p (by omega)]
        exact .inr ((by decide : 0x2cc0 ≤ digits.toNat).trans (Nat.le_add_right _ _))), hd p hp]
    obtain ⟨b, t, hb, hvt, htAt, htStored, htMem, htReg⟩ :=
      ih v (i + 1) (by omega) hvAt (hl.of_frame hvFrame (by decide) (by decide) (by decide)) hvDigits hvStored
    refine ⟨a + 1 + b, t, by omega, (hsu.trans huv).trans hvt, htAt, htStored, hvFrame.trans htMem, ?_⟩
    exact (huReg.trans hvReg (fun _ h => h) (by simp)).trans htReg (fun _ h => h) (fun _ h => h)

end ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeChainLoop
