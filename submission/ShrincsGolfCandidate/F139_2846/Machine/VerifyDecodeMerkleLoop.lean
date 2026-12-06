import ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeMerkleCert

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeMerkleLoop

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Wire
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub (bv_ofNat_zext8)
open ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeFrame
open ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeDigits (addr)
open ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeCodec (tail)
open ShrincsGolfCandidate.F139_2846.Machine.VerifyInputs (Loaded)
open ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeChainWords (load64_eval load8_eval)
open ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeMerkleCert (At clobbers input)
open private low high from ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeMerkleCert
open private load64 load8 from ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeChainCert
open private fromMerkle from ShrincsGolfCandidate.F139_2846.Wire

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

private abbrev word := BitVec.ofNat 64

def nextPC (i : Nat) : Word := if i = 36 then 0x19e0#64 else 0x1960#64
abbrev ranges : List (Nat × Nat) := [(0x2cd8, 0x2f18)]

shrincs_block setupBlock := symRun {} verify_block_1938 0x1938#64 11

abbrev setupClobbers : List Reg := [.x12, .x13, .x14, .x15, .x16, .x17]

theorem setup (s : MachineState) (hpc : s.pc = 0x1938#64) (hsp : s.getReg .x2 = stack)
    (h11 : s.getReg .x11 = 0x00ffffffffffffff#64) (h18 : s.getReg .x18 = 0xa60#64)
    (h19 : s.getReg .x19 = 8589934584#64) :
    ∃ t, Steps verifyImage s 10 10 t ∧ At t 0 (nextPC 0) ∧ t.mem = s.mem ∧
      RegsPreserved setupClobbers s t := by
  let t := setupBlock.res.toState s
  have ht13 : t.getReg .x13 = addr (136 + 0) := by
    change s.getReg .x2 + 147#64 = _
    rw [hsp]
    rfl
  have ht17 : t.getReg .x17 = 4088#64 := by
    change s.getReg .x18 + 1432#64 = _
    rw [h18]
    rfl
  exact ⟨t, symRun_sound setupBlock codeAt_verify_block_1938 s hpc (by simp [setupBlock.res, Result.obligs, Oblig.all]),
    ⟨rfl, h11, rfl, ht13, rfl, rfl, rfl, ht17, h19⟩, rfl,
    SymState.regsPreserved (st := setupBlock.res.st) rfl s _⟩

private def branchCode := (verifyCode.drop 631).take 1
private theorem branchAt : CodeAt verifyImage 0x19dc#64 branchCode :=
  verify_codeAt_slice 631 1 (by rw [verifyCode_length]; decide)
shrincs_block branch := symRun {} branchCode 0x19dc#64 2

private theorem next (s : MachineState) (i : Nat) (hi : i ≤ 36) (hs : At s i 0x19dc#64) :
    ∃ t, Steps verifyImage s 1 1 t ∧ At t i (nextPC i) ∧ t.mem = s.mem ∧
      RegsPreserved [] s t := by
  let t := branch.res.toState s
  refine ⟨t, symRun_sound branch branchAt s hs.pc_eq (by simp [branch.res, Result.obligs, Oblig.all]),
    { hs with pc_eq := ?_ }, rfl, SymState.regsPreserved (st := branch.res.st) rfl s _⟩
  change (if s.getReg .x12 != 0#64 then 0x1960#64 else 0x19e0#64) = nextPC i
  rw [hs.count, nextPC]
  have h : word (36 - i) = 0#64 ↔ i = 36 := by
    constructor
    · intro he
      have h := congrArg BitVec.toNat he
      rw [bv_ofNat_toNat_of_lt (by omega : 36 - i < 2 ^ 64)] at h
      change 36 - i = 0 at h
      omega
    · rintro rfl
      rfl
  simp only [bne_iff_ne, h, ite_not]

private theorem broadFrame {s t : MachineState} (i : Fin 36)
    (h : MemEqOutside (VerifyDecodeMerkleCert.ranges i) s t) : MemEqOutside ranges s t := by
  apply h.mono
  intro a ha r hr
  have he := List.mem_singleton.mp hr
  subst r
  have hi := i.isLt
  have hh : a.toNat < 0x2cd8 ∨ 0x2f18 ≤ a.toNat := ha (0x2cd8, 0x2f18) (by decide)
  simp only
  omega

def Slot (s : MachineState) (raw : Bytes SIG_BYTES) (i : Fin 36) : Prop :=
  let n := (sigParts (WireCodec.decodeSig raw)).merkles i
  s.getMem (WireSlots.merkleAddr i) = (packNodeM n).1 ∧ s.getMem (WireSlots.merkleAddr i + 8#64) = (packNodeM n).2

def Stored (s : MachineState) (raw : Bytes SIG_BYTES) (i : Nat) : Prop :=
  ∀ j : Fin 36, j.val < i → Slot s raw j

private theorem preservePrior {s t : MachineState} (raw : Bytes SIG_BYTES) (i j : Fin 36) (hj : j.val < i.val)
    (hf : MemEqOutside (VerifyDecodeMerkleCert.ranges i) s t) (hs : Slot s raw j) : Slot t raw j := by
  have hm (off : Nat) (hoff : off ≤ 8) :
      t.getMem (WireSlots.merkleAddr j + word off) = s.getMem (WireSlots.merkleAddr j + word off) := by
    apply hf
    intro r hr
    have he := List.mem_singleton.mp hr
    subst r
    rw [VerifyDecodeMerkleCert.slot_addr j off hoff]
    exact .inl (by simp only; omega)
  have hm0 : t.getMem (WireSlots.merkleAddr j) = s.getMem (WireSlots.merkleAddr j) := by
    simpa only [show word 0 = 0#64 from rfl, BitVec.add_zero] using hm 0 (by decide)
  exact ⟨hm0.trans hs.1, (hm 8 (by decide)).trans hs.2⟩

private theorem stored (s t : MachineState) (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES)
    (i : Fin 36) (h : VerifyDecodeMerkleCert.Unpacked s t i) (hl : Loaded s msg pk raw)
    (hd : s.getByte (addr (136 + i.val)) = BitVec.ofNat 8 (tail raw / 139 ^ (136 + i.val) % 139))
    (hv : (WireCodec.decodeSig raw).validTail = true) : Slot t raw i := by
  have hi := i.isLt
  have hSig : SIG_BYTES = 2846 := rfl
  have hLo := VerifyDecodeWire.read s msg pk raw hl (2040 + 15 * i.val) (by omega)
  have hHi := VerifyDecodeWire.read s msg pk raw hl (2040 + 15 * i.val + 8) (by omega)
  have hp0 : input i.val = VerifyDecodeWire.wireBase + word (2040 + 15 * i.val) := by
    rw [bv_ofNat_add]
    unfold input
    congr 1
    omega
  have hp1 : input i.val + 8#64 = VerifyDecodeWire.wireBase + word (2040 + 15 * i.val + 8) := by
    rw [hp0, BitVec.add_assoc, bv_ofNat_add (2040 + 15 * i.val) 8]
  have hWireLo : (low i).eval s = raw.extractLsb' (16320 + 120 * i.val) 64 := by
    rw [low, load64_eval, hp0, hLo, show 8 * (2040 + 15 * i.val) = 16320 + 120 * i.val by omega]
  let d := VerifyDecodeCodec.digit raw ⟨136 + i.val, by omega⟩
  have hD : (load8 (addr (136 + i.val))).eval s = word d.val := by
    rw [load8_eval, hd]
    exact bv_ofNat_zext8 _ ((Nat.mod_lt _ (by decide : 0 < 139)).trans (by decide))
  have hWireHi : (high i).eval s =
      (raw.extractLsb' (16320 + 120 * i.val + 64) 64 &&& 0x00ffffffffffffff#64) ||| (word d.val <<< (56 : Nat)) := by
    change ((load8 (addr (136 + i.val))).eval s <<< (56 : Nat)) |||
      ((load64 (input i.val + 8#64)).eval s &&& 0x00ffffffffffffff#64) = _
    rw [hD, load64_eval, hp1, hHi, show 8 * (2040 + 15 * i.val + 8) = 16320 + 120 * i.val + 64 by omega]
    exact BitVec.or_comm _ _
  obtain ⟨hr, hq⟩ := (VerifyDecodeCodec.valid raw).mp hv
  have hParts := VerifyDecodeCodec.parts_eq raw hr hq
  have he : (sigParts (WireCodec.decodeSig raw)).merkles i = fromMerkle (raw.extractLsb' (16320 + 120 * i.val) 120) d := by
    rw [hParts]
    change fromMerkle ((raw.extractLsb' 16320 4320).extractLsb' (120 * i.val) 120) d = _
    rw [VerifyDecodeNodeWords.extract_extract _ _ _ _ _ (by omega)]
  obtain ⟨ha, hb⟩ := VerifyDecodeNodeWords.merkle raw (16320 + 120 * i.val) d
  dsimp only [Slot]
  rw [he]
  exact ⟨h.1.trans (hWireLo.trans ha.symm), h.2.trans (hWireHi.trans hb.symm)⟩

/-- Copy the remaining Merkle siblings and reach the salt store. -/
theorem loop (s : MachineState) (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES)
    (i k : Nat) (hend : i + k = 36) (hs : At s i (nextPC i)) (hl : Loaded s msg pk raw)
    (hd : ∀ j < 173, s.getByte (addr j) = BitVec.ofNat 8 (tail raw / 139 ^ j % 139))
    (hv : (WireCodec.decodeSig raw).validTail = true) (hStored : Stored s raw i) :
    ∃ c t, c ≤ 32 * k ∧ Steps verifyImage s c c t ∧ At t 36 0x19e0#64 ∧ Stored t raw 36 ∧
      MemEqOutside ranges s t ∧ RegsPreserved clobbers s t := by
  induction k generalizing s i with
  | zero =>
    have he : i = 36 := by omega
    subst i
    exact ⟨0, s, le_rfl, Steps.refl s, hs, hStored, MemEqOutside.refl _ s, RegsPreserved.refl _ s⟩
  | succ k ih =>
    let j : Fin 36 := ⟨i, by omega⟩
    have hs' : At s i 0x1960#64 := by simpa only [nextPC, if_neg (by omega : i ≠ 36)] using hs
    obtain ⟨a, u, ha, hsu, huAt, huWords, huMem, huReg⟩ := VerifyDecodeMerkleCert.run s j hs'
    have hSlot := stored s u msg pk raw j huWords hl (hd (136 + i) (by omega)) hv
    obtain ⟨v, huv, hvAt, hvMem, hvReg⟩ := next u (i + 1) (by omega) huAt
    have huvFrame : MemEqOutside (VerifyDecodeMerkleCert.ranges j) s v :=
      fun p hp => (congrFun hvMem p).trans (huMem p hp)
    have hvFrame := broadFrame j huvFrame
    have hvStored : Stored v raw (i + 1) := by
      intro z hz
      by_cases he : z = j
      · subst z
        simpa only [Slot, MachineState.getMem, hvMem] using hSlot
      · have hz' : z.val < i := by
          have hne : z.val ≠ i := fun h => he (Fin.ext h)
          omega
        exact preservePrior raw j z hz' huvFrame (hStored z hz')
    have hvDigits (p : Nat) (hp : p < 173) : v.getByte (addr p) = BitVec.ofNat 8 (tail raw / 139 ^ p % 139) := by
      rw [hvFrame.getByte (by decide) _ (by
        intro r hr
        have h := List.mem_singleton.mp hr
        subst r
        rw [VerifyDecodeDigits.addr_nat p (by omega)]
        exact .inr ((by decide : 0x2f18 ≤ digits.toNat).trans (Nat.le_add_right _ _))), hd p hp]
    obtain ⟨b, t, hb, hvt, htAt, htStored, htMem, htReg⟩ :=
      ih v (i + 1) (by omega) hvAt (hl.of_frame hvFrame (by decide) (by decide) (by decide)) hvDigits hvStored
    refine ⟨a + 1 + b, t, by omega, (hsu.trans huv).trans hvt, htAt, htStored, hvFrame.trans htMem, ?_⟩
    exact (huReg.trans hvReg (fun _ h => h) (by simp)).trans htReg (fun _ h => h) (fun _ h => h)

end ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeMerkleLoop
