import ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeDigits

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeBatches

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.TailLimbs
open ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeFrame
open ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeDigits (addr addr_nat addr_add)
open ShrincsGolfCandidate.F139_2846.Machine.VerifyTailRadix (limbLimit)

abbrev ranges : List (Nat × Nat) := VerifyDecodePop.ranges ++ VerifyDecodeDigits.ranges

structure At (s : MachineState) (tail i : Nat) (words : List (BitVec 32)) : Prop where
  pc : s.pc = (if i = 43 then 0x156c#64 else 0x1520#64)
  radix4 : s.getReg .x8 = 373301041#64
  offset : s.getReg .x9 = BitVec.ofNat 64 (4 * i)
  saltSrc : s.getReg .x18 = 0xa60#64
  digitPtr : s.getReg .x19 = addr (4 * i)
  stop : s.getReg .x21 = 172#64
  radix : s.getReg .x22 = 139#64
  mask32 : s.getReg .x20 = 0xffffffff#64
  limbsAt : VerifyDecodePop.At s words
  value : limbValue words = tail / 139 ^ (4 * i)
  nonempty : words ≠ []
  norm : 0 < i → VerifyTailValue.Normalized words
  written : ∀ j < 4 * i, s.getByte (addr j) = BitVec.ofNat 8 (tail / 139 ^ j % 139)

theorem pop_frame {s t : MachineState} (h : MemEqOutside VerifyDecodePop.ranges s t)
    (j : Nat) (hj : j < 173) : t.getByte (addr j) = s.getByte (addr j) := by
  apply h.getByte (by decide)
  intro r hr
  simp only [VerifyDecodePop.ranges, List.mem_cons, List.not_mem_nil, or_false] at hr
  have hd : digits.toNat = stack.toNat + 11 := by decide
  have hl : limbs.toNat = stack.toNat + 184 := by decide
  rw [addr_nat j (by omega), hd]
  obtain rfl | rfl := hr
  · exact .inr (by omega)
  · exact .inl (by omega)

/-- One batch preserves the caller's frame, obtains the next quotient, and
    appends four decoded digits to the prefix. -/
theorem one (s : MachineState) (tail i : Nat) (words : List (BitVec 32))
    (hi : i < 43) (hs : At s tail i words) :
    ∃ steps cycles t quot, steps ≤ cycles ∧
      cycles ≤ 17 * words.length + 9 * (words.length - quot.length) + 86 ∧
      Steps verifyImage s steps cycles t ∧ quot.length ≤ words.length ∧
      At t tail (i + 1) quot ∧ MemEqOutside ranges s t := by
  have hpc : s.pc = 0x1520#64 := by simpa only [if_neg (show i ≠ 43 by omega)] using hs.pc
  obtain ⟨k, c, u, quot, hkc, hc, hsu, huPc, hu0, hvalue, hlen, hne, hnorm, hu, hru, hmu⟩ :=
    VerifyDecodeBatch.call s words hpc hs.limbsAt hs.radix4
  obtain ⟨v, huv, hvPc, hv11, hv12, hmv, hrv⟩ := VerifyDecodeBatch.setup u huPc
  have hb : limbValue words % 139 ^ 4 < 139 ^ 4 := Nat.mod_lt _ (by decide)
  obtain ⟨w, hvw, hwPc, hrw, hmw, hwPrior, hwDigits⟩ :=
    VerifyDecodeDigits.write v (4 * i) 4 (limbValue words % 139 ^ 4) (by decide) (by omega) hb hvPc
      ((hrv _ (by decide)).trans hu0) hv11 (hv12.trans ((hru _ (by decide)).trans hs.digitPtr))
      ((hrv _ (by decide)).trans ((hru _ (by decide)).trans hs.radix))
  have hp9 : w.getReg .x9 = BitVec.ofNat 64 (4 * i) :=
    (hrw _ (by decide)).trans ((hrv _ (by decide)).trans ((hru _ (by decide)).trans hs.offset))
  have hp21 : w.getReg .x21 = 172#64 :=
    (hrw _ (by decide)).trans ((hrv _ (by decide)).trans ((hru _ (by decide)).trans hs.stop))
  obtain ⟨t, hwt, htPc, ht9, ht19, hmt, hrt⟩ := VerifyDecodeBatch.advance w i hi hwPc hp9 hp21
  have hFrame : MemEqOutside VerifyDecodeDigits.ranges u t := by
    intro a ha
    simpa only [MachineState.getMem, hmt, hmv] using hmw a ha
  have hsp : t.getReg .x2 = stack :=
    (hrt _ (by decide)).trans ((hrw _ (by decide)).trans ((hrv _ (by decide)).trans hu.stackReg))
  have htLimbs : VerifyDecodePop.At t quot := hu.of_frame hsp hFrame
    (by intro r hr; simp only [VerifyDecodeDigits.ranges, List.mem_singleton] at hr; subst r; exact .inl (by omega))
    (by
      intro a ha _ r hr
      simp only [VerifyDecodeDigits.ranges, List.mem_singleton] at hr
      subst r
      exact .inr ha)
  refine ⟨_, _, t, quot, by omega, by omega, ((hsu.trans huv).trans hvw).trans hwt, hlen,
    ⟨htPc, ?_, ht9, ?_, ?_, (hrt _ (by decide)).trans hp21, ?_, ?_, htLimbs, ?_, hne hs.nonempty,
      fun _ => hnorm, ?_⟩, hmu.append hFrame⟩
  · exact (hrt _ (by decide)).trans ((hrw _ (by decide)).trans
      ((hrv _ (by decide)).trans ((hru _ (by decide)).trans hs.radix4)))
  · exact (hrt _ (by decide)).trans ((hrw _ (by decide)).trans
      ((hrv _ (by decide)).trans ((hru _ (by decide)).trans hs.saltSrc)))
  · rw [ht19, hrw _ (by decide : (.x19 : Reg) ∉ VerifyDecodeBatch.digitClobbers), hrv _ (by decide : (.x19 : Reg) ∉ [.x11, .x12]),
      hru _ (by decide), hs.digitPtr, addr_add (4 * i) 4]
    congr 1
  · exact (hrt _ (by decide)).trans ((hrw _ (by decide)).trans
      ((hrv _ (by decide)).trans ((hru _ (by decide)).trans hs.radix)))
  · exact (hrt _ (by decide)).trans ((hrw _ (by decide)).trans
      ((hrv _ (by decide)).trans ((hru _ (by decide)).trans hs.mask32)))
  · rw [hvalue, hs.value, Nat.div_div_eq_div_mul, ← pow_add]
    congr 2
  · intro j hj
    have htByte : t.getByte (addr j) = w.getByte (addr j) := by
      simp only [MachineState.getByte, MachineState.getMem, hmt]
    rw [htByte]
    by_cases hj' : j < 4 * i
    · rw [hwPrior _ hj']
      have hvByte : v.getByte (addr j) = u.getByte (addr j) := by
        simp only [MachineState.getByte, MachineState.getMem, hmv]
      rw [hvByte, pop_frame hmu j (by omega), hs.written j hj']
    · let q : Fin 4 := ⟨j - 4 * i, by omega⟩
      have he : 4 * i + q.val = j := by dsimp [q]; omega
      rw [← he, hwDigits _ q.isLt, hs.value]
      have h := VerifyTailRadix.batch_digit tail i hi q
      rw [VerifyTailRadix.prefix_product i hi.le] at h
      rw [h]

def limbWork (i : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => limbLimit i + limbWork (i + 1) k

/-- Account for the decreasing limb width and charge each discarded
    limb just once across the batch loop. -/
theorem loop (s : MachineState) (tail i k : Nat) (hEnd : i + k = 43)
    (hTail : tail < 2 ^ 1392) (words : List (BitVec 32)) (hs : At s tail i words) :
    ∃ steps cycles t quot, steps ≤ cycles ∧
      cycles ≤ 17 * limbWork i k + 86 * k + 9 * (words.length - quot.length) ∧
      Steps verifyImage s steps cycles t ∧ quot.length ≤ words.length ∧
      At t tail 43 quot ∧ MemEqOutside ranges s t := by
  induction k generalizing s i words with
  | zero =>
    have hi : i = 43 := by omega
    subst i
    exact ⟨0, 0, s, words, le_rfl, Nat.zero_le _, Steps.refl s, le_rfl, hs, MemEqOutside.refl _ _⟩
  | succ k ih =>
    have hi : i < 43 := by omega
    have hl : words.length ≤ limbLimit i := by
      by_cases h : i = 0
      · subst i
        exact hs.limbsAt.size
      · exact VerifyTailRadix.batch_limbs tail hTail i hi.le words (hs.norm (by omega))
          (by rw [VerifyTailRadix.prefix_product i hi.le]; exact hs.value)
    obtain ⟨ks, cs, u, mid, hks, hcs, hsu, hmid, hu, hmu⟩ := one s tail i words hi hs
    obtain ⟨kt, ct, t, quot, hkt, hct, hut, hquot, ht, hmt⟩ :=
      ih u (i + 1) (by omega) mid hu
    refine ⟨ks + kt, cs + ct, t, quot, by omega, ?_, hsu.trans hut, hquot.trans hmid, ht, hmu.trans hmt⟩
    simp only [limbWork]
    omega

end ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeBatches
