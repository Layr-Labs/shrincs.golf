import ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeRoundHead

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeRound

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeEntry
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeModel
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeDigit
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeRoundHead

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

abbrev outputFrame : List (Nat × Nat) := [(0xfdeed0, 0xfdef28)]
abbrev roundClobbers : List Reg := [.x8, .x9, .x12, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x29, .x31]

def ownersNext (owner leaf : Word) : Word :=
  ((owner <<< 60) >>> 56) ||| leaf

shrincs_block advance := symRun {} verify_block_1d1c 0x1d1c#64 6

theorem owner_next (owner leaf : Word) (hl : leaf.toNat < 16) :
    (ownersNext owner leaf).toNat = (owner.toNat % 16) * 16 + leaf.toNat := by
  have ho : ((owner <<< 60) >>> 56).toNat = owner.toNat % 16 * 16 := by
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow,
      Nat.shiftLeft_eq]
    rw [show (2 : Nat) ^ 64 = 2 ^ 60 * 16 by decide, Nat.mul_comm owner.toNat (2 ^ 60),
      Nat.mul_mod_mul_left]
    omega
  have hsmall : owner.toNat % 16 < 2 ^ 64 := by omega
  have hbig : owner.toNat % 16 * 16 < 2 ^ 64 := by omega
  have he : ((owner <<< 60) >>> 56) = BitVec.ofNat 64 (owner.toNat % 16) <<< 4 := by
    apply BitVec.eq_of_toNat_eq
    rw [ho, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, bv_ofNat_toNat_of_lt hsmall]
    exact (Nat.mod_eq_of_lt hbig).symm
  have he' : leaf = BitVec.ofNat 64 leaf.toNat := by simp
  unfold ownersNext
  rw [he, BitVec.or_comm]
  rw [congrArg (fun x : Word => x ||| (BitVec.ofNat 64 (owner.toNat % 16) <<< 4)) he']
  rw [bv_or_shift_eq_add hl (by decide)
    (by have := Nat.mod_lt owner.toNat (by decide : 0 < 16); omega)]
  rw [bv_ofNat_toNat_of_lt (by omega)]
  omega

theorem leaf_nat (w : Word) (r : Fin 12) :
    (leafWord w r.val).toNat = w.toNat / 2 ^ (4 * r.val) % (if r.val = 11 then 8 else 16) := by
  unfold leafWord
  by_cases h : r.val = 11
  · rw [if_pos h, if_pos h]
    simp only [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rw [show (7#64 : Word).toNat = 2 ^ 3 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  · rw [if_neg h, if_neg h]
    simp only [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rw [show (15#64 : Word).toNat = 2 ^ 4 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]

private theorem head_frame (s : MachineState) (r : Fin 12) :
    MemEqOutside outputFrame s ((result r).toState s) := by
  intro a ha
  have ho := ha (0xfdeed0, 0xfdef28) (by simp [outputFrame])
  have hl : 0xfdeed0 ≤ (alignToDword (leafAddr r.val)).toNat ∧
      (alignToDword (leafAddr r.val)).toNat < 0xfdef28 := by fin_cases r <;> decide
  have hw : 0xfdeed0 ≤ (alignToDword (ownerAddr r.val)).toNat ∧
      (alignToDword (ownerAddr r.val)).toNat < 0xfdef28 := by fin_cases r <;> decide
  rw [stores, getMem_setByte_ne, getMem_setByte_ne] <;> intro he <;> (rw [he] at ho; omega)

private theorem data_frame {s t : MachineState} (hr : RodataAt verifyImage s)
    (h : MemEqOutside outputFrame s t) : RodataAt verifyImage t := by
  intro j hj
  rw [← hr j hj, dataBase_verify]
  apply h.getByte (by simp [outputFrame])
  intro rg hrg
  simp only [outputFrame, List.mem_singleton] at hrg
  subst rg
  right
  have hj' : j < 135271 := by simpa only [verifyImage, verifyRodataBytes_length] using hj
  change 0xfdef28 ≤ (BitVec.ofNat 64 (0xfdef90 + j)).toNat
  rw [bv_ofNat_toNat_of_lt (by omega)]
  omega

private theorem fixed_word (r : Fin 12) :
    leafAddr r.val ≠ ownerAddr r.val := by fin_cases r <;> decide

private theorem digit_separate (r : Fin 12) (j : Nat) (hj : j < 5) :
    leafAddr r.val ≠ digitAddr r.val j ∧ ownerAddr r.val ≠ digitAddr r.val j := by
  interval_cases j <;> fin_cases r <;> decide

theorem run (s : MachineState) (r : Fin 12) (w1 w2 w3 : Word) (owner : Nat)
    (hpc : s.pc = 0x1c2c#64) (hregs : RoundRegs s r)
    (hlimit : s.getReg .x16 = 12#64) (hw : s.getReg .x11 = w1)
    (how : s.getReg .x29 = BitVec.ofNat 64 owner)
    (hrank : rankAt s r.val = BitVec.ofNat 32 (rank w2.toNat w3.toNat r.val))
    (hdata : RodataAt verifyImage s) :
    let leaf := leafWord w1 r.val
    let ds := digits (shape r.val) 0 (weight (shape r.val)) (rank w2.toNat w3.toNat r.val)
      (width (shape r.val))
    ∃ t n cyc, Steps verifyImage s n cyc t ∧ cyc ≤ 325 ∧
      t.pc = (if r.val + 1 = 12 then 0x1d30#64 else 0x1c2c#64) ∧
      t.getReg .x12 = BitVec.ofNat 64 (r.val + 1) ∧
      t.getReg .x29 = ownersNext (BitVec.ofNat 64 owner) leaf ∧
      RegsPreserved roundClobbers s t ∧ MemEqOutside outputFrame s t ∧
      t.getByte (ownerAddr r.val) = BitVec.ofNat 8 owner ∧
      t.getByte (leafAddr r.val) = leaf.truncate 8 ∧
      (∀ j < width (shape r.val), t.getByte (digitAddr r.val j) = BitVec.ofNat 8 (ds.getD j 0)) ∧
      (∀ a, a ≠ ownerAddr r.val → a ≠ leafAddr r.val →
        (∀ j < width (shape r.val), a ≠ digitAddr r.val j) → t.getByte a = s.getByte a) := by
  let u := (result r).toState s
  have hs := steps s r hpc hregs
  have hcycles := cycles r
  have hu := fields s r _ (rank_lt ..) hrank hdata
  let sh := shape r.val
  have hlen : width sh ≤ 5 := by fin_cases r <;> decide
  have hweight : weight sh ≤ 16 := by fin_cases r <;> decide
  have hpos : width sh ≠ 0 := by fin_cases r <;> decide
  have hval := rank_in_range w2.toNat w3.toNat r
  have hdata' := data_frame hdata (head_frame s r)
  obtain ⟨v, n, c, hstep, hc, hpc', hregs', hmem, hdigits, hbytes⟩ :=
    VerifyAccBgsDecodeDigitLoop.run u r.val 0 (weight sh) (rank w2.toNat w3.toNat r.val)
      (width sh) r.isLt (Nat.zero_add _) (by rw [if_neg hpos]; exact pc s r) hu le_rfl hval
      (rank_lt ..) hdata'
  simp only [Nat.zero_add] at hdigits hbytes
  let t := advance.res.toState v
  have hlast : Steps verifyImage v 5 5 t := symRun_sound advance codeAt_verify_block_1d1c v hpc' trivial
  have hv (reg : Reg) (h₁ : reg ∉ digitClobbers) (h₂ : reg ∉ headerClobbers) :
      v.getReg reg = s.getReg reg := (hregs' reg h₁).trans (regs s r hregs reg h₂)
  have hround : t.getReg .x12 = BitVec.ofNat 64 (r.val + 1) := by
    change v.getReg .x12 + 1#64 = _
    rw [hv .x12 (by decide) (by decide), hregs.round, bv_ofNat_add]
  have hnext : t.getReg .x29 = ownersNext (BitVec.ofNat 64 owner) (leafWord w1 r.val) := by
    change ownersNext (v.getReg .x29) (v.getReg .x9) = _
    rw [hv .x29 (by decide) (by decide), how, hregs' .x9 (by decide), leaf_reg, hw]
  have hp : t.pc = if r.val + 1 = 12 then 0x1d30#64 else 0x1c2c#64 := by
    change (if t.getReg .x12 != v.getReg .x16 then 0x1c2c#64 else 0x1d30#64) = _
    rw [hround, hv .x16 (by decide) (by decide), hlimit]
    fin_cases r <;> rfl
  have hlastRegs : RegsPreserved [.x12, .x29] v t := by
    intro reg hreg
    cases reg <;> simp at hreg <;> rfl
  have hb (a : Word) :
      u.getByte a = ((s.setByte (leafAddr r.val) ((leafWord w1 r.val).truncate 8)).setByte
        (ownerAddr r.val) (BitVec.ofNat 8 owner)).getByte a := by
    have hh : (s.getReg .x29).truncate 8 = BitVec.ofNat 8 owner := by
      rw [how]
      simp
    simp only [MachineState.getByte, u, stores, hw, hh]
  refine ⟨t, (result r).steps + n + 5, (result r).cycles + c + 5, (hs.trans hstep).trans hlast,
    by change c ≤ 23 * width sh + 10 * weight sh at hc; omega, hp, hround, hnext, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro reg hreg
    refine (hlastRegs reg ?_).trans (hv reg ?_ ?_) <;>
      cases reg <;> simp_all [roundClobbers, digitClobbers, headerClobbers]
  · apply (head_frame s r).trans
    apply hmem.mono
    intro a ha rng hrng
    have hh := ha (0xfdeed0, 0xfdef28) (by simp [outputFrame])
    simp only [List.mem_singleton] at hrng
    subst rng
    omega
  · change v.getByte (ownerAddr r.val) = _
    rw [hbytes _ (fun j hj => (digit_separate r j (by omega)).2), hb, getByte_setByte_eq]
  · change v.getByte (leafAddr r.val) = _
    rw [hbytes _ (fun j hj => (digit_separate r j (by omega)).1), hb,
      getByte_setByte_ne _ _ _ _ (fixed_word r), getByte_setByte_eq]
  · exact hdigits
  · intro a ha₁ ha₂ ha₃
    change v.getByte a = s.getByte a
    rw [hbytes _ ha₃, hb, getByte_setByte_ne _ _ _ _ ha₁, getByte_setByte_ne _ _ _ _ ha₂]

end ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeRound
