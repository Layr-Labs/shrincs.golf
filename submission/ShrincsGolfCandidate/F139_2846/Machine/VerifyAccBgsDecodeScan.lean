import ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeTable

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeScan

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.OccOwner
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeEntry (sign_extend_small)
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeModel
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeTable

set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

private abbrev addressCode := verify_block_1cdc.take 4
private abbrev compareCode := (verify_block_1cdc.drop 5).take 5

shrincs_block addressBlock := symRun {} addressCode 0x1cdc#64 5
shrincs_block compareBlock := symRun {} compareCode 0x1cf0#64 6

abbrev clobbers : List Reg := [.x18, .x22, .x23, .x25, .x26]

structure ScanInput (s : MachineState) (sh : Shape) (k sum digit value : Nat) : Prop where
  pc : s.pc = 0x1cdc#64
  base : s.getReg .x24 = BitVec.ofNat 64 (rowAddress sh k)
  sum : s.getReg .x8 = BitVec.ofNat 64 sum
  negDigit : s.getReg .x23 = 0#64 - BitVec.ofNat 64 digit
  prevDigit : s.getReg .x22 = BitVec.ofNat 64 digit - 1#64
  rank : s.getReg .x18 = BitVec.ofNat 64 value

private theorem scale (n : Nat) (hn : n < 2 ^ 32) :
    (BitVec.ofNat 64 n <<< 32) >>> 31 = BitVec.ofNat 64 (2 * n) := by
  apply BitVec.eq_of_toNat_eq
  have hn' : 2 * n < 2 ^ 64 := by omega
  have hm : n * 2 ^ 32 < 2 ^ 64 := by omega
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq, bv_ofNat_toNat_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt hm,
    bv_ofNat_toNat_of_lt hn']
  omega

private theorem subw_of_le (x y : Word) (hy : y ≤ x) (hx : x < 0x80000000#64) :
    (wordResult .sub (x.truncate 32) (y.truncate 32)).signExtend 64 = x - y := by
  have hy' : y.toNat ≤ x.toNat := hy
  have hx' : x.toNat < 2 ^ 31 := hx
  have hsub : wordResult .sub (x.truncate 32) (y.truncate 32) =
      BitVec.ofNat 32 (x.toNat - y.toNat) := by
    change x.truncate 32 - y.truncate 32 = _
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  rw [hsub, sign_extend_small _ (by omega)]
  exact (bv_ofNat_sub hy' x.isLt).symm.trans (by simp)

private theorem count_lt (sh : Shape) (k n : Nat)
    (hk : k < width sh) (hn : n ≤ weight sh) : ways sh (k + 1) n < 65536 := by
  have hw : width sh ≤ 5 := by fin_cases sh <;> decide
  have hs : weight sh ≤ 16 := by fin_cases sh <;> decide
  have hc : ∀ sh : Shape, ∀ k : Fin 5, ∀ n : Fin 17,
      ways sh (k.val + 1) n.val < 65536 := by decide +kernel
  exact hc sh ⟨k, by omega⟩ ⟨n, by omega⟩

private theorem load_half (s : MachineState) (hp : s.pc = 0x1cec#64)
    (hv : accessValid (s.getReg .x25) 2 = true) :
    Steps verifyImage s 1 1
      ((s.setReg .x26 (LoadKind.fromWord .hu
        (s.getMem (alignToDword (s.getReg .x25))) (byteOffset (s.getReg .x25)))).setPC 0x1cf0#64) := by
  have hf : fetch verifyImage s = some (.base (.LHU .x26 .x25 0#12)) := by
    exact (CodeAt.fetch_at codeAt_verify_block_1cdc 4 0x000cdd03#32 (by decide) s hp).trans rfl
  refine Steps.step hf ?_ (Steps.refl _)
  simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, LoadKind.fromWord,
    MachineState.getHalfword, signExtend12, hv, hp]

theorem scan_step (s : MachineState) (sh : Shape) (k sum digit value : Nat)
    (hs : ScanInput s sh k sum digit value) (hr : RodataAt verifyImage s)
    (hk : k < width sh) (hSum : sum ≤ weight sh) (hd : digit ≤ sum)
    (hval : value < 2353) :
    let count := ways sh (k + 1) (sum - digit)
    ∃ t, Steps verifyImage s 10 10 t ∧
      RegsPreserved clobbers s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      (if value < count then
        t.pc = 0x1d04#64 ∧ t.getReg .x25 = BitVec.ofNat 64 value ∧
          t.getReg .x22 = BitVec.ofNat 64 digit
       else ScanInput t sh k sum (digit + 1) (value - count)) := by
  let u := addressBlock.res.toState s
  let a := halfAddress sh k (sum - digit)
  let count := ways sh (k + 1) (sum - digit)
  have hc := count_lt sh k (sum - digit) hk (by omega)
  have hw : weight sh ≤ 16 := by fin_cases sh <;> decide
  have hwidth : width sh ≤ 5 := by fin_cases sh <;> decide
  have hsh := sh.isLt
  have haddr : a + 2 ≤ MEMORY_BYTES := by dsimp [a, halfAddress, rowAddress, waysBase, MEMORY_BYTES]; omega
  have halign : a % 2 = 0 := by dsimp [a, halfAddress, rowAddress, waysBase]; omega
  have hu : u.getReg .x25 = BitVec.ofNat 64 a := by
    change s.getReg .x24 + ((s.getReg .x8 + s.getReg .x23) <<< 32 >>> 31) = _
    rw [hs.base, hs.sum, hs.negDigit]
    rw [show ∀ x y : Word, x + (0#64 - y) = x - y from by
      intro x y; simp [BitVec.sub_eq_add_neg],
      bv_ofNat_sub hd (by omega), scale _ (by omega), bv_ofNat_add]
    rfl
  have ha := bv_ofNat_toNat_of_lt (n := a) (by unfold MEMORY_BYTES at haddr; omega)
  have hfirst : Steps verifyImage s 4 4 u :=
    symRun_sound addressBlock (CodeAt.sub codeAt_verify_block_1cdc 0 4 (by decide)) s hs.pc trivial
  have hvalid : accessValid (u.getReg .x25) 2 = true := by
    rw [hu]
    exact accessValid_of_nat _ _ (by rwa [ha]) (by rwa [ha])
  let v := (u.setReg .x26 (LoadKind.fromWord .hu
    (u.getMem (alignToDword (u.getReg .x25))) (byteOffset (u.getReg .x25)))).setPC 0x1cf0#64
  have hmid : Steps verifyImage u 1 1 v := load_half u rfl hvalid
  have hv : v.getReg .x26 = BitVec.ofNat 64 count := by
    change LoadKind.fromWord .hu (s.getMem (alignToDword (u.getReg .x25)))
      (byteOffset (u.getReg .x25)) = _
    rw [hu]
    exact load_count s hr sh k (sum - digit) hk (by omega)
  have hrank : v.getReg .x18 = BitVec.ofNat 64 value := by exact hs.rank
  let t := compareBlock.res.toState v
  have hlast : Steps verifyImage v 5 5 t := symRun_sound compareBlock
    (CodeAt.sub codeAt_verify_block_1cdc 5 5 (by decide)) v rfl trivial
  have hcomp : (!BitVec.ult (v.getReg .x18) (v.getReg .x26)) =
      decide (count ≤ value) := by
    rw [bv_uge_eq, hv, hrank, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
  have hpc : t.pc = if count ≤ value then 0x1cdc#64 else 0x1d04#64 := by
    change (if !BitVec.ult (v.getReg .x18) (v.getReg .x26) then 0x1cdc#64 else 0x1d04#64) = _
    simp only [hcomp, decide_eq_true_eq]
  have hinc : t.getReg .x22 = BitVec.ofNat 64 digit := by
    change s.getReg .x22 + 1#64 = _
    rw [hs.prevDigit]
    simp
  have hframe : RegsPreserved clobbers s t := by
    intro r hr
    cases r <;> simp [clobbers] at hr <;> rfl
  refine ⟨t, hfirst.trans (hmid.trans hlast), hframe, fun _ => rfl, ?_⟩
  by_cases hv' : value < count
  · rw [if_pos hv']
    exact ⟨by rw [hpc, if_neg (by omega)], hrank, hinc⟩
  · rw [if_neg hv']
    have hle : count ≤ value := by omega
    refine ⟨by rw [hpc, if_pos hle], hs.base, hs.sum, ?_, ?_, ?_⟩
    · change s.getReg .x23 + (~~~0#64) = _
      rw [hs.negDigit, ← bv_ofNat_add]
      rw [show (~~~0#64 : Word) = -1#64 by rfl, BitVec.add_neg_eq_sub, BitVec.sub_sub]
    · rw [hinc, ← bv_ofNat_add]
      exact (BitVec.add_sub_cancel _ _).symm
    · change (wordResult .sub ((v.getReg .x18).truncate 32) ((v.getReg .x26).truncate 32)).signExtend 64 = _
      rw [hrank, hv, subw_of_le, bv_ofNat_sub hle (by omega)]
      · change (BitVec.ofNat 64 count).toNat ≤ (BitVec.ofNat 64 value).toNat
        simpa [bv_ofNat_toNat_of_lt (n := count) (by omega),
          bv_ofNat_toNat_of_lt (n := value) (by omega)] using hle
      · change (BitVec.ofNat 64 value).toNat < (0x80000000#64 : Word).toNat
        rw [bv_ofNat_toNat_of_lt (by omega)]
        change value < 2147483648
        omega

private theorem scan_digit_ge (row : Nat → Nat) (sum fuel digit value : Nat) :
    digit ≤ (RankedWords.scan row sum fuel digit value).1 := by
  induction fuel generalizing digit value with
  | zero => rfl
  | succ fuel ih =>
    rw [RankedWords.scan]
    split
    · exact le_rfl
    · exact (Nat.le_succ digit).trans (ih _ _)

theorem scan (s : MachineState) (sh : Shape) (k sum digit value fuel : Nat)
    (hs : ScanInput s sh k sum digit value) (hr : RodataAt verifyImage s)
    (hk : k < width sh) (hSum : sum ≤ weight sh) (hbound : digit + fuel ≤ sum)
    (hval : value < 2353) (hmass : value < mass (ways sh (k + 1)) sum fuel digit) :
    let picked := RankedWords.scan (ways sh (k + 1)) sum fuel digit value
    ∃ t n, Steps verifyImage s n n t ∧ n = 10 * (picked.1 + 1 - digit) ∧
      RegsPreserved clobbers s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.pc = 0x1d04#64 ∧ t.getReg .x25 = BitVec.ofNat 64 picked.2 ∧
      t.getReg .x22 = BitVec.ofNat 64 picked.1 := by
  induction fuel generalizing digit value s with
  | zero =>
    have hv : value < ways sh (k + 1) (sum - digit) := hmass
    obtain ⟨t, hs', hregs, hmem, hp⟩ :=
      scan_step s sh k sum digit value hs hr hk hSum (by omega) hval
    rw [if_pos hv] at hp
    exact ⟨t, 10, hs', by change 10 = 10 * (digit + 1 - digit); omega, hregs, hmem, hp⟩
  | succ fuel ih =>
    let count := ways sh (k + 1) (sum - digit)
    obtain ⟨t, hs', hregs, hmem, hp⟩ :=
      scan_step s sh k sum digit value hs hr hk hSum (by omega) hval
    change (if value < count then _ else _) at hp
    by_cases hlt : value < count
    · simp only [RankedWords.scan, show ways sh (k + 1) (sum - digit) = count from rfl, if_pos hlt]
      rw [if_pos hlt] at hp
      exact ⟨t, 10, hs', by change 10 = 10 * (digit + 1 - digit); omega, hregs, hmem, hp⟩
    · rw [if_neg hlt] at hp
      have hm : value - count < mass (ways sh (k + 1)) sum fuel (digit + 1) := by
        change value < count + mass (ways sh (k + 1)) sum fuel (digit + 1) at hmass
        omega
      obtain ⟨u, n, hu, hn, hregs', hmem', hpost⟩ :=
        ih t (digit + 1) (value - count) hp (RodataAt.of_getMem_eq hr hmem)
          (by omega) (by omega) hm
      simp only [RankedWords.scan, show ways sh (k + 1) (sum - digit) = count from rfl, if_neg hlt]
      have hge := scan_digit_ge (ways sh (k + 1)) sum fuel (digit + 1) (value - count)
      exact ⟨u, 10 + n, hs'.trans hu, by omega,
        fun r h => (hregs' r h).trans (hregs r h), fun a => (hmem' a).trans (hmem a), hpost⟩

end ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeScan
