import ShrincsGolfCandidate.F139_2846.Machine.SignPackRunNodes

namespace ShrincsGolfCandidate.F139_2846.Machine.SignPackRunFlags

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.SignPackRunFrame
open ShrincsGolfCandidate.F139_2846.Machine.SignPackRunNodes (Kind Cursor)
open ShrincsGolfCandidate.F139_2846.Machine.SignPackRunBitField (bitAddress)

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

private abbrev word := BitVec.ofNat 64

def flagAddr (i : Nat) : Word := word (0x2010 + 24 * i)
def flagByte (i : Nat) : Word := bitAddress (i / 8)

private def preCode := sign_block_2950.take 3
private def combineCode := (sign_block_2950.drop 4).take 4
private def chainNextCode := (sign_block_2950.drop 9).take 3

shrincs_block flagHead := symRun {} preCode 0x2950#64 4
shrincs_block combine := symRun {} combineCode 0x2960#64 5
shrincs_block chainNext := symRun {} chainNextCode 0x2974#64 4
shrincs_block merkleNext := symRun {} sign_block_29f0 0x29f0#64 5

private theorem slot_addr (i : Nat) :
    word (Kind.slot .chain i) + 24#64 = flagAddr i := by
  change word (24 * (i + 341)) + word 24 = word (0x2010 + 24 * i)
  rw [bv_ofNat_add]
  congr 1
  omega

private theorem div_index (i : Nat) (hi : i < 136) :
    BinOp.eval (.w .srl) (word i) 3#64 = word (i / 8) := by
  interval_cases i <;> decide +kernel

private theorem mod_index (i : Nat) (hi : i < 136) :
    (word i &&& 7#64).toNat % 64 = i % 8 := by
  rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt (by omega)]
  change (i &&& (2^3 - 1)) % 64 = i % 8
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]

def combineByte (a : Byte) (f : Word) (i : Nat) : Byte :=
  ((a.zeroExtend 64) ||| (f <<< (i % 8))).truncate 8

theorem combine_getLsbD (a : Byte) (f : BitVec 1) (i j : Nat) (hj : j < 8) :
    (combineByte a (f.zeroExtend 64) i).getLsbD j =
      (a.getLsbD j || (decide (j = i % 8) && f.getLsbD 0)) := by
  unfold combineByte
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.zeroExtend, hj, decide_true, Bool.true_and,
    show j < 64 by omega, show j - i % 8 < 64 by omega]
  by_cases he : j = i % 8
  · simp [he]
  · by_cases h : i % 8 ≤ j
    · have hh := BitVec.getLsbD_of_ge f (j - i % 8) (by omega)
      simp [he, h, hh]
    · simp [he, h, show j < i % 8 by omega]

/-- Insert the chain's extra bit into its byte and advance the chain cursor. -/
theorem insert (s : MachineState) (i : Nat) (hi : i < 136)
    (hp : s.pc = 0x2950#64) (h15 : s.getReg .x15 = word (Kind.slot .chain i))
    (h10 : s.getReg .x10 = word i) (h11 : s.getReg .x11 = word (Kind.out .chain i))
    (h12 : s.getReg .x12 = word (Kind.out .chain i + 8))
    (h13 : s.getReg .x13 = 136#64) (h14 : s.getReg .x14 = 24#64) :
    ∃ t, Steps signImage s 12 12 t ∧
      (if i + 1 = 136 then t.pc = 0x2980#64 else Cursor t .chain (i + 1)) ∧
      t.getByte (flagByte i) = combineByte (s.getByte (flagByte i)) (s.getMem (flagAddr i)) i ∧
      ByteFrame [(2675 + i / 8, 2675 + i / 8 + 1)] s t ∧
      RegsPreserved [.x5, .x10, .x11, .x12, .x15, .x16, .x17] s t := by
  let u := flagHead.res.toState s
  have ha : accessValid (s.getReg .x15 + 24#64) 8 = true := by
    rw [h15, slot_addr]
    have hh : (flagAddr i).toNat = 0x2010 + 24 * i := bv_ofNat_toNat_of_lt (by omega)
    exact accessValid_of_nat (flagAddr i) 8 (by rw [hh]; change _ ≤ 2 ^ 24; omega) (by rw [hh]; omega)
  have ho : flagHead.res.obligs s := ha
  have hs : Steps signImage s 3 3 u :=
    symRun_sound flagHead (CodeAt.sub codeAt_sign_block_2950 0 3 (by decide)) s hp ho
  have hdiv : u.getReg .x16 = word (i / 8 + 0x7ff) := by
    change BinOp.eval (.w .srl) (s.getReg .x10) 3#64 + 0x7ff#64 = _
    rw [h10, div_index i hi]
    exact bv_ofNat_add (i / 8) 0x7ff
  have hbitAddr : u.getReg .x16 + signExtend12 0x274#12 = flagByte i := by
    rw [hdiv, show signExtend12 0x274#12 = word 0x274 by decide, bv_ofNat_add]
    unfold flagByte bitAddress
    congr 1
    omega
  have hav : accessValid (flagByte i) 1 = true := by
    apply accessValid_of_nat <;>
      rw [show (flagByte i).toNat = 2675 + i / 8 by
        exact bv_ofNat_toNat_of_lt (by omega)]
    · change _ ≤ 2 ^ 24; omega
    · omega
  have hload : fetch signImage u = some (.base (.LBU .x17 .x16 0x274#12)) :=
    (CodeAt.fetch_at codeAt_sign_block_2950 3 _ rfl u rfl).trans rfl
  let v := (u.setReg .x17 ((s.getByte (flagByte i)).zeroExtend 64)).setPC 0x2960#64
  have hloadStep : Steps signImage u 1 1 v := by
    simpa only [hbitAddr, v, show u.pc + 4#64 = 0x2960#64 from rfl,
      show u.getByte (flagByte i) = s.getByte (flagByte i) from rfl] using
      Steps.of_lbu hload (hbitAddr ▸ hav)
  let w := combine.res.toState v
  have hc : Steps signImage v 4 4 w :=
    symRun_sound combine (CodeAt.sub codeAt_sign_block_2950 4 4 (by decide)) v rfl trivial
  have hreg16 : w.getReg .x16 = u.getReg .x16 := by rfl
  have hstore : fetch signImage w = some (.base (.SB .x16 .x15 0x274#12)) :=
    (CodeAt.fetch_at codeAt_sign_block_2950 8 _ rfl w rfl).trans rfl
  have hbyte : (w.getReg .x15).truncate 8 = combineByte (s.getByte (flagByte i)) (s.getMem (flagAddr i)) i := by
    change (((s.getByte (flagByte i)).zeroExtend 64) |||
      (s.getMem (s.getReg .x15 + 24#64) <<< ((s.getReg .x10 &&& 7#64).toNat % 64))).truncate 8 = _
    rw [h15, slot_addr, h10, mod_index i hi]
    rfl
  let z := (w.setByte (flagByte i) (combineByte (s.getByte (flagByte i)) (s.getMem (flagAddr i)) i)).setPC 0x2974#64
  have hz : Steps signImage w 1 1 z := by
    have hh : accessValid (w.getReg .x16 + signExtend12 0x274#12) 1 = true := by
      rwa [hreg16, hbitAddr]
    simpa only [hreg16, hbitAddr, hbyte, z, show w.pc + 4#64 = 0x2974#64 from rfl] using Steps.of_sb hstore hh
  let t := chainNext.res.toState z
  have ht := symRun_sound chainNext (CodeAt.sub codeAt_sign_block_2950 9 3 (by decide)) z rfl trivial
  have htMem : t.mem = (s.setByte (flagByte i) (combineByte (s.getByte (flagByte i)) (s.getMem (flagAddr i)) i)).mem := rfl
  have hZ10 : z.getReg .x10 = word (i + 1) := by
    change s.getReg .x10 + 1#64 = _
    rw [h10]
    exact bv_ofNat_add _ _
  have hZ13 : z.getReg .x13 = 136#64 := h13
  have htPc : t.pc = (if i + 1 = 136 then 0x2980#64 else 0x2900#64) := by
    change (if z.getReg .x10 != z.getReg .x13 then 0x2900#64 else 0x2980#64) = _
    rw [hZ10, hZ13]
    have hh : word (i + 1) = 136#64 ↔ i + 1 = 136 := by
      constructor
      · intro he
        have hn := congrArg BitVec.toNat he
        rw [bv_ofNat_toNat_of_lt (by omega)] at hn
        exact hn
      · intro he
        rw [he]
    simp [hh]
  refine ⟨t, ((((hs.trans hloadStep).trans hc).trans hz).trans ht), ?_, ?_, ?_, ?_⟩
  · split
    · rename_i h
      simpa only [h, if_true] using htPc
    · rename_i h
      refine ⟨by simpa only [h, if_false, Kind.headPC] using htPc, hZ10, ?_, ?_, h13, h14⟩
      · change s.getReg .x11 + 15#64 = _
        rw [h11, bv_ofNat_add]
        congr 1
      · change s.getReg .x12 + 15#64 = _
        rw [h12, bv_ofNat_add]
        congr 1
  · have he : t.getByte (flagByte i) = (s.setByte (flagByte i)
        (combineByte (s.getByte (flagByte i)) (s.getMem (flagAddr i)) i)).getByte (flagByte i) := by
      simp only [MachineState.getByte, MachineState.getMem, htMem]
    rw [he, getByte_setByte_eq]
  · apply singleFrame htMem
    exact bv_ofNat_toNat_of_lt (by omega)
  · intro r hr
    cases r <;> simp at hr
    all_goals rfl

/-- Advance the authentication-path cursor after both payload stores. -/
theorem merkle_advance (s : MachineState) (i : Nat) (hi : i < 36)
    (hp : s.pc = 0x29f0#64) (h10 : s.getReg .x10 = word i)
    (h11 : s.getReg .x11 = word (Kind.out .merkle i))
    (h12 : s.getReg .x12 = word (Kind.out .merkle i + 8))
    (h13 : s.getReg .x13 = 36#64) (h14 : s.getReg .x14 = 0x2cd8#64) :
    let t := merkleNext.res.toState s
    Steps signImage s 4 4 t ∧ (if i + 1 = 36 then t.pc = 0x2a00#64 else Cursor t .merkle (i + 1)) ∧
      t.mem = s.mem ∧ RegsPreserved [.x10, .x11, .x12] s t := by
  let t := merkleNext.res.toState s
  have ht := symRun_sound merkleNext codeAt_sign_block_29f0 s hp trivial
  have hinc : t.getReg .x10 = word (i + 1) := by
    change s.getReg .x10 + 1#64 = _
    rw [h10]
    exact bv_ofNat_add _ _
  have htPc : t.pc = (if i + 1 = 36 then 0x2a00#64 else 0x29a0#64) := by
    change (if t.getReg .x10 != s.getReg .x13 then 0x29a0#64 else 0x2a00#64) = _
    rw [hinc, h13]
    have hh : word (i + 1) = 36#64 ↔ i + 1 = 36 := by
      constructor
      · intro he
        have hn := congrArg BitVec.toNat he
        rw [bv_ofNat_toNat_of_lt (by omega)] at hn
        exact hn
      · intro he
        rw [he]
    simp [hh]
  refine ⟨ht, ?_, rfl, Base.SymState.regsPreserved rfl s _⟩
  split
  · rename_i h
    simpa only [h, if_true] using htPc
  · rename_i h
    refine ⟨by simpa only [h, if_false, Kind.headPC] using htPc, hinc, ?_, ?_, h13, h14⟩
    · change s.getReg .x11 + 15#64 = _
      rw [h11, bv_ofNat_add]
      congr 1
    · change s.getReg .x12 + 15#64 = _
      rw [h12, bv_ofNat_add]
      congr 1

end ShrincsGolfCandidate.F139_2846.Machine.SignPackRunFlags
