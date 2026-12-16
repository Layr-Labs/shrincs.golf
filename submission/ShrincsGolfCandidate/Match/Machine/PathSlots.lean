import ShrincsGolfCandidate.Match.Machine.Slot
import ShrincsGolfCandidate.Match.Machine.Unpack
-- Modified 2026-12-16 (Yukon, route loop): one table-driven loop (39 instructions, 576-byte table that boot moves below the fold tables) replaces the verifier's four path routes; the code behind it moved down by 13,292 bytes.
set_option debug.skipKernelTC true

/-! # Stream offsets and execution of the table-driven path routine (one loop for the four routes) -/

namespace ShrincsGolfCandidate.S2769.Machine.PathP

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

/-- 64 bits of `N` from bit `P`. -/
abbrev wd (N P : Nat) : Word := BitVec.ofNat 64 (N / 2 ^ P)

theorem wd_bit (N P i : Nat) : (wd N P).getLsbD i = (decide (i < 64) && N.testBit (P + i)) := by
  rw [BitVec.getLsbD_ofNat, Nat.testBit_div_two_pow, Nat.add_comm]

theorem funnel (N P : Nat) : wd N (64 * (P / 64)) >>> (P % 64) ||| (wd N (64 * (P / 64) + 64) <<< 1) <<< (63 - P % 64) = wd N P := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, wd_bit, hi, decide_true, Bool.true_and]
  by_cases h : P % 64 + i < 64
  · have h2 : i < 63 - P % 64 ∨ i - (63 - P % 64) < 1 := by omega
    rw [show 64 * (P / 64) + (P % 64 + i) = P + i by omega]
    rcases h2 with h2 | h2 <;> simp [h, h2]
  · have h1 : ¬ i < 63 - P % 64 := by omega
    have h2 : ¬ i - (63 - P % 64) < 1 := by omega
    have h3 : i - (63 - P % 64) < 64 := by omega
    have h4 : i - (63 - P % 64) - 1 < 64 := by omega
    rw [show 64 * (P / 64) + 64 + (i - (63 - P % 64) - 1) = P + i by omega]
    simp [h, h1, h2, h3, h4]

/-! ### Rows -/

/-- `slotBits` of a route. -/
def row (a b : Nat) : List Nat := (List.range (4 + (a + b))).map (ftsBits (4 + (a + b))) ++ (List.range 4).flatMap fun l =>
  (List.range (htHeight l - (if l = 1 then a else if l = 3 then b else 0) - 1 - if l = 3 then 1 else 0)).map fun j =>
    mBit l (if j + 1 = 1 then htHeight l - 1 else htHeight l - (if l = 1 then a else if l = 3 then b else 0) - (j + 1))

theorem sh_lt (l lf : Nat) : shallow l lf < 2 := by unfold shallow; split_ifs <;> decide

theorem slotBits_eq (p : HTPos) : slotBits p = row (shallow 1 p.lf1.val) (shallow 3 p.lf3.val) := by
  have h0 : shallow 0 p.lf0.val = 0 := if_neg (Nat.not_le.mpr p.lf0.isLt)
  have h2 : shallow 2 p.lf2.val = 0 := if_neg (Nat.not_le.mpr p.lf2.isLt)
  have e : ∀ l < 4, shallow l (p.leafAt l) = if l = 1 then shallow 1 p.lf1.val else if l = 3 then shallow 3 p.lf3.val else 0 := by
    intro l hl
    interval_cases l
    exacts [h0, rfl, h2, rfl]
  unfold slotBits row
  refine congrArg₂ _ rfl ?_
  refine List.flatMap_congr fun l hl => ?_
  have hl4 := List.mem_range.mp hl
  simp only [layLen, layBits, pathLen, e l hl4, Nat.succ_ne_zero, if_false]

/-- Start offsets in the stream, shared with the signer. -/
def offs (a b j : Nat) : Nat := (((row a b).take j).map fun x => 120 - x).sum
theorem slotOff_eq (p : HTPos) (j : Nat) : slotOff p j = offs (shallow 1 p.lf1.val) (shallow 3 p.lf3.val) j := by rw [slotOff, slotBits_eq]; rfl

end ShrincsGolfCandidate.S2769.Machine.PathP

namespace ShrincsGolfCandidate.S2769.Machine.Survive
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8192

/-! ### The route loop

One 39-instruction body stores all 36 slots. `a0` holds the bit address of the field in memory
(640 plus its offset in the signature), `a1` the row of the route's table biased by 128, `a5` the
slot base and `a6` the end of the route's rows. A row is four bytes, so the rows of odd slots are
not aligned to eight bytes: the body is run symbolically once from each alignment of `a1`. -/

private abbrev bodyPC : Word := VF_PC_path_slots + BitVec.ofNat 64 (4 * 16)
private abbrev retPC : Word := VF_PC_path_slots + BitVec.ofNat 64 (4 * 55)

/-- A counted loop whose body takes `c` steps and `d` cycles, with an invariant indexed by the round. -/
theorem steps_iterate2 {image : Image} (Inv : Nat → MachineState → Prop) (c d n : Nat)
    (step : ∀ i < n, ∀ s, Inv i s → ∃ t, Steps image s c d t ∧ Inv (i+1) t)
    (s : MachineState) (h0 : Inv 0 s) :
    ∃ t, Steps image s (c*n) (d*n) t ∧ Inv n t := by
  have key : ∀ i ≤ n, ∃ t, Steps image s (c*i) (d*i) t ∧ Inv i t := by
    intro i
    induction i with
    | zero =>
      intro _
      exact ⟨s, (Steps.refl s).of_eq (Nat.mul_zero c).symm (Nat.mul_zero d).symm, h0⟩
    | succ i ih =>
      intro hi
      obtain ⟨t, st, ht⟩ := ih (by omega)
      obtain ⟨u, su, hu⟩ := step i (by omega) t ht
      exact ⟨u, (st.trans su).of_eq (Nat.mul_succ c i).symm (Nat.mul_succ d i).symm, hu⟩
  exact key n le_rfl

/-- The body is entered with `a1` equal to an aligned address plus `4 * b`. -/
private def rtInit (b : Nat) : SymState :=
  ⟨RegFile.init.set .x11 (.bin .add (.reg .x11) (.c (BitVec.ofNat 64 (4*b)))), [], []⟩

private theorem rtInit_toState (s : MachineState) (b : Nat) :
    (rtInit b).toState (s.setReg .x11 (s.getReg .x11 - BitVec.ofNat 64 (4*b))) s.pc = s := by
  apply MachineState.ext' <;> try rfl
  funext r
  cases r with
  | x11 =>
    show (s.getReg .x11 - BitVec.ofNat 64 (4*b)) + BitVec.ofNat 64 (4*b) = s.getReg .x11
    exact BitVec.sub_add_cancel _ _
  | _ => rfl

private def rtPtr : E := .bin .sll (.bin .srl (.reg .x10) (.c 6#64)) (.c 3#64)
private def rtFunnel (lo hi : E) : E :=
  .bin .or (.bin .srl lo (.reg .x10))
    (.bin .sll (.bin .sll hi (.c 1#64)) (.bin .xor (.reg .x10) (.c 63#64)))
private def rtW0 : E := .ld rtPtr
private def rtW1 : E := .ld (.bin .add rtPtr (.c 8#64))
private def rtW2 : E := .ld (.bin .add rtPtr (.c 16#64))
/-- The table word with the row; in the aligned register it is 128 bytes back. -/
private def rtRow : E := .ld (.bin .add (.reg .x11) (.c (BitVec.ofNat 64 (2^64 - 128))))
private def rtAd (b : Nat) : E := .un (.ld .hu (4*b)) rtRow
private def rtMW (b : Nat) : E := .un (.ld .hu (4*b+2)) rtRow
private def rtFac (b : Nat) : E := .bin .and (rtMW b) (.c 1023#64)
private def rtWid (b : Nat) : E := .bin .srl (rtMW b) (.c 10#64)
private def rtNeg (b : Nat) : E := .bin .sub (.c 0#64) (rtWid b)
private def rtDig (b : Nat) : E := .ld (rtAd b)
private def rtLo : E := rtFunnel rtW0 rtW1
private def rtHi (b : Nat) : E :=
  .bin .or (.bin .srl (.bin .sll (rtFunnel rtW1 rtW2) (rtNeg b)) (rtNeg b))
    (.bin .sll (rtDig b) (rtWid b))
private def rtA (b : Nat) : E := .bin .mul rtLo (rtFac b)
private def rtB (b : Nat) : E := .bin .add (.bin .mul (rtHi b) (rtFac b)) (.bin .mulhu rtLo (rtFac b))
private def rtRes (b : Nat) : E := .bin .remu (.bin .sub (.c 0#64) (rtFac b)) (rtFac b)
private def rtDst (j : Nat) : Addr := ⟨some (.reg .x15), BitVec.ofNat 64 (160 + 8*j)⟩
private def rtNext (b : Nat) : E := .bin .add (.reg .x11) (.c (BitVec.ofNat 64 (4*b+4)))

/-- The state after one round, for either alignment. -/
private def rtResult (b : Nat) : Result :=
  let regs := ((((((((RegFile.init.set .x5 (.bin .sll (rtDig b) (rtWid b))).set .x6 (rtA b)).set .x7 (rtB b)).set .x10
    (.bin .add (.bin .add (.reg .x10) (rtWid b)) (.c 64#64))).set .x11 (rtNext b)).set .x15
    (.bin .add (.reg .x15) (.c 32#64))).set .x28 (rtFac b)).set .x29 (rtRes b)).set .x30 (rtWid b)
  let mem := [(rtDst 3, rtRes b), (rtDst 2, rtFac b), (rtDst 1, rtB b), (rtDst 0, rtA b)]
  let obl := [Oblig.valid (rtDst 3) 8, .valid (rtDst 2) 8, .valid (rtDst 1) 8, .valid (rtDst 0) 8,
    .valid ⟨some (rtAd b), 0#64⟩ 8,
    .valid ⟨some (.reg .x11), BitVec.ofNat 64 (2^64 - 128 + 4*b)⟩ 2,
    .align8 (.reg .x11),
    .valid ⟨some (.reg .x11), BitVec.ofNat 64 (2^64 - 126 + 4*b)⟩ 2,
    .valid ⟨some rtPtr, 16#64⟩ 8, .valid ⟨some rtPtr, 8#64⟩ 8, .valid ⟨some rtPtr, 0#64⟩ 8]
  ⟨⟨regs, mem, obl⟩, .ite .ne (rtNext b) (.reg .x16) (.c bodyPC) (.c retPC), .branch, 39, 51⟩

/-- Both symbolic runs of the body, checked by reduction. -/
private theorem rt_checked (b : Nat) (hb : b < 2) :
    symRunAux {} routeBody bodyPC 39 (rtInit b) = some (rtResult b) := by
  interval_cases b <;> rfl

private def routeClob : List Reg := [.x5,.x6,.x7,.x10,.x11,.x15,.x28,.x29,.x30]

private theorem rtResult_kept (b : Nat) : regFilePreserved routeClob (rtResult b).st.regs = true := rfl

private theorem path_store {s t : MachineState} {i v m : Nat} (hi : i < 36)
    (hm : ∀ a, t.getMem a =
        if a = BitVec.ofNat 64 (mnodeA i+24) then BitVec.ofNat 64 (2^64 % m)
        else if a = BitVec.ofNat 64 (mnodeA i+16) then BitVec.ofNat 64 m
        else if a = BitVec.ofNat 64 (mnodeA i+8) then BitVec.ofNat 64 (v / 2^64)
        else if a = BitVec.ofNat 64 (mnodeA i) then BitVec.ofNat 64 v else s.getMem a) :
    SlotAt t (mnodeA i) v m ∧
      ∀ a : Word, a.toNat < mnodeA i ∨ mnodeA (i+1) ≤ a.toNat → t.getMem a = s.getMem a := by
  have ha : mnodeA i < 0x3520 := by unfold mnodeA; omega
  have ne {j k : Nat} (hj : j ≤ 24) (hk : k ≤ 24) (hn : j ≠ k) :
      BitVec.ofNat 64 (mnodeA i+j) ≠ BitVec.ofNat 64 (mnodeA i+k) := by
    intro he
    have := congrArg BitVec.toNat he
    rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this
    omega
  constructor
  · have z (k : Nat) (hk : k ≤ 24) (hp : 0 < k) :
        BitVec.ofNat 64 (mnodeA i) ≠ BitVec.ofNat 64 (mnodeA i+k) :=
      ne (j := 0) (by decide) hk (by omega)
    constructor <;> simp only [hm, if_true, z 24 (by decide) (by decide), z 16 (by decide) (by decide),
      z 8 (by decide) (by decide), ne (j := 8) (k := 24) (by decide) (by decide) (by decide),
      ne (j := 8) (k := 16) (by decide) (by decide) (by decide),
      ne (j := 16) (k := 24) (by decide) (by decide) (by decide), if_false]
  · intro a hout
    have : mnodeA (i+1) = mnodeA i + 32 := by unfold mnodeA; omega
    rw [hm, if_neg, if_neg, if_neg, if_neg] <;> rintro rfl <;>
      rw [bv_ofNat_toNat_of_lt (by omega)] at hout <;> omega

private def route (p : HTPos) : Fin 4 := ⟨p.flags, (slot_mod_spec p).1⟩

private def PathDigits (s : MachineState) (p : ParsedSig) :=
  ∀ i : Fin N_MERKLE, s.getMem (BitVec.ofNat 64 (0x4000 + 8 * (143 + i.val))) = BitVec.ofNat 64 (p.hi i)

private theorem slotOff_succ (p : HTPos) {i : Nat} (hi : i < 36) :
    slotOff p (i+1) = slotOff p i + slotWidth p i := by
  have h : i < (slotBits p).length := by rw [(stream_route p).1]; exact hi
  simp only [slotOff, slotWidth, List.take_succ_eq_append_getElem h, List.map_append,
    List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

/-- The shift that cuts the upper word to `w - 64` bits is the negated width, taken modulo 64. -/
private theorem neg_shift {n : Nat} (h0 : 0 < n) (hn : n < 64) :
    (0#64 - BitVec.ofNat 64 n).toNat % 64 = 64 - n := by
  rw [BitVec.toNat_sub, bv_ofNat_toNat_of_lt (by omega), show (0#64 : Word).toNat = 0 from rfl]
  omega

/-- The radix residue `2^64 mod m` is the remainder of `-m`. -/
private theorem remu_radix {m : Nat} (h0 : 0 < m) (hm : m < 2 ^ 64) :
    rv64_remu (0#64 - BitVec.ofNat 64 m) (BitVec.ofNat 64 m) = BitVec.ofNat 64 (2 ^ 64 % m) := by
  have hne : (BitVec.ofNat 64 m == 0#64) = false := by
    rw [beq_eq_false_iff_ne]
    intro h
    have := congrArg BitVec.toNat h
    rw [bv_ofNat_toNat_of_lt hm] at this
    change m = 0 at this
    omega
  unfold rv64_remu
  rw [hne, if_neg (by decide)]
  apply BitVec.eq_of_toNat_eq
  have hlt : 2 ^ 64 % m < m := Nat.mod_lt _ h0
  have e1 : (0#64 - BitVec.ofNat 64 m).toNat = 2 ^ 64 - m := by
    rw [BitVec.toNat_sub, bv_ofNat_toNat_of_lt hm, show (0#64 : Word).toNat = 0 from rfl, Nat.add_zero]
    exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_umod, e1, bv_ofNat_toNat_of_lt hm, bv_ofNat_toNat_of_lt (lt_trans hlt hm)]
  exact (Nat.mod_eq_sub_mod (by omega)).symm

private theorem bv_wrap {x y : Nat} (h : x = y + 2 ^ 64) : BitVec.ofNat 64 x = BitVec.ofNat 64 y := by
  subst h
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.add_mod_right]

private theorem bne_pc (a b yes no : Word) :
    (if (a != b) = true then no else yes) = (if a = b then yes else no) := by
  by_cases h : a = b <;> simp [h]

/-- One round of the loop at slot `i`. The parity of `i` says which half of the table word holds
the row; the run starts from the register state with `a1` moved back to the word. -/
private theorem route_iter {s : MachineState} {raw : Sig} {sg : ParsedSig} (p : HTPos)
    {i : Nat} (hi : i < 36) (hp : s.pc = bodyPC)
    (hs : readBuffer s 80 2754 = raw) (hd : decodeSig raw = some sg)
    (htab : RouteTabAt s) (hg : PathDigits s sg)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 (17324 + slotOff p i))
    (h11 : s.getReg .x11 = BitVec.ofNat 64 (0xfcd000 + 144 * p.flags + 4 * i))
    (h15 : s.getReg .x15 = BitVec.ofNat 64 (0x3000 + 32 * i))
    (h16 : s.getReg .x16 = BitVec.ofNat 64 (0xfcd000 + 144 * p.flags + 144)) :
    ∃ t, Steps verifyImage s 39 51 t ∧
      t.pc = (if i + 1 = 36 then retPC else bodyPC) ∧
      RegsPreserved routeClob s t ∧
      t.getReg .x10 = BitVec.ofNat 64 (17324 + slotOff p (i+1)) ∧
      t.getReg .x11 = BitVec.ofNat 64 (0xfcd000 + 144 * p.flags + 4 * (i+1)) ∧
      t.getReg .x15 = BitVec.ofNat 64 (0x3000 + 32 * (i+1)) ∧
      SlotAt t (mnodeA i) (slotBase p sg i) (slotMod p i) ∧
      ∀ a : Word, a.toNat < mnodeA i ∨ mnodeA (i+1) ≤ a.toNat → t.getMem a = s.getMem a := by
  obtain ⟨b, hbd⟩ : ∃ b, i % 2 = b := ⟨_, rfl⟩
  obtain ⟨k, hkd⟩ : ∃ k, i / 2 = k := ⟨_, rfl⟩
  have hb : b < 2 := by omega
  have hOS : OFF_STREAM = 16684 := rfl
  have hfl : p.flags < 4 := (slot_mod_spec p).1
  have hk : slotIndex p i < N_MERKLE := ((slot_order_spec _ hfl).1 _ hi).1
  have hk36 : slotIndex p i < 36 := hk
  have hw : 64 < slotWidth p i ∧ slotWidth p i ≤ 120 := by
    have := slotBits_le p i
    unfold slotWidth
    omega
  have hend : slotOff p i + slotWidth p i ≤ 4145 := slot_end p hi
  have hm0 : 0 < slotMod p i := ((slot_mod_spec p).2.2 i hi).1
  have hmle : slotMod p i ≤ 540 := slotMod_le p hi
  -- the row of the table, in terms of the route of `p`
  have row := routeTable_row (route p) i hi
  rw [hbd, hkd] at row
  obtain ⟨rowA, rowM, rowW⟩ := row
  have eM : (routeMods (route p)).getD i 1 = slotMod p i :=
    congrArg (fun l => l.getD i 1) (route_layout p).1.symm
  have eWd : pathWidth (route p) i = slotWidth p i :=
    congrArg (fun l => 120 - l.getD i 0) (route_layout p).2.symm
  rw [eM] at rowM
  rw [eWd] at rowW
  -- the state the symbolic run starts from: `a1` at the table word
  let s' := s.setReg .x11 (s.getReg .x11 - BitVec.ofNat 64 (4*b))
  have hinit : (rtInit b).toState s' bodyPC = s := by rw [← hp]; exact rtInit_toState s b
  have g (r : Reg) (hr : Reg.x11 ≠ r) : s'.getReg r = s.getReg r :=
    MachineState.getReg_setReg_ne s .x11 r _ hr
  have e10 : s'.getReg .x10 = BitVec.ofNat 64 (17324 + slotOff p i) := (g _ (by decide)).trans h10
  have e15 : s'.getReg .x15 = BitVec.ofNat 64 (0x3000 + 32 * i) := (g _ (by decide)).trans h15
  have e16 : s'.getReg .x16 = BitVec.ofNat 64 (0xfcd000 + 144 * p.flags + 144) :=
    (g _ (by decide)).trans h16
  have e11 : s'.getReg .x11 = BitVec.ofNat 64 (0xfcd000 + 144 * p.flags + 8 * k) := by
    show (s.setReg .x11 (s.getReg .x11 - BitVec.ofNat 64 (4*b))).getReg .x11 = _
    rw [MachineState.getReg_setReg_eq (by decide), h11, bv_ofNat_sub (by omega) (by omega)]
    exact congrArg (BitVec.ofNat 64) (by omega)
  have hs' : readBuffer s' 80 2754 = raw :=
    (keep_sig (ranges := []) (fun a _ => rfl) (by simp) (by simp)).trans hs
  -- the table word and its two halfwords
  have eRow : rtRow.eval s' = routeRowWord (route p) k := by
    show s'.getMem (s'.getReg .x11 + BitVec.ofNat 64 (2^64 - 128)) = _
    rw [e11, bv_add_neg_imm (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
      bv_ofNat_toNat_of_lt (by omega)]
    have := htab (18 * p.flags + k) (by rw [routeTableBytes_length]; omega)
    rw [show 0xfcd000 + 144 * p.flags + 8 * k - 128 = ROUTE_TAB + 8 * (18 * p.flags + k) by
      show _ = 0xfccf80 + 8 * (18 * p.flags + k); omega]
    exact this
  have eAd : (rtAd b).eval s' = BitVec.ofNat 64 (0x4000 + 8 * (143 + slotIndex p i)) := by
    show (extractHalfword (rtRow.eval s') (4 * b / 2)).zeroExtend 64 = _
    rw [eRow, show 4 * b / 2 = 2 * b by omega]
    exact rowA
  have eMW : (rtMW b).eval s' =
      (extractHalfword (routeRowWord (route p) k) (2 * b + 1)).zeroExtend 64 := by
    show (extractHalfword (rtRow.eval s') ((4 * b + 2) / 2)).zeroExtend 64 = _
    rw [eRow, show (4 * b + 2) / 2 = 2 * b + 1 by omega]
  have eFac : (rtFac b).eval s' = BitVec.ofNat 64 (slotMod p i) := by
    show (rtMW b).eval s' &&& 1023#64 = _
    rw [eMW]; exact rowM
  have eWid : (rtWid b).eval s' = BitVec.ofNat 64 (slotWidth p i - 64) := by
    show (rtMW b).eval s' >>> 10 = _
    rw [eMW]; exact rowW
  have sW : ((rtWid b).eval s').toNat % 64 = slotWidth p i - 64 := by
    rw [eWid]; exact shift_val (by omega)
  have sN : ((rtNeg b).eval s').toNat % 64 = 128 - slotWidth p i := by
    show (0#64 - (rtWid b).eval s').toNat % 64 = _
    rw [eWid, neg_shift (by omega) (by omega)]
    omega
  have eDig : (rtDig b).eval s' = BitVec.ofNat 64 (sg.hi ⟨slotIndex p i, hk⟩) := by
    show s'.getMem ((rtAd b).eval s') = _
    rw [eAd]; exact hg ⟨slotIndex p i, hk⟩
  -- the word pointer and the two shift amounts
  have hn : 17324 + slotOff p i < 2 ^ 64 := by omega
  have hP : rtPtr.eval s' = BitVec.ofNat 64 (80 + 8 * ((OFF_STREAM + slotOff p i) / 64)) := by
    show (s'.getReg .x10 >>> 6) <<< 3 = _
    rw [e10, wirePtr_eq hn]
    exact congrArg (BitVec.ofNat 64) (by omega)
  have hk10 : (s'.getReg .x10).toNat % 64 = (OFF_STREAM + slotOff p i) % 64 := by
    rw [e10, bv_ofNat_toNat_of_lt hn]; omega
  have hk10' : (s'.getReg .x10 ^^^ 63#64).toNat % 64 = 63 - (OFF_STREAM + slotOff p i) % 64 := by
    rw [e10, xor63_mod hn]; omega
  have hWd (j : Nat) : BitVec.ofNat 64 (80 + 8 * ((OFF_STREAM + slotOff p i) / 64)) + BitVec.ofNat 64 (8 * j) =
      BitVec.ofNat 64 (80 + 8 * ((OFF_STREAM + slotOff p i) / 64 + j)) := by
    rw [bv_ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by omega)
  have w0 : rtW0.eval s' = s'.getMem (BitVec.ofNat 64 (80 + 8 * ((OFF_STREAM + slotOff p i) / 64 + 0))) := by
    show s'.getMem (rtPtr.eval s') = _
    rw [hP]; rfl
  have w1 : rtW1.eval s' = s'.getMem (BitVec.ofNat 64 (80 + 8 * ((OFF_STREAM + slotOff p i) / 64 + 1))) := by
    show s'.getMem (rtPtr.eval s' + 8#64) = _
    rw [hP, ← hWd 1]
  have w2 : rtW2.eval s' = s'.getMem (BitVec.ofNat 64 (80 + 8 * ((OFF_STREAM + slotOff p i) / 64 + 2))) := by
    show s'.getMem (rtPtr.eval s' + 16#64) = _
    rw [hP, ← hWd 2]
  have hF (lo hi : E) : (rtFunnel lo hi).eval s' =
      wireFunnel (lo.eval s') (hi.eval s') ((OFF_STREAM + slotOff p i) % 64) := by
    show (lo.eval s' >>> ((s'.getReg .x10).toNat % 64)) |||
      ((hi.eval s' <<< 1) <<< ((s'.getReg .x10 ^^^ 63#64).toNat % 64)) = _
    rw [hk10, hk10']; rfl
  -- the bit-level identity against the signature window
  let word := fun j => s'.getMem (BitVec.ofNat 64 (80 + 8 * ((OFF_STREAM + slotOff p i) / 64 + j)))
  have math := wireFunnel_field (word 0) (word 1) (word 2) (k := (OFF_STREAM + slotOff p i) % 64)
    (w := slotWidth p i) (by omega) hw.1 (by omega)
  dsimp only [word] at math
  rw [sig_window hs' (OFF_STREAM + slotOff p i) (slotWidth p i) (by omega) (by omega)] at math
  have eLo : rtLo.eval s' =
      BitVec.ofNat 64 (raw.extractLsb' (OFF_STREAM + slotOff p i) (slotWidth p i)).toNat := by
    show (rtFunnel rtW0 rtW1).eval s' = _
    rw [hF, w0, w1]; exact math.1
  have eHi : (rtHi b).eval s' =
      BitVec.ofNat 64 ((raw.extractLsb' (OFF_STREAM + slotOff p i) (slotWidth p i)).toNat / 2^64) |||
        BitVec.ofNat 64 (sg.hi ⟨slotIndex p i, hk⟩) <<< (slotWidth p i - 64) := by
    show (((rtFunnel rtW1 rtW2).eval s' <<< (((rtNeg b).eval s').toNat % 64)) >>>
        (((rtNeg b).eval s').toNat % 64)) |||
      ((rtDig b).eval s' <<< (((rtWid b).eval s').toNat % 64)) = _
    rw [hF, w1, w2, sN, sW, eDig, math.2]
  -- the stored words
  obtain ⟨pLo, pHi⟩ := slot_product hd p hi hk
  have eA : (rtA b).eval s' = BitVec.ofNat 64 (slotBase p sg i) := by
    show rtLo.eval s' * (rtFac b).eval s' = _
    rw [eLo, eFac]; exact pLo
  have eB : (rtB b).eval s' = BitVec.ofNat 64 (slotBase p sg i / 2^64) := by
    show (rtHi b).eval s' * (rtFac b).eval s' + rv64_mulhu (rtLo.eval s') ((rtFac b).eval s') = _
    rw [eHi, eLo, eFac]; exact pHi
  have eRes : (rtRes b).eval s' = BitVec.ofNat 64 (2^64 % slotMod p i) := by
    show rv64_remu (0#64 - (rtFac b).eval s') ((rtFac b).eval s') = _
    rw [eFac]; exact remu_radix hm0 (by omega)
  have eDst (j : Nat) : (rtDst j).eval s' = BitVec.ofNat 64 (mnodeA i + 8*j) := by
    show s'.getReg .x15 + BitVec.ofNat 64 (160 + 8*j) = _
    rw [e15, bv_ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by unfold mnodeA; omega)
  have d3 : (rtDst 3).eval s' = BitVec.ofNat 64 (mnodeA i + 24) := eDst 3
  have d2 : (rtDst 2).eval s' = BitVec.ofNat 64 (mnodeA i + 16) := eDst 2
  have d1 : (rtDst 1).eval s' = BitVec.ofNat 64 (mnodeA i + 8) := eDst 1
  have d0 : (rtDst 0).eval s' = BitVec.ofNat 64 (mnodeA i) := eDst 0
  -- obligations of the run
  have vDst (j : Nat) (hj : j ≤ 3) : accessValid ((rtDst j).eval s') 8 = true := by
    rw [eDst]; unfold mnodeA
    exact accessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega)
  have va (j : Nat) (hj : j ≤ 2) :
      accessValid (BitVec.ofNat 64 (80 + 8 * ((OFF_STREAM + slotOff p i) / 64 + j))) 8 = true :=
    accessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega)
  have vTab (c : Nat) (hc : c ≤ 2) (hc2 : c % 2 = 0) :
      accessValid (s'.getReg .x11 + BitVec.ofNat 64 (2^64 - 128 + c + 4*b)) 2 = true := by
    rw [e11, bv_ofNat_add, bv_wrap (y := 0xfccf80 + 144 * p.flags + 8 * k + c + 4 * b) (by omega)]
    exact accessValid_of_nat _ 2
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  have ho : (rtResult b).obligs s' := by
    refine ⟨vDst 3 (by decide), vDst 2 (by decide), vDst 1 (by decide), vDst 0 (by decide),
      ?_, vTab 0 (by decide) rfl, ?_, vTab 2 (by decide) rfl, ?_, ?_, ?_⟩
    · show accessValid ((rtAd b).eval s' + 0#64) 8 = true
      rw [eAd, BitVec.add_zero]
      exact accessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega)
    · show (s'.getReg .x11).toNat % 8 = 0
      rw [e11, bv_ofNat_toNat_of_lt (by omega)]; omega
    · show accessValid (rtPtr.eval s' + 16#64) 8 = true
      rw [hP, show (16#64 : Word) = BitVec.ofNat 64 (8*2) from rfl, hWd 2]; exact va 2 (by decide)
    · show accessValid (rtPtr.eval s' + 8#64) 8 = true
      rw [hP, show (8#64 : Word) = BitVec.ofNat 64 (8*1) from rfl, hWd 1]; exact va 1 (by decide)
    · show accessValid (rtPtr.eval s' + 0#64) 8 = true
      rw [hP, show (0#64 : Word) = BitVec.ofNat 64 (8*0) from rfl, hWd 0]; exact va 0 (by decide)
  have st := (symRunAux_sound {} verifyImage s' routeBody bodyPC 39 (rtInit b) (rtResult b)
    (rt_checked b hb) codeAt_routeBody ((Oblig.all_iff s' _).mp ho)).1
  rw [hinit] at st
  -- the state after the round
  have hpc : ((rtResult b).toState s').pc =
      if (s'.getReg .x11 + BitVec.ofNat 64 (4*b+4) != s'.getReg .x16) = true then bodyPC else retPC := rfl
  have hmem : ∀ a, ((rtResult b).toState s').getMem a =
      if a = (rtDst 3).eval s' then (rtRes b).eval s'
      else if a = (rtDst 2).eval s' then (rtFac b).eval s'
      else if a = (rtDst 1).eval s' then (rtB b).eval s'
      else if a = (rtDst 0).eval s' then (rtA b).eval s' else s'.getMem a := fun _ => rfl
  have r10 : ((rtResult b).toState s').getReg .x10 =
      (s'.getReg .x10 + (rtWid b).eval s') + 64#64 := rfl
  have r11 : ((rtResult b).toState s').getReg .x11 = s'.getReg .x11 + BitVec.ofNat 64 (4*b+4) := rfl
  have r15 : ((rtResult b).toState s').getReg .x15 = s'.getReg .x15 + 32#64 := rfl
  have next11 : s'.getReg .x11 + BitVec.ofNat 64 (4*b+4) =
      BitVec.ofNat 64 (0xfcd000 + 144 * p.flags + 4 * (i+1)) := by
    rw [e11, bv_ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by omega)
  have hmem' : ∀ a, ((rtResult b).toState s').getMem a =
      if a = BitVec.ofNat 64 (mnodeA i+24) then BitVec.ofNat 64 (2^64 % slotMod p i)
      else if a = BitVec.ofNat 64 (mnodeA i+16) then BitVec.ofNat 64 (slotMod p i)
      else if a = BitVec.ofNat 64 (mnodeA i+8) then BitVec.ofNat 64 (slotBase p sg i / 2^64)
      else if a = BitVec.ofNat 64 (mnodeA i) then BitVec.ofNat 64 (slotBase p sg i)
      else s'.getMem a := by
    intro a
    rw [hmem a, d3, d2, d1, d0, eRes, eFac, eB, eA]
  obtain ⟨slot, keep⟩ := path_store (s := s') hi hmem'
  refine ⟨_, st, ?_, (setReg_regsPreserved (clob := routeClob) (by decide) s _).trans
      (SymState.regsPreserved (rtResult_kept b) s' _) (fun _ h => h) (fun _ h => h),
    ?_, ?_, ?_, slot, keep⟩
  · rw [hpc, bne_pc, next11, e16]
    by_cases hl : i + 1 = 36
    · rw [if_pos hl, if_pos (congrArg (BitVec.ofNat 64) (by omega))]
    · have ne : BitVec.ofNat 64 (0xfcd000 + 144 * p.flags + 4 * (i+1)) ≠
          BitVec.ofNat 64 (0xfcd000 + 144 * p.flags + 144) := by
        intro he
        have := congrArg BitVec.toNat he
        rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this
        omega
      rw [if_neg hl, if_neg ne]
  · rw [r10, e10, eWid, bv_ofNat_add, show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add,
      slotOff_succ p hi]
    exact congrArg (BitVec.ofNat 64) (by omega)
  · rw [r11, next11]
  · rw [r15, e15, show (32#64 : Word) = BitVec.ofNat 64 32 from rfl, bv_ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by omega)

shrincs_block routeSetupBlock := symRun {} routeSetup VF_PC_path_slots 16

private def setupClob : List Reg := [.x5,.x6,.x7,.x10,.x11,.x15,.x16]

private theorem flags_eq (p : HTPos) :
    p.flags = (if p.lf1.val < 960 then 0 else 1) + 2 * (if p.lf3.val < 312 then 0 else 1) := by
  by_cases a : p.lf1.val < 960 <;> by_cases b : p.lf3.val < 312 <;>
    simp [HTPos.flags, shallow, htDeep, a, b, Nat.not_le_of_lt, Nat.le_of_not_gt]

/-- The entry code selects the route's rows from the two shallow flags. -/
private theorem route_setup (s : MachineState) (p : HTPos) (hp : s.pc = VF_PC_path_slots)
    (h1 : s.getMem 0x10f0#64 = BitVec.ofNat 64 p.lf1.val)
    (h3 : s.getMem 0x1100#64 = BitVec.ofNat 64 p.lf3.val) :
    ∃ t, Steps verifyImage s 16 16 t ∧ t.pc = bodyPC ∧ RegsPreserved setupClob s t ∧
      t.getReg .x10 = BitVec.ofNat 64 17324 ∧
      t.getReg .x11 = BitVec.ofNat 64 (0xfcd000 + 144 * p.flags) ∧
      t.getReg .x15 = BitVec.ofNat 64 0x3000 ∧
      t.getReg .x16 = BitVec.ofNat 64 (0xfcd000 + 144 * p.flags + 144) ∧
      ∀ a, t.getMem a = s.getMem a := by
  have st := symRun_sound routeSetupBlock codeAt_routeSetup s hp
    (by simp [Result.obligs, routeSetupBlock.res, Oblig.all])
  have hf1 : p.lf1.val < 2 ^ 64 := p.lf1.isLt.trans (by decide)
  have hf3 : p.lf3.val < 2 ^ 64 := p.lf3.isLt.trans (by decide)
  have key : (((if (s.getMem 0x10f0#64).ult 960#64 then 1#64 else 0#64) + 18446744073709551615#64) &&& 144#64) +
      (((if (s.getMem 0x1100#64).ult 312#64 then 1#64 else 0#64) + 18446744073709551615#64) &&& 288#64) =
      BitVec.ofNat 64 (144 * p.flags) := by
    rw [h1, h3, BitVec.ult_eq_decide, BitVec.ult_eq_decide, bv_ofNat_toNat_of_lt hf1,
      bv_ofNat_toNat_of_lt hf3, flags_eq p]
    by_cases a : p.lf1.val < 960 <;> by_cases c : p.lf3.val < 312 <;> simp [a, c]
  have e11 : (routeSetupBlock.res.toState s).getReg .x11 =
      ((((if (s.getMem 0x10f0#64).ult 960#64 then 1#64 else 0#64) + 18446744073709551615#64) &&& 144#64) +
      (((if (s.getMem 0x1100#64).ult 312#64 then 1#64 else 0#64) + 18446744073709551615#64) &&& 288#64)) +
        BitVec.ofNat 64 0xfcd000 := rfl
  have e16 : (routeSetupBlock.res.toState s).getReg .x16 =
      ((((if (s.getMem 0x10f0#64).ult 960#64 then 1#64 else 0#64) + 18446744073709551615#64) &&& 144#64) +
      (((if (s.getMem 0x1100#64).ult 312#64 then 1#64 else 0#64) + 18446744073709551615#64) &&& 288#64)) +
        BitVec.ofNat 64 (0xfcd000 + 144) := rfl
  refine ⟨_, st, rfl, SymState.regsPreserved rfl s _, rfl, ?_, rfl, ?_, fun _ => rfl⟩
  · rw [e11, key, bv_ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by omega)
  · rw [e16, key, bv_ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by omega)

private theorem keep_slot {s t : MachineState} {j v m : Nat}
    (h : SlotAt s (mnodeA j) v m) (hj : j < 36)
    (keep : ∀ a : Word, a.toNat < mnodeA (j+1) → t.getMem a = s.getMem a) :
    SlotAt t (mnodeA j) v m := by
  obtain ⟨hl,hh,hm,hr⟩ := h
  constructor <;> rw [keep] <;> first | assumption |
    (unfold mnodeA; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)

private theorem route_return (s : MachineState) (hp : s.pc = retPC) :
    ∃ t, Steps verifyImage s 2 2 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x10 = 1#64 ∧
      RegsPreserved [.x10] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  let r : Result := ⟨⟨RegFile.init.set .x10 (.c 1#64), [], []⟩,
    .bin .and (.reg .x1) (.c (~~~1#64)), .jump, 2, 2⟩
  have h : symRun {} pathRet retPC 2 = some r := rfl
  have st := symRun_sound h codeAt_routeRet s hp (by simp [Result.obligs, r, Oblig.all])
  exact ⟨_, st, rfl, rfl, SymState.regsPreserved rfl s _, fun _ => rfl⟩

/-- All 36 ordinary path slots, including the modulus and the radix residue. The wire, the high
digits and the route table lie outside the slot frame and are kept by every round. -/
theorem pathSlots_spec : PathSpec := by
  intro s raw sg p hp htab hs hd h1 h3 hg
  obtain ⟨u, su, pu, ru, u10, u11, u15, u16, mu⟩ := route_setup s p hp h1 h3
  have hsu : readBuffer u 80 2754 = raw :=
    (keep_sig (ranges := []) (fun a _ => mu a) (by simp) (by simp)).trans hs
  have o0 : slotOff p 0 = 0 := rfl
  obtain ⟨v, sv, pv, rv, _, _, _, mv, slots⟩ := steps_iterate2
    (fun i t => t.pc = (if i = 36 then retPC else bodyPC) ∧
      RegsPreserved routeClob u t ∧
      t.getReg .x10 = BitVec.ofNat 64 (17324 + slotOff p i) ∧
      t.getReg .x11 = BitVec.ofNat 64 (0xfcd000 + 144 * p.flags + 4 * i) ∧
      t.getReg .x15 = BitVec.ofNat 64 (0x3000 + 32 * i) ∧
      MemEqOutside [(0x30a0, 0x3520)] u t ∧
      ∀ j < i, SlotAt t (mnodeA j) (slotBase p sg j) (slotMod p j)) 39 51 36
    (by
      rintro i hi t ⟨pt, rt, t10, t11, t15, mt, old⟩
      rw [if_neg (by omega)] at pt
      have hraw := (keep_sig mt (by decide) (by decide)).trans hsu
      have tab : RouteTabAt t := by
        intro j hj
        have hj' : 8 * j < 576 := by rw [routeTableBytes_length] at hj; exact hj
        rw [mt _ (by
          intro a ha
          rw [List.mem_singleton.1 ha]
          right
          show 0x3520 ≤ (BitVec.ofNat 64 (0xfccf80 + 8 * j)).toNat
          rw [bv_ofNat_toNat_of_lt (by omega)]
          omega), mu]
        exact htab j hj
      have dg : PathDigits t sg := by
        intro j
        have hj : j.val < 36 := j.isLt
        rw [mt _ (by
          intro a ha
          rw [List.mem_singleton.1 ha, bv_ofNat_toNat_of_lt (by omega)]
          right
          change 0x3520 ≤ _
          omega), mu]
        exact hg j
      obtain ⟨w, sw, pw, rw', w10, w11, w15, new, keep⟩ := route_iter p hi pt hraw hd tab dg
        t10 t11 t15 ((rt _ (by decide)).trans u16)
      refine ⟨w, sw, pw, rt.trans rw' (fun _ h => h) (fun _ h => h), w10, w11, w15,
        mt.trans ?_, ?_⟩
      · intro a ha
        have hh : a.toNat < 0x30a0 ∨ 0x3520 ≤ a.toNat := ha _ List.mem_cons_self
        exact keep _ (by unfold mnodeA; omega)
      · intro j hj
        by_cases e : j = i
        · subst j; exact new
        exact keep_slot (old j (by omega)) (by omega)
          (fun a h => keep a (.inl (by unfold mnodeA at *; omega))))
    u ⟨pu, fun _ _ => rfl, by rw [o0]; exact u10, u11, u15, fun _ _ => rfl, by intros; omega⟩
  rw [if_pos rfl] at pv
  obtain ⟨t, st, pt, ok, rt, mt⟩ := route_return v pv
  refine ⟨t, _, _, ?_, ?_, (su.trans sv).trans st, ⟨?_, ?_, ?_⟩, ok, ?_⟩
  · decide
  · decide
  · rw [pt, rv .x1 (by decide), ru .x1 (by decide)]
  · exact (ru.trans (c := allClob) rv (by decide) (by decide)).trans rt (fun _ h => h) (by decide)
  · exact fun a ha => (mt a).trans ((mv a ha).trans (mu a))
  · exact fun j hj => keep_slot (slots j hj) hj (fun a _ => mt a)

end ShrincsGolfCandidate.S2769.Machine.Survive
