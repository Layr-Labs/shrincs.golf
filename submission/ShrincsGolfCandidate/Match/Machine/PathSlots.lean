-- Modified 2026-12-16 by PiHiker. Prove the shared verifier path decoder.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.Match.Machine.Slot
import ShrincsGolfCandidate.Match.Machine.Unpack

/-! # Stream offsets and execution of the four modular path routines -/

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

private def startAt (f : Fin 4) (i : Nat) := ((List.range i).flatMap (pathBlock f)).length

private def slotPC (f : Fin 4) (i : Nat) :=
  pathRouteEntry f + BitVec.ofNat 64 (4 * startAt f i)

private def pathDst (j : Nat) : Addr :=
  ⟨some (.reg .x18), BitVec.ofNat 64 (160 + 8*j)⟩

private def cursor (i : Nat) := BitVec.ofNat 64 (0x3000 + 32*i)

private def pathClob : List Reg :=
  [.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x18,.x28,.x29,.x31]

private def pathResult (next : Word) (off w idx m : Nat) (rf : RegFile) : Result :=
  let lo := pathPart off 0
  let d := (digit (143 + idx)).toE.ld
  let hi := E.bin .or (pathHigh off w) (.bin .sll d (.c (BitVec.ofNat 64 (w-64))))
  let fac := E.c (BitVec.ofNat 64 m)
  let res := E.c (BitVec.ofNat 64 (2^64 % m))
  let a := E.bin .mul lo fac
  let b := E.bin .add (.bin .mul hi fac) (.bin .mulhu lo fac)
  let out := [(pathDst 3, res), (pathDst 2, fac), (pathDst 1, b), (pathDst 0, a)]
  let obs := [Oblig.valid (pathDst 3) 8, .valid (pathDst 2) 8, .valid (pathDst 1) 8,
              .valid (pathDst 0) 8, .valid (src 2048#64 off 2) 8,
              .valid (src 2048#64 off 1) 8, .valid (src 2048#64 off 0) 8,
              .valid (digit (143+idx)) 8]
  ⟨⟨rf, out, obs⟩, .c next, .jump, 37, 46⟩

/-- The three traces share a symbolic reference state. Only the last trace
has memory obligations. The link returns directly to the next descriptor. -/
private def BlockOK (f : Fin 4) (i : Nat) : Prop :=
  ∃ (a b : SymState) (rf : RegFile),
    symRun {} (pathBlock f i) (slotPC f i) 2 =
      some ⟨a, .c (pathPadPC (pathPadIndex f i)), .jump, 2, 2⟩ ∧
    a.obl = [] ∧
    symRunAux {} (pathPadCode (pathPadIndex f i)) (pathPadPC (pathPadIndex f i)) 4 a =
      some ⟨b, .c pathCorePC, .jump, 4, 4⟩ ∧
    b.obl = [] ∧
    symRunAux {} pathCore pathCorePC 37 b =
      some (pathResult (slotPC f (i+1)) (pathOff f i) (pathWidth f i)
        ((routeDigitIndices f).getD i 0) ((routeMods f).getD i 1) rf) ∧
    regFilePreserved pathClob rf = true ∧
    rf.get .x18 = .bin .add (.reg .x18) (.c 32#64)

private theorem path_code (f : Fin 4) {i : Nat} (hi : i < 36) :
    CodeAt verifyImage (slotPC f i) (pathBlock f i) := by
  have split (n : Nat) (hn : i < n) :
      ∃ tail, (List.range n).flatMap (pathBlock f) =
        (List.range i).flatMap (pathBlock f) ++ (pathBlock f i ++ tail) := by
    induction n with
    | zero => omega
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append]
      by_cases h : i = n
      · subst i
        exact ⟨[], by simp⟩
      · obtain ⟨tail, ht⟩ := ih (by omega)
        exact ⟨tail ++ pathBlock f n, by simp [ht, List.append_assoc]⟩
  obtain ⟨tail, ht⟩ := split 36 hi
  have h := codeAt_pathRoute f
  rw [pathRouteCode, ht] at h
  have g := CodeAt.sub h (startAt f i) (pathBlock f i).length (by simp [startAt])
  simpa only [slotPC, startAt, List.append_assoc, List.drop_left, List.take_left] using g

private theorem pathDst_eq {s : MachineState} {i : Nat}
    (hs : s.getReg .x18 = cursor i) (j : Nat) :
    (pathDst j).eval s = BitVec.ofNat 64 (mnodeA i + 8*j) := by
  simp only [pathDst, Addr.eval, E.eval, hs, mnodeA, cursor]
  rw [bv_ofNat_add]
  congr 1
  omega

private theorem cursor_next (i : Nat) : cursor i + 32#64 = cursor (i+1) := by
  unfold cursor
  rw [show (32#64 : Word) = BitVec.ofNat 64 32 from rfl, bv_ofNat_add]
  congr 1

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

private theorem path_step {s : MachineState} {raw : Sig} {sg : ParsedSig} (p : HTPos)
    {i : Nat} (hi : i < 36) (chk : BlockOK (route p) i)
    (hp : s.pc = slotPC (route p) i) (hs : readBuffer s 80 2754 = raw) (hd : decodeSig raw = some sg)
    (h8 : s.getReg .x8 = 0x850#64) (h9 : s.getReg .x9 = 0x4000#64)
    (h18 : s.getReg .x18 = cursor i) (hg : PathDigits s sg) :
    ∃ t, Steps verifyImage s 43 52 t ∧ t.pc = slotPC (route p) (i+1) ∧
      RegsPreserved pathClob s t ∧ t.getReg .x18 = cursor (i+1) ∧
      SlotAt t (mnodeA i) (slotBase p sg i) (slotMod p i) ∧
      ∀ a : Word, a.toNat < mnodeA i ∨ mnodeA (i+1) ≤ a.toNat → t.getMem a = s.getMem a := by
  obtain ⟨sa,sb,rf,ha,oa,hbp,ob,hc,hkeep,hnext⟩ := chk
  let off := OFF_STREAM + slotOff p i
  let w := slotWidth p i
  let idx := slotIndex p i
  let r := pathResult (slotPC (route p) (i+1)) off w idx (slotMod p i) rf
  have hk : idx < N_MERKLE := ((slot_order_spec _ (slot_mod_spec p).1).1 _ hi).1
  have hw : 64 < w ∧ w < 128 := by
    have := slotBits_le p i
    unfold w slotWidth
    omega
  have hb : off+w ≤ 22032 := by
    have h := slot_end p hi
    change slotOff p i + slotWidth p i ≤ 4145 at h
    change 16684 + slotOff p i + slotWidth p i ≤ 22032
    omega
  have va (j : Nat) (hj : j ≤ 2) : accessValid ((src 2048#64 off j).eval s) 8 = true := by
    rw [src_eq 2048#64 h8]
    exact accessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega)
  have vb (j : Nat) (hj : j ≤ 3) : accessValid ((pathDst j).eval s) 8 = true := by
    rw [pathDst_eq h18]
    unfold mnodeA
    exact accessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega)
  have vd : accessValid ((digit (143+idx)).eval s) 8 = true := by
    rw [digit_eq h9]
    change idx < 36 at hk
    unfold suffixDigitAddr
    exact accessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega)
  have ho : r.obligs s := by
    simp only [r, Result.obligs, pathResult]
    simp only [Oblig.all, Oblig.holds, va 0 (by decide), va 1 (by decide), va 2 (by decide),
      vd, vb 0 (by decide), vb 1 (by decide), vb 2 (by decide), vb 3 (by decide), and_self]
  have hr : symRunAux {} pathCore pathCorePC 37 sb = some r := by
    unfold r off w slotWidth slotOff slotMod
    simp only [(route_layout p).2, (route_layout p).1]
    exact hc
  have a := symRun_sound ha (path_code _ hi) s hp (by simp [Result.obligs, oa, Oblig.all])
  have b := (symRunAux_sound {} verifyImage s _ _ _ _ _ hbp (codeAt_pathPad _ _)
    (by simp [ob])).1
  have c := (symRunAux_sound {} verifyImage s _ _ _ _ _ hr codeAt_pathCore
    ((Oblig.all_iff s _).mp ho)).1
  change Steps verifyImage s 2 2 (sa.toState s (pathPadPC (pathPadIndex (route p) i))) at a
  change Steps verifyImage _ 4 4 (sb.toState s pathCorePC) at b
  have trace : Steps verifyImage s 43 52 (r.st.toState s (slotPC (route p) (i+1))) :=
    (a.trans b).trans c
  refine ⟨_, trace, rfl, SymState.regsPreserved hkeep s _, ?_, path_store hi ?_⟩
  · rw [SymState.toState_getReg]
    change (rf.get .x18).eval s = _
    rw [hnext]
    change s.getReg .x18 + 32#64 = _
    rw [h18, cursor_next]
  · intro a
    have pair := path_pair h8 hs hw.1 hw.2 hb
    have ed : s.getMem ((digit (143+idx)).toE.eval s) = BitVec.ofNat 64 (sg.hi ⟨idx,hk⟩) := by
      rw [Addr.toE_eval, digit_eq h9]
      exact hg ⟨idx,hk⟩
    have e0 := pathDst_eq h18 0
    have e1 := pathDst_eq h18 1
    have e2 := pathDst_eq h18 2
    have e3 := pathDst_eq h18 3
    change (pathDst 0).eval s = BitVec.ofNat 64 (mnodeA i) at e0
    change (pathDst 1).eval s = BitVec.ofNat 64 (mnodeA i+8) at e1
    change (pathDst 2).eval s = BitVec.ofNat 64 (mnodeA i+16) at e2
    change (pathDst 3).eval s = BitVec.ofNat 64 (mnodeA i+24) at e3
    simp only [SymState.toState_getMem, r, pathResult, memEval, e0,e1,e2,e3,
      E.eval, BinOp.eval, ed, pair.1, pair.2, shift_val (by omega : w-64 < 64)]
    obtain ⟨lo, high⟩ := slot_product hd p hi hk
    rw [lo, high]
set_option maxHeartbeats 7000000 in
private theorem blocks_checked (f : Fin 4) (i : Fin 36) : BlockOK f i.val := by
  fin_cases f <;> fin_cases i <;> exact ⟨_,_,_,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem keep_slot {s t : MachineState} {j v m : Nat}
    (h : SlotAt s (mnodeA j) v m) (hj : j < 36)
    (keep : ∀ a : Word, a.toNat < mnodeA (j+1) → t.getMem a = s.getMem a) :
    SlotAt t (mnodeA j) v m := by
  obtain ⟨hl,hh,hm,hr⟩ := h
  constructor <;> rw [keep] <;> first | assumption |
    (unfold mnodeA; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)

/-- The induction retains the wire and the high-digit table outside the slot frame.
Each block has three multiplies, hence nine extra cycles. -/
private theorem path_prefix {s : MachineState} {raw : Sig} {sg : ParsedSig} (p : HTPos)
    (hp : s.pc = pathRouteEntry (route p)) (hs : readBuffer s 80 2754 = raw) (hd : decodeSig raw = some sg)
    (h8 : s.getReg .x8 = 0x850#64) (h9 : s.getReg .x9 = 0x4000#64)
    (h18 : s.getReg .x18 = 0x3000#64) (hg : PathDigits s sg) :
    ∀ i ≤ 36, let n := 43*i
    ∃ t, Steps verifyImage s n (n + 9*i) t ∧ t.pc = slotPC (route p) i ∧
      RegsPreserved pathClob s t ∧ t.getReg .x18 = cursor i ∧ MemEqOutside [(0x30a0, 0x3520)] s t ∧
      ∀ j < i, SlotAt t (mnodeA j) (slotBase p sg j) (slotMod p j) := by
  intro i
  induction i with
  | zero =>
    intro _ n
    refine ⟨s, Steps.refl s, ?_, RegsPreserved.refl _ s, h18, MemEqOutside.refl _ s, by intros; omega⟩
    rw [hp, slotPC, show startAt (route p) 0 = 0 from rfl, Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  | succ i ih =>
    intro hi n
    obtain ⟨u, st, pu, ru, cu, mu, old⟩ := ih (by omega)
    have gu : PathDigits u sg := by
      intro j
      have hj : j.val < 36 := j.isLt
      rw [mu _ (by
        intro a ha
        rw [List.mem_singleton.1 ha, bv_ofNat_toNat_of_lt (by omega)]
        right
        change 0x3520 ≤ _
        omega)]
      exact hg j
    obtain ⟨t, st', pt, rt, ct, new, keep⟩ := path_step p hi (blocks_checked _ ⟨i,hi⟩) pu
      ((keep_sig mu (by decide) (by decide)).trans hs) hd
      ((ru _ (by decide)).trans h8) ((ru _ (by decide)).trans h9) cu gu
    refine ⟨t, (st.trans st').of_eq (by unfold n; omega) ?_, pt,
      ru.trans rt (fun _ h => h) (fun _ h => h), ct, mu.trans ?_, ?_⟩
    · unfold n
      omega
    · intro a ha
      have hh : a.toNat < 0x30a0 ∨ 0x3520 ≤ a.toNat := ha _ List.mem_cons_self
      exact keep _ (by unfold mnodeA; omega)
    · intro j hj
      by_cases e : j = i
      · subst j; exact new
      exact keep_slot (old j (by omega)) (by omega) (fun a h => keep a (.inl (by unfold mnodeA at *; omega)))

private theorem path_return (f : Fin 4) (s : MachineState) (hp : s.pc = slotPC f 36) :
    ∃ t, Steps verifyImage s 2 2 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x10 = 1#64 ∧
      RegsPreserved [.x10] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hc : CodeAt verifyImage (slotPC f 36) pathRet := by
    have h := codeAt_pathRoute f
    rw [pathRouteCode] at h
    have g := CodeAt.sub h (startAt f 36) pathRet.length (by simp [startAt])
    simpa only [slotPC, startAt, List.drop_left, List.take_length] using g
  let r : Result := ⟨⟨RegFile.init.set .x10 (.c 1#64), [], []⟩,
    .bin .and (.reg .x1) (.c (~~~1#64)), .jump, 2, 2⟩
  have h : symRun {} pathRet (slotPC f 36) 2 = some r := rfl
  have st := symRun_sound h hc s hp (by simp [Result.obligs, r, Oblig.all])
  exact ⟨_, st, rfl, rfl, SymState.regsPreserved rfl s _, fun _ => rfl⟩

/-- All 36 ordinary path slots, including the modulus and the radix residue. -/
theorem pathSlots_spec : PathSpec := by
  intro s raw sg p hp hs hd h1 h3 hg
  obtain ⟨u, k, hk, st, pu, u8, u9, u18, ra, hm, ru⟩ := path_dispatch_frame s p hp h1 h3
  have mu : MemEqOutside [(0x30a0, 0x3520)] s u := by
    intro a _
    exact congrFun hm a
  have gu : PathDigits u sg := fun i => (congrFun hm _).trans (hg i)
  obtain ⟨v, stv, pv, rv, _, mv, slots⟩ := path_prefix p pu
    ((keep_sig mu (by decide) (by decide)).trans hs) hd u8 u9 u18 gu 36 le_rfl
  obtain ⟨t, stt, pt, ok, rt, mt⟩ := path_return (route p) v pv
  refine ⟨t, _, _, ?_, ?_, (st.trans stv).trans stt, ⟨?_, ?_, ?_⟩, ok, ?_⟩
  · omega
  · omega
  · rw [pt, rv .x1 (by decide), ra]
  · exact (ru.trans (c := allClob) rv (fun _ h => h) (by decide)).trans rt (fun _ h => h) (by decide)
  · exact (mu.trans mv).trans (fun a _ => mt a)
  · exact fun j hj => keep_slot (slots j hj) hj (fun a _ => mt a)

end ShrincsGolfCandidate.S2769.Machine.Survive
