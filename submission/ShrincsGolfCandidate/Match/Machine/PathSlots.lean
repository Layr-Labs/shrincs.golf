-- Modified 2026-12-18 by Kasimir. Use the paired 2,753-byte wire and matching carry.
-- Modified by ty-perbole. Prove the single shared path with two shallow flags and a running adjustment.
-- Modified by ty-perbole. Integrate Sikloon-btc PR 994 (9a7f6b94) path routes with the packed verifier startup.
-- Modified 2026-12-17 (Yukon, pad chain): a slot enters a chain of additions that falls into the core; the proof runs chain and core as one block and carries the chain base in x28.
-- Modified 2026-12-17 (Yukon, path links): a slot is one link; the proof carries the digit pointer and the bit offset of the core from slot to slot and follows the joining jumps of the shared route tails.
-- Modified 2026-12-16 by PiHiker. Prove the shared verifier path decoder.
import ShrincsGolfCandidate.Match.Machine.Slot
import ShrincsGolfCandidate.Match.Machine.Unpack
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2769.Machine.PathP
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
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
def offs (a b j : Nat) : Nat := (((row a b).take j).map fun x => 120 - x).sum
theorem slotOff_eq (p : HTPos) (j : Nat) : slotOff p j = offs (shallow 1 p.lf1.val) (shallow 3 p.lf3.val) j := by rw [slotOff, slotBits_eq]; rfl
end ShrincsGolfCandidate.S2769.Machine.PathP
namespace ShrincsGolfCandidate.S2769.Machine.Survive
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
set_option maxRecDepth 8192
private def slotPC (f : Fin 4) (i : Nat) :=
  VF_PC_route_deep + BitVec.ofNat 64 (4 * pathSlotAt f i)
private def mainPC (f : Fin 4) (i : Nat) :=
  VF_PC_route_deep + BitVec.ofNat 64 (4 * pathMainAt f i)
private def preCode (f : Fin 4) (i : Nat) := (pathRoutes.drop (pathSlotAt f i)).take (pathPreLen f i)
private def itemCode (f : Fin 4) (i : Nat) := (pathRoutes.drop (pathMainAt f i)).take (pathItemLen f i)
private def digitIn (f : Fin 4) (i : Nat) : Nat :=
  2640 + 8 * (if i = 0 then 0 else (routeDigitIndices f).getD (i-1) 0 + 1)
private def adj1 (f : Fin 4) : Word := BitVec.ofNat 64 (8 * (f.val % 2))
private def adj3 (f : Fin 4) : Word := BitVec.ofNat 64 (8 * (f.val / 2))
private def adj15 (f : Fin 4) (i : Nat) : Word :=
  if pathSlotAt f i ≤ 32 then BitVec.ofNat 64 (8 * (f.val % 2 + f.val / 2))
  else BitVec.ofNat 64 (16 * (f.val / 2))
private theorem adj15_init (f : Fin 4) :
    adj15 f 0 = BitVec.ofNat 64 (8 * (f.val % 2 + f.val / 2)) := by
  fin_cases f <;> rfl
private def knownRegs (a b c d e g : Word) : RegFile :=
  (((((RegFile.init.set .x5 (.c a)).set .x19 (.c b)).set .x28 (.c c)).set .x17
    (.c d)).set .x29 (.c e)).set .x15 (.c g)
private def startState (f : Fin 4) (i : Nat) : SymState :=
  ⟨knownRegs (BitVec.ofNat 64 (digitIn f i)) (BitVec.ofNat 64 (pathOff f i - 16384))
    16384#64 (adj1 f) (adj3 f) (adj15 f i), [], []⟩
private def itemSteps (f : Fin 4) (i : Nat) : Nat :=
  pathPreLen f i + pathItemLen f i + (21 - pathPadIndex f i) + 41
private def stepsTo (f : Fin 4) (i : Nat) : Nat := ((List.range i).map (itemSteps f)).sum
private theorem stepsTo_succ (f : Fin 4) (i : Nat) : stepsTo f (i+1) = stepsTo f i + itemSteps f i := by
  simp [stepsTo, List.range_succ]
private theorem stepsTo_le (f : Fin 4) : stepsTo f 36 ≤ 1967 := by
  fin_cases f <;> decide +kernel
private theorem start_eq {s : MachineState} {pc a b c d e g : Word} (hp : s.pc = pc)
    (h5 : s.getReg .x5 = a) (h19 : s.getReg .x19 = b) (h28 : s.getReg .x28 = c)
    (h17 : s.getReg .x17 = d) (h29 : s.getReg .x29 = e) (h15 : s.getReg .x15 = g) :
    (⟨knownRegs a b c d e g, [], []⟩ : SymState).toState s pc = s := by
  subst hp h5 h19 h28 h17 h29 h15
  apply MachineState.ext' <;> try rfl
  funext r
  cases r <;> rfl
private def pathDst (j : Nat) : Addr :=
  ⟨some (.reg .x18), BitVec.ofNat 64 (160 + 8*j)⟩
private def cursor (i : Nat) := BitVec.ofNat 64 (0x3000 + 32*i)
private def pathClob : List Reg :=
  [.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x18,.x19,.x28,.x29,.x31]
private def pathResult (next : Word) (off w idx m : Nat) (rf : RegFile) (n : Nat) : Result :=
  let lo := pathPart off 0
  let d := (digit (143 + idx)).toE.ld
  let hi := E.bin .or (pathHigh off w) (.bin .sll d (.c (BitVec.ofNat 64 w)))
  let fac := E.c (BitVec.ofNat 64 m)
  let res := E.c (BitVec.ofNat 64 (2^64 % m))
  let a := E.bin .mul lo fac
  let b := E.bin .add (.bin .mul hi fac) (.bin .mulhu lo fac)
  let out := [(pathDst 3, res), (pathDst 2, fac), (pathDst 1, b), (pathDst 0, a)]
  let obs := [Oblig.valid (pathDst 3) 8, .valid (pathDst 2) 8, .valid (pathDst 1) 8,
              .valid (pathDst 0) 8, .valid (src 2048#64 off 2) 8,
              .valid (src 2048#64 off 1) 8, .valid (src 2048#64 off 0) 8,
              .valid (digit (143+idx)) 8]
  ⟨⟨rf, out, obs⟩, .c next, .jump, n + 41, n + 53⟩
private def BlockOK (f : Fin 4) (i : Nat) : Prop :=
  ∃ (z a : SymState) (k : Stop) (rf : RegFile),
    symRunAux {} (preCode f i) (slotPC f i) 2 (startState f i) =
      some ⟨z, .c (mainPC f i), k, pathPreLen f i, pathPreLen f i⟩ ∧
    z.obl = [] ∧
    symRunAux {} (itemCode f i) (mainPC f i) 3 z =
      some ⟨a, .c (pathPadPC (pathPadIndex f i)), .jump, pathItemLen f i, pathItemLen f i⟩ ∧
    a.obl = [] ∧
    symRunAux {} (pathPadCode (pathPadIndex f i)) (pathPadPC (pathPadIndex f i)) 64 a =
      some (pathResult (slotPC f (i+1)) (pathOff f i) (pathWidth f i)
        ((routeDigitIndices f).getD i 0) ((routeMods f).getD i 1) rf (21 - pathPadIndex f i)) ∧
    regFilePreserved pathClob rf = true ∧
    rf.get .x18 = .bin .add (.reg .x18) (.c 32#64) ∧
    rf.get .x5 = .c (BitVec.ofNat 64 (digitIn f (i+1))) ∧
    rf.get .x19 = .c (BitVec.ofNat 64 (pathOff f (i+1) - 16384)) ∧
    rf.get .x28 = .c 16384#64 ∧
    rf.get .x17 = .c (adj1 f) ∧
    rf.get .x29 = .c (adj3 f) ∧
    rf.get .x15 = .c (adj15 f (i+1))
private theorem slot_bounds : ∀ (f : Fin 4) (i : Fin 36),
    pathSlotAt f i.val + pathPreLen f i.val ≤ 69 ∧ pathMainAt f i.val + pathItemLen f i.val ≤ 69 := by
  decide +kernel
private theorem pre_code (f : Fin 4) {i : Nat} (hi : i < 36) :
    CodeAt verifyImage (slotPC f i) (preCode f i) :=
  CodeAt.sub codeAt_pathRoutes _ _ (by rw [pathRoutes_length]; exact (slot_bounds f ⟨i, hi⟩).1)
private theorem item_code (f : Fin 4) {i : Nat} (hi : i < 36) :
    CodeAt verifyImage (mainPC f i) (itemCode f i) :=
  CodeAt.sub codeAt_pathRoutes _ _ (by rw [pathRoutes_length]; exact (slot_bounds f ⟨i, hi⟩).2)
private theorem slot_entry (f : Fin 4) : slotPC f 0 = pathRouteEntry f := by
  fin_cases f <;> rfl
private theorem pathOff_zero (f : Fin 4) : pathOff f 0 - 16384 = 300 := by
  fin_cases f <;> decide +kernel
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
private theorem shift_width {w : Nat} (hl : 64 < w) (hu : w < 128) :
    (BitVec.ofNat 64 w).toNat % 64 = w - 64 := by
  rw [bv_ofNat_toNat_of_lt (by omega)]
  omega
private theorem path_step {s : MachineState} {raw : Sig} {sg : ParsedSig} (p : HTPos)
    {i : Nat} (hi : i < 36) (chk : BlockOK (route p) i)
    (hp : s.pc = slotPC (route p) i) (hs : readBuffer s 80 2753 = raw) (hd : decodeSig raw = some sg)
    (h8 : s.getReg .x8 = 0x850#64) (h9 : s.getReg .x9 = 0x4000#64)
    (h18 : s.getReg .x18 = cursor i) (hg : PathDigits s sg)
    (h5 : s.getReg .x5 = BitVec.ofNat 64 (digitIn (route p) i))
    (h19 : s.getReg .x19 = BitVec.ofNat 64 (pathOff (route p) i - 16384))
    (h28 : s.getReg .x28 = 16384#64)
    (h17 : s.getReg .x17 = adj1 (route p)) (h29 : s.getReg .x29 = adj3 (route p))
    (h15 : s.getReg .x15 = adj15 (route p) i) :
    ∃ t, Steps verifyImage s (itemSteps (route p) i) (itemSteps (route p) i + 12) t ∧
      t.pc = slotPC (route p) (i+1) ∧
      RegsPreserved pathClob s t ∧ t.getReg .x18 = cursor (i+1) ∧
      t.getReg .x5 = BitVec.ofNat 64 (digitIn (route p) (i+1)) ∧
      t.getReg .x19 = BitVec.ofNat 64 (pathOff (route p) (i+1) - 16384) ∧
      t.getReg .x28 = 16384#64 ∧
      t.getReg .x17 = adj1 (route p) ∧ t.getReg .x29 = adj3 (route p) ∧
      t.getReg .x15 = adj15 (route p) (i+1) ∧
      SlotAt t (mnodeA i) (slotBase p sg i) (slotMod p i) ∧
      ∀ a : Word, a.toNat < mnodeA i ∨ mnodeA (i+1) ≤ a.toNat → t.getMem a = s.getMem a := by
  obtain ⟨sz,sa,k0,rf,hz,oz,ha,oa,hc,hkeep,hnext,hn5,hn19,hn28,hn17,hn29,hn15⟩ := chk
  let off := OFF_STREAM + slotOff p i
  let w := slotWidth p i
  let idx := slotIndex p i
  let r := pathResult (slotPC (route p) (i+1)) off w idx (slotMod p i) rf (21 - pathPadIndex (route p) i)
  have hk : idx < N_MERKLE := ((slot_order_spec _ (slot_mod_spec p).1).1 _ hi).1
  have hw : 64 < w ∧ w < 128 := by
    have := slotBits_le p i
    unfold w slotWidth
    omega
  have hb : off+w ≤ 22024 := by
    have h := slot_end p hi
    change slotOff p i + slotWidth p i ≤ 4136 at h
    change 16684 + slotOff p i + slotWidth p i ≤ 22024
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
  have hr : symRunAux {} (pathPadCode (pathPadIndex (route p) i))
      (pathPadPC (pathPadIndex (route p) i)) 64 sa = some r := by
    unfold r off w slotWidth slotOff slotMod
    simp only [(route_layout p).2, (route_layout p).1]
    exact hc
  have z := (symRunAux_sound {} verifyImage s _ _ _ _ _ hz (pre_code _ hi) (by simp [oz])).1
  have a := (symRunAux_sound {} verifyImage s _ _ _ _ _ ha (item_code _ hi) (by simp [oa])).1
  have c := (symRunAux_sound {} verifyImage s _ _ _ _ _ hr (codeAt_pathPad _ _)
    ((Oblig.all_iff s _).mp ho)).1
  have es : (startState (route p) i).toState s (slotPC (route p) i) = s := start_eq hp h5 h19 h28 h17 h29 h15
  rw [es] at z
  change Steps verifyImage s (pathPreLen (route p) i) (pathPreLen (route p) i)
    (sz.toState s (mainPC (route p) i)) at z
  change Steps verifyImage _ (pathItemLen (route p) i) (pathItemLen (route p) i)
    (sa.toState s (pathPadPC (pathPadIndex (route p) i))) at a
  change Steps verifyImage _ (21 - pathPadIndex (route p) i + 41) (21 - pathPadIndex (route p) i + 53)
    (r.st.toState s (slotPC (route p) (i+1))) at c
  have trace : Steps verifyImage s (itemSteps (route p) i) (itemSteps (route p) i + 12)
      (r.st.toState s (slotPC (route p) (i+1))) :=
    ((z.trans a).trans c).of_eq (by unfold itemSteps; omega) (by unfold itemSteps; omega)
  refine ⟨_, trace, rfl, SymState.regsPreserved hkeep s _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, path_store hi ?_⟩
  · rw [SymState.toState_getReg]
    change (rf.get .x18).eval s = _
    rw [hnext]
    change s.getReg .x18 + 32#64 = _
    rw [h18, cursor_next]
  · rw [SymState.toState_getReg]
    change (rf.get .x5).eval s = _
    rw [hn5]
    rfl
  · rw [SymState.toState_getReg]
    change (rf.get .x19).eval s = _
    rw [hn19]
    rfl
  · rw [SymState.toState_getReg]
    change (rf.get .x28).eval s = _
    rw [hn28]
    rfl
  · rw [SymState.toState_getReg]
    change (rf.get .x17).eval s = _
    rw [hn17]
    rfl
  · rw [SymState.toState_getReg]
    change (rf.get .x29).eval s = _
    rw [hn29]
    rfl
  · rw [SymState.toState_getReg]
    change (rf.get .x15).eval s = _
    rw [hn15]
    rfl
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
      E.eval, BinOp.eval, ed, pair.1, pair.2, shift_width hw.1 hw.2]
    obtain ⟨lo, high⟩ := slot_product hd p hi hk
    rw [lo, high]
private def symMemBeqP : SymMem → SymMem → Bool
  | [], [] => true
  | (a1, e1) :: xs, (a2, e2) :: ys => Addr.beq a1 a2 && E.beq e1 e2 && symMemBeqP xs ys
  | _, _ => false
private theorem symMemBeqP_eq : ∀ {xs ys : SymMem}, symMemBeqP xs ys = true → xs = ys
  | [], [], _ => rfl
  | (a1, e1) :: xs, (a2, e2) :: ys, h => by
    simp only [symMemBeqP, Bool.and_eq_true] at h
    rw [Addr.beq_eq h.1.1, E.beq_eq h.1.2, symMemBeqP_eq h.2]
private def oblListBeqP : List Oblig → List Oblig → Bool
  | [], [] => true
  | x :: xs, y :: ys => Oblig.beq x y && oblListBeqP xs ys
  | _, _ => false
private theorem oblListBeqP_eq : ∀ {xs ys : List Oblig}, oblListBeqP xs ys = true → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [oblListBeqP, Bool.and_eq_true] at h
    rw [Oblig.beq_eq h.1, oblListBeqP_eq h.2]
private def resEqSameRegsP (r tgt : Result) : Bool :=
  symMemBeqP r.st.mem tgt.st.mem && oblListBeqP r.st.obl tgt.st.obl &&
  E.beq r.pc tgt.pc && (r.stop == tgt.stop) && (r.steps == tgt.steps) && (r.cycles == tgt.cycles)
private theorem resEqSameRegsP_eq {r tgt : Result} (hreg : r.st.regs = tgt.st.regs)
    (h : resEqSameRegsP r tgt = true) : r = tgt := by
  rcases r with ⟨⟨rf1, m1, o1⟩, pc1, st1, s1, c1⟩
  rcases tgt with ⟨⟨rf2, m2, o2⟩, pc2, st2, s2, c2⟩
  dsimp only at hreg
  simp only [resEqSameRegsP, Bool.and_eq_true, beq_iff_eq] at h
  subst hreg
  rw [symMemBeqP_eq h.1.1.1.1.1, oblListBeqP_eq h.1.1.1.1.2, E.beq_eq h.1.1.1.2, h.1.1.2, h.1.2, h.2]
private def blockCheckOne (f : Fin 4) (i : Nat) : Bool :=
  match symRunAux {} (preCode f i) (slotPC f i) 2 (startState f i) with
  | none => false
  | some r1 =>
    E.beq r1.pc (.c (mainPC f i)) &&
    (r1.steps == pathPreLen f i) && (r1.cycles == pathPreLen f i) && r1.st.obl.isEmpty &&
    match symRunAux {} (itemCode f i) (mainPC f i) 3 r1.st with
    | none => false
    | some r2 =>
      E.beq r2.pc (.c (pathPadPC (pathPadIndex f i))) && (r2.stop == .jump) &&
      (r2.steps == pathItemLen f i) && (r2.cycles == pathItemLen f i) && r2.st.obl.isEmpty &&
      match symRunAux {} (pathPadCode (pathPadIndex f i)) (pathPadPC (pathPadIndex f i)) 64 r2.st with
      | none => false
      | some r3 =>
        let rf := r3.st.regs
        resEqSameRegsP r3 (pathResult (slotPC f (i+1)) (pathOff f i) (pathWidth f i)
          ((routeDigitIndices f).getD i 0) ((routeMods f).getD i 1) rf (21 - pathPadIndex f i)) &&
        regFilePreserved pathClob rf &&
        E.beq (rf.get .x18) (.bin .add (.reg .x18) (.c 32#64)) &&
        E.beq (rf.get .x5) (.c (BitVec.ofNat 64 (digitIn f (i+1)))) &&
        E.beq (rf.get .x19) (.c (BitVec.ofNat 64 (pathOff f (i+1) - 16384))) &&
        E.beq (rf.get .x28) (.c 16384#64) &&
        E.beq (rf.get .x17) (.c (adj1 f)) &&
        E.beq (rf.get .x29) (.c (adj3 f)) &&
        E.beq (rf.get .x15) (.c (adj15 f (i+1)))
set_option maxHeartbeats 10000000 in
private theorem blockCheckAll :
    ([0, 1, 2, 3] : List (Fin 4)).all (fun f => (List.range 36).all (blockCheckOne f)) = true := by
  decide +kernel
private theorem blocks_checked (f : Fin 4) (i : Fin 36) : BlockOK f i.val := by
  have hf : f ∈ ([0, 1, 2, 3] : List (Fin 4)) := by fin_cases f <;> decide
  have h := List.all_eq_true.mp (List.all_eq_true.mp blockCheckAll f hf) i.val (List.mem_range.mpr i.isLt)
  unfold blockCheckOne at h
  cases hr1 : symRunAux {} (preCode f i.val) (slotPC f i.val) 2 (startState f i.val) with
  | none => rw [hr1] at h; cases h
  | some r1 =>
    rw [hr1] at h
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
    obtain ⟨⟨⟨⟨hpc1, hst1⟩, hcy1⟩, hobl1⟩, h2⟩ := h
    cases hr2 : symRunAux {} (itemCode f i.val) (mainPC f i.val) 3 r1.st with
    | none => rw [hr2] at h2; cases h2
    | some r2 =>
      rw [hr2] at h2
      simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h2
      obtain ⟨⟨⟨⟨⟨hpc2, hstop2⟩, hst2⟩, hcy2⟩, hobl2⟩, h3⟩ := h2
      cases hr3 : symRunAux {} (pathPadCode (pathPadIndex f i.val)) (pathPadPC (pathPadIndex f i.val)) 64 r2.st with
      | none => rw [hr3] at h3; cases h3
      | some r3 =>
        rw [hr3] at h3
        simp only [Bool.and_eq_true] at h3
        rcases r1 with ⟨z, pc1, k, s1, c1⟩
        rcases r2 with ⟨a, pc2, k2, s2, c2⟩
        dsimp only at hpc1 hst1 hcy1 hobl1 hpc2 hstop2 hst2 hcy2 hobl2 hr2
        rw [E.beq_eq hpc1, hst1, hcy1] at hr1
        rw [E.beq_eq hpc2, hstop2, hst2, hcy2] at hr2
        refine ⟨z, a, k, r3.st.regs, hr1, hobl1, hr2, hobl2, ?_,
          h3.1.1.1.1.1.1.1.2,
          E.beq_eq h3.1.1.1.1.1.1.2, E.beq_eq h3.1.1.1.1.1.2,
          E.beq_eq h3.1.1.1.1.2, E.beq_eq h3.1.1.1.2,
          E.beq_eq h3.1.1.2, E.beq_eq h3.1.2, E.beq_eq h3.2⟩
        rw [hr3]
        exact congrArg some (resEqSameRegsP_eq (r := r3)
          (tgt := pathResult (slotPC f (i.val+1)) (pathOff f i.val) (pathWidth f i.val)
            ((routeDigitIndices f).getD i.val 0) ((routeMods f).getD i.val 1) r3.st.regs (21 - pathPadIndex f i.val))
          rfl h3.1.1.1.1.1.1.1.1)
private theorem keep_slot {s t : MachineState} {j v m : Nat}
    (h : SlotAt s (mnodeA j) v m) (hj : j < 36)
    (keep : ∀ a : Word, a.toNat < mnodeA (j+1) → t.getMem a = s.getMem a) :
    SlotAt t (mnodeA j) v m := by
  obtain ⟨hl,hh,hm,hr⟩ := h
  constructor <;> rw [keep] <;> first | assumption |
    (unfold mnodeA; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
private theorem path_prefix {s : MachineState} {raw : Sig} {sg : ParsedSig} (p : HTPos)
    (hp : s.pc = pathRouteEntry (route p)) (hs : readBuffer s 80 2753 = raw) (hd : decodeSig raw = some sg)
    (h8 : s.getReg .x8 = 0x850#64) (h9 : s.getReg .x9 = 0x4000#64)
    (h18 : s.getReg .x18 = 0x3000#64) (hg : PathDigits s sg)
    (h5 : s.getReg .x5 = 2640#64) (h19 : s.getReg .x19 = 300#64)
    (h28 : s.getReg .x28 = 16384#64)
    (h17 : s.getReg .x17 = adj1 (route p)) (h29 : s.getReg .x29 = adj3 (route p))
    (h15 : s.getReg .x15 = adj15 (route p) 0) :
    ∀ i ≤ 36, let n := stepsTo (route p) i
    ∃ t, Steps verifyImage s n (n + 12*i) t ∧ t.pc = slotPC (route p) i ∧
      RegsPreserved pathClob s t ∧ t.getReg .x18 = cursor i ∧
      t.getReg .x5 = BitVec.ofNat 64 (digitIn (route p) i) ∧
      t.getReg .x19 = BitVec.ofNat 64 (pathOff (route p) i - 16384) ∧
      t.getReg .x28 = 16384#64 ∧
      t.getReg .x17 = adj1 (route p) ∧ t.getReg .x29 = adj3 (route p) ∧
      t.getReg .x15 = adj15 (route p) i ∧
      MemEqOutside [(0x30a0, 0x3520)] s t ∧
      ∀ j < i, SlotAt t (mnodeA j) (slotBase p sg j) (slotMod p j) := by
  intro i
  induction i with
  | zero =>
    intro _ n
    refine ⟨s, Steps.refl s, ?_, RegsPreserved.refl _ s, h18, h5, ?_, h28, h17, h29, h15, MemEqOutside.refl _ s, by intros; omega⟩
    · rw [slot_entry]; exact hp
    · rw [pathOff_zero]; exact h19
  | succ i ih =>
    intro hi n
    obtain ⟨u, st, pu, ru, cu, u5, u19, u28, u17, u29, u15, mu, old⟩ := ih (by omega)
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
    obtain ⟨t, st', pt, rt, ct, t5, t19, t28, t17, t29, t15, new, keep⟩ := path_step p hi (blocks_checked _ ⟨i,hi⟩) pu
      ((keep_sig mu (by decide) (by decide)).trans hs) hd
      ((ru _ (by decide)).trans h8) ((ru _ (by decide)).trans h9) cu gu u5 u19 u28 u17 u29 u15
    refine ⟨t, (st.trans st').of_eq (by unfold n; rw [stepsTo_succ]) ?_, pt,
      ru.trans rt (fun _ h => h) (fun _ h => h), ct, t5, t19, t28, t17, t29, t15, mu.trans ?_, ?_⟩
    · unfold n
      rw [stepsTo_succ]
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
    have e : pathSlotAt f 36 = 67 := by fin_cases f <;> rfl
    have h : (pathRoutes.drop 67).take 2 = pathRet := by decide +kernel
    have g := CodeAt.sub codeAt_pathRoutes 67 2 (by rw [pathRoutes_length])
    rw [h] at g
    rw [slotPC, e]
    exact g
  let r : Result := ⟨⟨RegFile.init.set .x10 (.c 1#64), [], []⟩,
    .bin .and (.reg .x1) (.c (~~~1#64)), .jump, 2, 2⟩
  have h : symRun {} pathRet (slotPC f 36) 2 = some r := rfl
  have st := symRun_sound h hc s hp (by simp [Result.obligs, r, Oblig.all])
  exact ⟨_, st, rfl, rfl, SymState.regsPreserved rfl s _, fun _ => rfl⟩
theorem pathSlots_spec : PathSpec := by
  intro s raw sg p hp hs hd h1 h3 hg
  obtain ⟨u, k, hk, st, pu, u8, u9, u18, u5, u19, u28, u17, u29, u15, ra, hm, ru⟩ := path_dispatch_frame s p hp h1 h3
  have mu : MemEqOutside [(0x30a0, 0x3520)] s u := by
    intro a _
    exact congrFun hm a
  have gu : PathDigits u sg := fun i => (congrFun hm _).trans (hg i)
  obtain ⟨v, stv, pv, rv, _, _, _, _, _, _, _, mv, slots⟩ := path_prefix p pu
    ((keep_sig mu (by decide) (by decide)).trans hs) hd u8 u9 u18 gu u5 u19 u28 u17 u29
      (by rw [adj15_init]; exact u15) 36 le_rfl
  obtain ⟨t, stt, pt, ok, rt, mt⟩ := path_return (route p) v pv
  have hle := stepsTo_le (route p)
  refine ⟨t, _, _, ?_, ?_, (st.trans stv).trans stt, ⟨?_, ?_, ?_⟩, ok, ?_⟩
  · omega
  · omega
  · rw [pt, rv .x1 (by decide), ra]
  · exact (ru.trans (c := allClob) rv (fun _ h => h) (by decide)).trans rt (fun _ h => h) (by decide)
  · exact (mu.trans mv).trans (fun a _ => mt a)
  · exact fun j hj => keep_slot (slots j hj) hj (fun a _ => mt a)
end ShrincsGolfCandidate.S2769.Machine.Survive
