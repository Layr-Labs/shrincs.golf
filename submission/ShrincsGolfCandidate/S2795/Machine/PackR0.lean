import ShrincsGolfCandidate.S2795.Machine.PackBytes

/-! # `pack_sig`: chain values, path nodes and carried remainders (`CODE_pack_sig[29..108]`) -/

namespace ShrincsGolfCandidate.S2795.Machine.PackSig

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.CodecBits ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.LeafByteSpecs
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Bits of the encoding -/

theorem enc_slot (p : ParsedSig) {i k : Nat} (hi : i < 169) (hk : k < 120) : (encodeSig p).getLsbD (8 * (15 * i) + k) = (slotOf p i).getLsbD k := by
  rw [bits_encode p (by omega), if_pos (by rw [offs.1]; omega), show (8 * (15 * i) + k) / 120 = i by omega, show (8 * (15 * i) + k) % 120 = k by omega]
theorem enc_rem (p : ParsedSig) {c k : Nat} (hc : c < 5) (hk : k < 104) : (encodeSig p).getLsbD (8 * (2535 + 13 * c) + k) = (p.carried c).testBit k := by
  obtain ⟨o1, o2, o3, o4, -, -⟩ := offs
  rw [bits_encode p (by omega), if_neg (by omega), if_pos (by omega), show (8 * (2535 + 13 * c) + k - OFF_CARRY) / 104 = c by omega,
    show (8 * (2535 + 13 * c) + k - OFF_CARRY) % 104 = k by omega]

theorem lo0_bit (nd : Node) {k : Nat} (h : k < 64) : (nodeLo0 nd).getLsbD k = nd.getLsbD k := by
  rw [nodeLo0, BitVec.getLsbD_extractLsb', decide_eq_true h, Bool.true_and, Nat.zero_add]
theorem lo1_bit (nd : Node) {k : Nat} (h : k < 64) : (nodeLo1 nd).getLsbD k = nd.getLsbD (64 + k) := by
  rw [nodeLo1, BitVec.getLsbD_extractLsb', decide_eq_true h, Bool.true_and]

theorem node_hiDig_chain (nd : Node) :
    (nodeLo1 nd >>> (57 : Nat)) ||| (BitVec.ofNat 64 (nodeHiBit nd) <<< (7 : Nat)) =
      BitVec.ofNat 64 (nd.toNat / 2 ^ 121) := by
  have hlt : nd.toNat < 2 ^ 129 := nd.isLt
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, nodeLo1, BitVec.getLsbD_extractLsb']
  have hrhs : (BitVec.ofNat 64 (nd.toNat / 2 ^ 121)).getLsbD k = nd.toNat.testBit (121 + k) := by
    rw [← BitVec.testBit_toNat, bv_ofNat_toNat_of_lt (by omega : nd.toNat / 2 ^ 121 < 2 ^ 64),
      Nat.testBit_div_two_pow, Nat.add_comm]
  rw [hrhs]
  by_cases hk7 : k < 7
  · simp only [show 57 + k < 64 by omega, decide_true, Bool.true_and, hk7, Bool.not_true,
      Bool.and_false, Bool.false_and, Bool.or_false]
    rw [← BitVec.testBit_toNat, show 64 + (57 + k) = 121 + k by omega]
  · by_cases hk8 : k = 7
    · subst hk8
      simp only [show ¬ (57 + 7 < 64) by decide, decide_false, Bool.false_and, Bool.false_or,
        show (7 : Nat) < 64 by decide, decide_true, Bool.true_and, show ¬ ((7 : Nat) < 7) by decide,
        Bool.not_false, Nat.sub_self, nodeHiBit, show 121 + 7 = 128 from rfl]
      rw [← BitVec.testBit_toNat (x := nd) (i := 128)]
      cases nd.toNat.testBit 128 <;> rfl
    · have h1 : ¬ (57 + k < 64) := by omega
      have h2 : ¬ (k < 7) := by omega
      have h3 : (BitVec.ofNat 64 (nodeHiBit nd)).getLsbD (k - 7) = false := by
        unfold nodeHiBit; rw [show k - 7 = (k - 8) + 1 by omega]
        cases nd.getLsbD 128 <;> (rw [← BitVec.testBit_toNat]; simp [Nat.testBit_succ])
      have h4 : nd.toNat.testBit (121 + k) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [h1, h2, h3, h4]

theorem node_hiDig_merkle {e : Nat} {nd : Node} (hm : InMerkle e nd) :
    nodeLo1 nd >>> (56 : Nat) = BitVec.ofNat 64 (nd.toNat / 2 ^ 120) := by
  have hlt : nd.toNat < 2 ^ 128 := lt_trans hm (merkleRadix_lt e)
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_ushiftRight, nodeLo1, BitVec.getLsbD_extractLsb']
  have hrhs : (BitVec.ofNat 64 (nd.toNat / 2 ^ 120)).getLsbD k = nd.toNat.testBit (120 + k) := by
    rw [← BitVec.testBit_toNat, bv_ofNat_toNat_of_lt (by omega : nd.toNat / 2 ^ 120 < 2 ^ 64),
      Nat.testBit_div_two_pow, Nat.add_comm]
  rw [hrhs]
  by_cases hk8 : k < 8
  · simp only [show 56 + k < 64 by omega, decide_true, Bool.true_and, ← BitVec.testBit_toNat,
      show 64 + (56 + k) = 120 + k by omega]
  · have h1 : ¬ (56 + k < 64) := by omega
    have h4 : nd.toNat.testBit (120 + k) = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [h1, h4]

theorem node_bit120_word (nd : Node) :
    (nodeLo1 nd >>> (56 : Nat)) &&& 1#64 = BitVec.ofNat 64 (if nd.getLsbD 120 then 1 else 0) := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, nodeLo1, BitVec.getLsbD_extractLsb']
  cases k with
  | zero =>
    simp only [show (0 : Nat) + 56 < 64 by decide, decide_true, Bool.true_and, Nat.add_zero,
      show 64 + 56 = 120 from rfl, show (1#64 : Word).getLsbD 0 = true from rfl, Bool.and_true]
    cases nd.getLsbD 120 <;> rfl
  | succ k' =>
    have h1 : (1#64 : Word).getLsbD (k' + 1) = false := by
      rw [← BitVec.testBit_toNat, show (1#64 : Word).toNat = 1 from rfl, Nat.testBit_succ]; simp
    have h2 : (BitVec.ofNat 64 (if nd.getLsbD 120 then 1 else 0)).getLsbD (k' + 1) = false := by
      cases nd.getLsbD 120 <;> (rw [← BitVec.testBit_toNat]; simp [Nat.testBit_succ])
    rw [h1, h2, Bool.and_false]

theorem slot_chain (p : ParsedSig) {i : Nat} (h : i < 133) : slotOf p i = p.chainLike i := if_pos (by show i < 1 + 132; omega)
theorem slot_node (p : ParsedSig) (j : Nat) : slotOf p (133 + j) = p.node j := by
  rw [slotOf, if_neg (by show ¬ 133 + j < 1 + 132; omega), show 133 + j - (1 + N_CHAINS) = j by show 133 + j - (1 + 132) = j; omega]

theorem or_bit (acc : Word) (b : Bool) (pos : Nat) (hpos : pos < 64) (k : Nat) (hk : k < 64) :
    (acc ||| (BitVec.ofNat 64 (if b then 1 else 0) <<< ((BitVec.ofNat 64 pos).toNat % 64))).getLsbD k = (acc.getLsbD k || (decide (k = pos) && b)) := by
  rw [bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt hpos, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  congr 1
  by_cases h1 : k < pos
  · simp [h1, show k ≠ pos by omega]
  · by_cases h2 : k = pos
    · subst h2; simp [hk]; cases b <;> rfl
    · obtain ⟨d, hd⟩ : ∃ d, k - pos = d + 1 := ⟨k - pos - 1, by omega⟩
      rw [hd]; cases b <;> simp [h2, ← BitVec.testBit_toNat, Nat.testBit_succ]

/-! ### Chain values -/

/-- Bits 120 of slots `0` to `i - 1` in `s6`, `s7`, `s5`. -/
def Mid (s : MachineState) (p : ParsedSig) (i : Nat) : Prop := ∀ k < 64,
  (s.getReg .x22).getLsbD k = (decide (k < i) && (p.chainLike k).getLsbD 120) ∧
  (s.getReg .x23).getLsbD k = (decide (64 + k < i) && (p.chainLike (64 + k)).getLsbD 120) ∧
  (s.getReg .x21).getLsbD k = (decide (128 + k < i) && (p.chainLike (128 + k)).getLsbD 120)

theorem mid_hit (p : ParsedSig) (i k o : Nat) (h : o ≤ i) : (decide (o + k < i + 1) && (p.chainLike (o + k)).getLsbD 120) =
    ((decide (o + k < i) && (p.chainLike (o + k)).getLsbD 120) || (decide (k = i - o) && (p.chainLike i).getLsbD 120)) := by
  by_cases h1 : k = i - o
  · subst h1; rw [show o + (i - o) = i by omega]; simp
  · simp [h1, show o + k < i + 1 ↔ o + k < i by omega]
theorem mid_miss (p : ParsedSig) {i j : Nat} (h : j ≠ i) : (decide (j < i + 1) && (p.chainLike j).getLsbD 120) = (decide (j < i) && (p.chainLike j).getLsbD 120) := by
  simp [show j < i + 1 ↔ j < i by omega]

private def cI : List (BitVec 32) := (CODE_pack_sig.drop 29).take 7
private def cB1 : List (BitVec 32) := (CODE_pack_sig.drop 44).take 6
private def cL : List (BitVec 32) := (CODE_pack_sig.drop 50).take 3
private def cB2 : List (BitVec 32) := (CODE_pack_sig.drop 53).take 2
private def cM : List (BitVec 32) := (CODE_pack_sig.drop 55).take 4
private def cG : List (BitVec 32) := (CODE_pack_sig.drop 59).take 3
private def cT : List (BitVec 32) := (CODE_pack_sig.drop 62).take 11
shrincs_block cISym := symRun {} cI 0x1000#64 10
shrincs_block cB1Sym := symRun {} cB1 0x1000#64 10
shrincs_block cLSym := symRun {} cL 0x1000#64 3
shrincs_block cB2Sym := symRun {} cB2 0x1000#64 10
shrincs_block cMSym := symRun {} cM 0x1000#64 4
shrincs_block cGSym := symRun {} cG 0x1000#64 10
shrincs_block cTSym := symRun {} cT 0x1000#64 20
private theorem cIi : allPcIndep cI = true := rfl
private theorem cB1i : allPcIndep cB1 = true := rfl
private theorem cLi : allPcIndep cL = true := rfl
private theorem cB2i : allPcIndep cB2 = true := rfl
private theorem cMi : allPcIndep cM = true := rfl
private theorem cGi : allPcIndep cG = true := rfl
private theorem cTi : allPcIndep cT = true := rfl

theorem ult_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = decide (a < b) := by
  rw [BitVec.ult, bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb]

/-- Bit 120 of slot `i` goes to its place. -/
private theorem mid_branch (p : ParsedSig) (i : Nat) (hi : i < 133) (s : MachineState)
    (hpc : s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * (if 64 ≤ i then 53 else 50))) (h9 : s.getReg .x9 = BitVec.ofNat 64 i)
    (h7 : s.getReg .x7 = BitVec.ofNat 64 (if (p.chainLike i).getLsbD 120 then 1 else 0)) (hM : Mid s p i) :
    ∃ t k, k ≤ 6 ∧ Steps signImage s k k t ∧ t.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 62) ∧
      RegsPreserved [.x7, .x21, .x22, .x23, .x28] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧ Mid t p (i + 1) := by
  by_cases h : 64 ≤ i
  · rw [if_pos h] at hpc
    have r1 := symRun_reloc cB2Sym cB2i (CodeAt.sub codeAt_SG_pack_sig 53 2 (by decide)) s hpc (by trivial)
    set u := cB2Sym.res.st.toState s _ with hu
    have ur : RegsPreserved [.x28] s u := regsPreserved_of_sym rfl s _
    have um : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
    have hc2 : CmpOp.eval .geu (s.getReg .x9) 128#64 = decide (128 ≤ i) := by
      dsimp only [CmpOp.eval]; rw [h9, bv_uge_eq, bv_ofNat_toNat_of_lt (show i < 2 ^ 64 by omega)]; rfl
    have hsub : ∀ o ≤ i, ∀ c : Word, BitVec.ofNat 64 o + c = 0#64 → BitVec.ofNat 64 i + c = BitVec.ofNat 64 (i - o) := fun o ho c hc => by
      rw [show i = (i - o) + o by omega, ← bv_ofNat_add, BitVec.add_assoc, hc, BitVec.add_zero, Nat.add_sub_cancel]
    by_cases h2 : 128 ≤ i
    · have up : u.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 59) := by
        rw [hu, SymState.toState_pc]; dsimp only [cB2Sym.res]
        rw [pkIte_true (by dsimp only [E.eval]; rw [hc2]; exact decide_eq_true h2)]; dsimp only [E.eval]; exact bv_reloc_off _ _ _ _ rfl
      have r2 := symRun_reloc cGSym cGi (CodeAt.sub codeAt_SG_pack_sig 59 3 (by decide)) u up (by trivial)
      set t := cGSym.res.st.toState u _ with ht
      have tr : RegsPreserved [.x7, .x21, .x28] u t := regsPreserved_of_sym rfl u _
      refine ⟨t, _, by decide, r1.trans r2, ?_, (ur.pkWeaken (by decide)).pkComp (tr.pkWeaken (by decide)),
        fun a => (SymState.memEq_of_nil rfl u _ a).trans (um a), fun k hk => ?_⟩
      · rw [ht, SymState.toState_pc]; dsimp only [cGSym.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
      have hm := hM k hk
      refine ⟨?_, ?_, ?_⟩
      · rw [tr .x22 (by decide), ur .x22 (by decide), hm.1, mid_miss p (by omega)]
      · rw [tr .x23 (by decide), ur .x23 (by decide), hm.2.1, mid_miss p (by omega)]
      · rw [ht, SymState.toState_getReg]; dsimp only [cGSym.res, RegFile.get, E.eval, BinOp.eval]
        rw [ur .x21 (by decide), ur .x7 (by decide), ur .x9 (by decide), h7, h9, hsub 128 h2 _ (by decide), or_bit _ _ _ (by omega) _ hk, hm.2.2, mid_hit p i k 128 h2]
    · have up : u.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 55) := by
        rw [hu, SymState.toState_pc]; dsimp only [cB2Sym.res]
        rw [pkIte_false (by dsimp only [E.eval]; rw [hc2]; exact decide_eq_false h2)]; dsimp only [E.eval]; exact bv_reloc_off _ _ _ _ rfl
      have r2 := symRun_reloc cMSym cMi (CodeAt.sub codeAt_SG_pack_sig 55 4 (by decide)) u up (by trivial)
      set t := cMSym.res.st.toState u _ with ht
      have tr : RegsPreserved [.x7, .x23, .x28] u t := regsPreserved_of_sym rfl u _
      refine ⟨t, _, by decide, r1.trans r2, ?_, (ur.pkWeaken (by decide)).pkComp (tr.pkWeaken (by decide)),
        fun a => (SymState.memEq_of_nil rfl u _ a).trans (um a), fun k hk => ?_⟩
      · rw [ht, SymState.toState_pc]; dsimp only [cMSym.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
      have hm := hM k hk
      refine ⟨?_, ?_, ?_⟩
      · rw [tr .x22 (by decide), ur .x22 (by decide), hm.1, mid_miss p (by omega)]
      · rw [ht, SymState.toState_getReg]; dsimp only [cMSym.res, RegFile.get, E.eval, BinOp.eval]
        rw [ur .x23 (by decide), ur .x7 (by decide), ur .x9 (by decide), h7, h9, hsub 64 h _ (by decide), or_bit _ _ _ (by omega) _ hk, hm.2.1, mid_hit p i k 64 h]
      · rw [tr .x21 (by decide), ur .x21 (by decide), hm.2.2, mid_miss p (by omega)]
  · rw [if_neg h] at hpc
    have r2 := symRun_reloc cLSym cLi (CodeAt.sub codeAt_SG_pack_sig 50 3 (by decide)) s hpc (by trivial)
    set t := cLSym.res.st.toState s _ with ht
    have tr : RegsPreserved [.x7, .x22] s t := regsPreserved_of_sym rfl s _
    refine ⟨t, _, by decide, r2, ?_, tr.pkWeaken (by decide), SymState.memEq_of_nil rfl s _, fun k hk => ?_⟩
    · rw [ht, SymState.toState_pc]; dsimp only [cLSym.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
    have hm := hM k hk
    have hh := mid_hit p i k 0 (Nat.zero_le _)
    rw [Nat.zero_add, Nat.sub_zero] at hh
    refine ⟨?_, ?_, ?_⟩
    · rw [ht, SymState.toState_getReg]; dsimp only [cLSym.res, RegFile.get, E.eval, BinOp.eval]
      rw [h7, h9, or_bit _ _ _ (by omega) _ hk, hm.1, hh]
    · rw [tr .x23 (by decide), hm.2.1, mid_miss p (by omega)]
    · rw [tr .x21 (by decide), hm.2.2, mid_miss p (by omega)]

/-- State at the head of the loop over the 133 chain slots. -/
structure InvC (p : ParsedSig) (i : Nat) (s : MachineState) : Prop where
  pc : s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * (if i < 133 then 36 else 73))
  sig : SigInMem s p
  x8 : s.getReg .x8 = 0x50#64 + BitVec.ofNat 64 (15 * i)
  x9 : s.getReg .x9 = BitVec.ofNat 64 i
  x18 : s.getReg .x18 = 133#64
  x19 : s.getReg .x19 = ADDR_SMALL_DIGS
  x20 : s.getReg .x20 = BitVec.ofNat 64 (slotA i)
  mid : Mid s p i
  out : SigBytesAt s p (15 * i)
  d0 : Digs s p 0 9
  d1 : Digs s p 11 (11 + i)

theorem fr_of_buf {c : List Reg} {s t : MachineState} (h : RegsPreserved c s t) (hc : ∀ r ∈ c, r ∈ bodyClob) (hm : MemEqOutside [(0x50, 0xb38)] s t) : Fr s t :=
  ⟨h.pkWeaken hc, hm.pkWeaken (by decide)⟩

/-- A store of one digit. -/
theorem fr_of_dig {c : List Reg} {s t : MachineState} (h : RegsPreserved c s t) (hc : ∀ r ∈ c, r ∈ bodyClob) {k : Nat} (hk : k < 180)
    (hm : MemEqOutside [(0x1a00 + 8 * k, 0x1a00 + 8 * k + 8)] s t) : Fr s t :=
  ⟨h.pkWeaken hc, hm.pkWeaken fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact ⟨(0x1800, 0x1fa0), by decide, by dsimp only; omega, by dsimp only; omega⟩⟩

theorem memEq_of_dig {s t : MachineState} {a : Word} {k : Nat} (hk : k < 180) (ha : a = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * k))
    (h : ∀ x, x ≠ a → t.getMem x = s.getMem x) : MemEqOutside [(0x1a00 + 8 * k, 0x1a00 + 8 * k + 8)] s t := fun x hx => h x fun e => by
  have := hx _ (List.mem_singleton.2 rfl)
  rw [e, ha, digA hk] at this; dsimp only at this; omega

theorem dig_ptr (i c : Nat) (hi : i + c < 180) :
    ADDR_SMALL_DIGS + (BitVec.ofNat 64 i + BitVec.ofNat 64 c) <<< ((3#64 : Word).toNat % 64) = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (c + i)) := by
  rw [show (3#64 : Word).toNat % 64 = 3 from rfl, bv_ofNat_add, bv_shl_ofNat_eq _ 3 (by decide) (by omega), Nat.mul_comm (i + c), Nat.add_comm i c, show 2 ^ 3 = 8 from rfl]

private theorem chain_step (p : ParsedSig) : ∀ i < 133, ∀ s, InvC p i s → ∃ t k, k ≤ 95 ∧ Steps signImage s k k t ∧ InvC p (i + 1) t ∧ Fr s t := by
  intro i hi s h
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hpc := h.pc; rw [if_pos hi] at hpc
  have hnd := h.sig.chains i hi
  have hsl := slot_chain p hi
  obtain ⟨u, r1, up, ur, um, ub⟩ := ps_pair p 36 7 (by decide) rfl rfl rfl 0xc98ff0ef#32 0xc88ff0ef#32 0x1ff498#21 0x1ff488#21 rfl rfl (by decide) rfl rfl (by decide)
    (by decide) s hpc (15 * i) (by omega) (slotA i) (by unfold slotA; omega) (by unfold slotA; omega) (by unfold slotA; omega) h.x8 h.x20 h.out
    (fun k hk => by rw [enc_slot p (by omega) (by omega), hsl, hnd.1, lo0_bit _ hk])
    (fun k hk => by rw [Nat.add_assoc, enc_slot p (by omega) (by omega), hsl, hnd.2.1, lo1_bit _ (by omega)])
  have uF : Fr s u := fr_of_buf ur (by decide) um
  have und := (uF.sig h.sig).chains i hi
  have u20 := (ur .x20 (by decide)).trans h.x20
  have u9 := (ur .x9 (by decide)).trans h.x9
  have hN : ∀ o ≤ 16, (BitVec.ofNat 64 (slotA i) + BitVec.ofNat 64 o).toNat = 0x2000 + 32 * i + o := fun o ho => by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, slotA]; omega
  have r2 := symRun_reloc cB1Sym cB1i (CodeAt.sub codeAt_SG_pack_sig 44 6 (by decide)) u up
    (by dsimp only [Result.obligs, Oblig.all, cB1Sym.res, Oblig.holds, Addr.eval, E.eval]
        rw [u20]
        exact ⟨pkAcc (by rw [hN 16 (by omega)]; omega) (by rw [hN 16 (by omega)]; omega), pkAcc (by rw [hN 8 (by omega)]; omega) (by rw [hN 8 (by omega)]; omega)⟩)
  set v := cB1Sym.res.st.toState u _ with hv
  have vr : RegsPreserved [.x5, .x6, .x7, .x28] u v := regsPreserved_of_sym rfl u _
  have vm : ∀ a, v.getMem a = u.getMem a := SymState.memEq_of_nil rfl u _
  have v5 : v.getReg .x5 = nodeLo1 (p.chainLike i) := by
    rw [hv, SymState.toState_getReg]; dsimp only [cB1Sym.res, RegFile.get, E.eval, Addr.eval]; rw [u20]; exact und.2.1
  have v6 : v.getReg .x6 = BitVec.ofNat 64 (nodeHiBit (p.chainLike i)) := by
    rw [hv, SymState.toState_getReg]; dsimp only [cB1Sym.res, RegFile.get, E.eval, Addr.eval]; rw [u20]; exact und.2.2
  have v7 : v.getReg .x7 = BitVec.ofNat 64 (if (p.chainLike i).getLsbD 120 then 1 else 0) := by
    rw [hv, SymState.toState_getReg]; dsimp only [cB1Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]; rw [u20, und.2.1]; exact node_bit120_word _
  have vp : v.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * (if 64 ≤ i then 53 else 50)) := by
    have hc : CmpOp.eval .geu (u.getReg .x9) 64#64 = decide (64 ≤ i) := by
      dsimp only [CmpOp.eval]; rw [u9, bv_uge_eq, bv_ofNat_toNat_of_lt (show i < 2 ^ 64 by omega)]; rfl
    rw [hv, SymState.toState_pc]; dsimp only [cB1Sym.res]
    by_cases h6 : 64 ≤ i
    · rw [pkIte_true (by dsimp only [E.eval]; rw [hc]; exact decide_eq_true h6), if_pos h6]; dsimp only [E.eval]; exact bv_reloc_off _ _ _ _ rfl
    · rw [pkIte_false (by dsimp only [E.eval]; rw [hc]; exact decide_eq_false h6), if_neg h6]; dsimp only [E.eval]; exact bv_reloc_off _ _ _ _ rfl
  have vM : Mid v p i := fun k hk => by
    rw [vr .x21 (by decide), vr .x22 (by decide), vr .x23 (by decide), ur .x21 (by decide), ur .x22 (by decide), ur .x23 (by decide)]; exact h.mid k hk
  obtain ⟨w, k3, hk3, r3, wp, wr, wm, wM⟩ := mid_branch p i hi v vp ((vr .x9 (by decide)).trans u9) v7 vM
  have wF : Fr s w := (uF.trans (Fr.mk' vr (by decide) vm)).trans (Fr.mk' wr (by decide) wm)
  have wk : ∀ r, r ∉ callerClob → r ∉ [Reg.x5, .x6, .x7, .x28] → r ∉ [Reg.x7, .x21, .x22, .x23, .x28] → w.getReg r = s.getReg r :=
    fun r a b c => (wr r c).trans ((vr r b).trans (ur r a))
  have w9 := (wk .x9 (by decide) (by decide) (by decide)).trans h.x9
  have w19 := (wk .x19 (by decide) (by decide) (by decide)).trans h.x19
  have hp := dig_ptr i 11 (by omega)
  have r4 := symRun_reloc cTSym cTi (CodeAt.sub codeAt_SG_pack_sig 62 11 (by decide)) w wp
    (by dsimp only [Result.obligs, Oblig.all, cTSym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
        rw [w9, w19, hp, BitVec.add_zero]; exact pkAcc (by rw [digA (by omega)]; omega) (by rw [digA (by omega)]; omega))
  set t := cTSym.res.st.toState w _ with ht
  have tr : RegsPreserved [.x7, .x8, .x9, .x20, .x28] w t := regsPreserved_of_sym rfl w _
  have ha : (Addr.eval w { base := some (E.bin BinOp.add (E.reg Reg.x19) (E.bin BinOp.sll (E.bin BinOp.add (E.reg Reg.x9) (E.c 11#64)) (E.c 3#64))), off := 0#64 }) =
      ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (11 + i)) := by
    dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [w9, w19, hp, BitVec.add_zero]
  have tm : MemEqOutside [(0x1a00 + 8 * (11 + i), 0x1a00 + 8 * (11 + i) + 8)] w t := memEq_of_dig (by omega) rfl fun x hx => by
    rw [ht, SymState.toState_getMem]; dsimp only [cTSym.res]; rw [pkMem_cons_ne (by rw [ha]; exact hx)]; rfl
  have td : t.getMem (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (11 + i))) = BitVec.ofNat 64 ((smallDigits p).getD (11 + i) 0) := by
    rw [ht, SymState.toState_getMem]; dsimp only [cTSym.res]
    rw [pkMem_cons_eq ha.symm, dig_chain p (show i ≤ 132 by omega), ← node_hiDig_chain]
    dsimp only [E.eval, BinOp.eval]; rw [wr .x5 (by decide), wr .x6 (by decide), v5, v6]; rfl
  have tF : Fr s t := wF.trans (fr_of_dig tr (by decide) (by omega) tm)
  have sw : ∀ {a b}, b ≤ 180 → Digs s p a b → Digs w p a b := fun hb hd =>
    ((hd.keep hb um (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; left; dsimp only; omega)).memEq vm).memEq wm
  refine ⟨t, _, ?_, ((r1.trans r2).trans r3).trans r4, ?_, tF⟩
  · dsimp only [cB1Sym.res, cTSym.res]; omega
  refine ⟨?_, tF.sig h.sig, ?_, ?_, ?_, tF.x19.trans h.x19, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht, SymState.toState_pc]; dsimp only [cTSym.res]
    have hc : CmpOp.eval .ltu (w.getReg .x9 + 1#64) (w.getReg .x18) = decide (i + 1 < 133) := by
      dsimp only [CmpOp.eval]; rw [w9, wk .x18 (by decide) (by decide) (by decide), h.x18]
      exact (congrArg (BitVec.ult · _) (bv_ofNat_add i 1)).trans (ult_ofNat (by omega) (by omega))
    by_cases h6 : i + 1 < 133
    · rw [pkIte_true (by dsimp only [E.eval, BinOp.eval]; rw [hc]; exact decide_eq_true h6), if_pos h6]; dsimp only [E.eval]; exact bv_reloc_off _ _ _ _ rfl
    · rw [pkIte_false (by dsimp only [E.eval, BinOp.eval]; rw [hc]; exact decide_eq_false h6), if_neg h6]; dsimp only [E.eval]; exact bv_reloc_off _ _ _ _ rfl
  · rw [ht, SymState.toState_getReg]; dsimp only [cTSym.res, RegFile.get, E.eval, BinOp.eval]
    rw [wk .x8 (by decide) (by decide) (by decide), h.x8, BitVec.add_assoc]; exact congrArg (0x50#64 + ·) (bv_ofNat_add (15 * i) 15)
  · rw [ht, SymState.toState_getReg]; dsimp only [cTSym.res, RegFile.get, E.eval, BinOp.eval]; rw [w9]; exact bv_ofNat_add i 1
  · rw [tr .x18 (by decide), wk .x18 (by decide) (by decide) (by decide), h.x18]
  · rw [ht, SymState.toState_getReg]; dsimp only [cTSym.res, RegFile.get, E.eval, BinOp.eval]
    rw [wk .x20 (by decide) (by decide) (by decide), h.x20]; exact bv_ofNat_add (slotA i) 32
  · intro k hk; rw [tr .x21 (by decide), tr .x22 (by decide), tr .x23 (by decide)]; exact wM k hk
  · exact ((ub.memEq vm).memEq wm).of_memEqOutside (by omega) tm (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; left; dsimp only; omega)
  · exact (sw (by decide) h.d0).keep (by decide) tm (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; right; dsimp only; omega)
  · exact ((sw (by omega) h.d1).keep (by omega) tm (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; right; dsimp only; omega)).snoc td

/-- `CODE_pack_sig[29..72]`. -/
theorem ps_chains (p : ParsedSig) (s : MachineState) (hpc : s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 29)) (hs : SigInMem s p)
    (h19 : s.getReg .x19 = ADDR_SMALL_DIGS) (hd : Digs s p 0 9) :
    ∃ t k, k ≤ 12642 ∧ Steps signImage s k k t ∧ InvC p 133 t ∧ Fr s t := by
  have r1 := symRun_reloc cISym cIi (CodeAt.sub codeAt_SG_pack_sig 29 7 (by decide)) s hpc (by trivial)
  set u := cISym.res.st.toState s _ with hu
  have ur : RegsPreserved [.x8, .x9, .x18, .x20, .x21, .x22, .x23] s u := regsPreserved_of_sym rfl s _
  have um : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have uF : Fr s u := Fr.mk' ur (by decide) um
  obtain ⟨t, k, hk, st, hi, hf⟩ := loop_run (Inv := InvC p) 133 95 (chain_step p) u
    ⟨by rw [hu, SymState.toState_pc]; dsimp only [cISym.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl, uF.sig hs, rfl, rfl, rfl, uF.x19.trans h19, rfl,
     fun k _ => ⟨by simp [hu, cISym.res, RegFile.get, E.eval], by simp [hu, cISym.res, RegFile.get, E.eval], by simp [hu, cISym.res, RegFile.get, E.eval]⟩,
     fun k hk => absurd hk (by omega), hd.memEq um, fun k h1 h2 => absurd h1 (by omega)⟩
  exact ⟨t, _, by dsimp only [cISym.res]; omega, r1.trans st, hi, uF.trans hf⟩

end ShrincsGolfCandidate.S2795.Machine.PackSig
