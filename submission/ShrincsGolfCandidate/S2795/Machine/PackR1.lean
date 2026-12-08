import ShrincsGolfCandidate.S2795.Machine.PackR0

/-! # `pack_sig`: path nodes, remainders, salt and middle bits (`CODE_pack_sig[83..149]`) -/

namespace ShrincsGolfCandidate.S2795.Machine.PackSig

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.CodecBits ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.LeafByteSpecs
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

private def nI : List (BitVec 32) := (CODE_pack_sig.drop 83).take 2
private def nT : List (BitVec 32) := (CODE_pack_sig.drop 93).take 10
private def rI : List (BitVec 32) := (CODE_pack_sig.drop 103).take 4
private def rT : List (BitVec 32) := (CODE_pack_sig.drop 115).take 4
private def sI : List (BitVec 32) := (CODE_pack_sig.drop 119).take 2
private def sC : List (BitVec 32) := (CODE_pack_sig.drop 129).take 8
private def sD : List (BitVec 32) := (CODE_pack_sig.drop 138).take 3
private def sE : List (BitVec 32) := (CODE_pack_sig.drop 142).take 5
shrincs_block nISym := symRun {} nI 0x1000#64 10
shrincs_block nTSym := symRun {} nT 0x1000#64 20
shrincs_block rISym := symRun {} rI 0x1000#64 10
shrincs_block rTSym := symRun {} rT 0x1000#64 10
shrincs_block sISym := symRun {} sI 0x1000#64 10
shrincs_block sCSym := symRun {} sC 0x1000#64 10
shrincs_block sDSym := symRun {} sD 0x1000#64 10
shrincs_block sESym := symRun {} sE 0x1000#64 10
private theorem nIi : allPcIndep nI = true := rfl
private theorem nTi : allPcIndep nT = true := rfl
private theorem rIi : allPcIndep rI = true := rfl
private theorem rTi : allPcIndep rT = true := rfl
private theorem sIi : allPcIndep sI = true := rfl
private theorem sCi : allPcIndep sC = true := rfl
private theorem sDi : allPcIndep sD = true := rfl
private theorem sEi : allPcIndep sE = true := rfl

/-- The pointer after a `bltu s1, s2` at the end of a pass. -/
private theorem next_pc {x y : Word} {i N : Nat} (hx : x = BitVec.ofNat 64 i) (hy : y = BitVec.ofNat 64 N) (hi : i < 1000) (hN : N < 1000) :
    CmpOp.eval .ltu (x + 1#64) y = decide (i + 1 < N) := by
  dsimp only [CmpOp.eval]; rw [hx, hy]
  exact (congrArg (BitVec.ult · _) (bv_ofNat_add i 1)).trans (ult_ofNat (by omega) (by omega))

theorem Mid.keep {s t : MachineState} {p : ParsedSig} {i : Nat} {c : List Reg} (h : Mid s p i) (hr : RegsPreserved c s t) (h1 : .x21 ∉ c) (h2 : .x22 ∉ c)
    (h3 : .x23 ∉ c) : Mid t p i := fun k hk => by rw [hr _ h1, hr _ h2, hr _ h3]; exact h k hk

/-! ### Path nodes -/

structure InvN (p : ParsedSig) (i : Nat) (s : MachineState) : Prop where
  pc : s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * (if i < 36 then 85 else 103))
  sig : SigInMem s p
  x8 : s.getReg .x8 = 0x50#64 + BitVec.ofNat 64 (15 * (133 + i))
  x9 : s.getReg .x9 = BitVec.ofNat 64 i
  x18 : s.getReg .x18 = 36#64
  x19 : s.getReg .x19 = ADDR_SMALL_DIGS
  x20 : s.getReg .x20 = BitVec.ofNat 64 (mnodeA i)
  mid : Mid s p 133
  out : SigBytesAt s p (15 * (133 + i))
  d0 : Digs s p 0 9
  d1 : Digs s p 11 (144 + i)

private theorem node_step (p : ParsedSig) (hp : Encodable p) : ∀ i < 36, ∀ s, InvN p i s → ∃ t k, k ≤ 82 ∧ Steps signImage s k k t ∧ InvN p (i + 1) t ∧ Fr s t := by
  intro i hi s h
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hpc := h.pc; rw [if_pos hi] at hpc
  have hnd := h.sig.nodes i hi
  have hsl := slot_node p i
  obtain ⟨u, r1, up, ur, um, ub⟩ := ps_pair p 85 7 (by decide) rfl rfl rfl 0xbc0ff0ef#32 0xbb0ff0ef#32 0x1ff3c0#21 0x1ff3b0#21 rfl rfl (by decide) rfl rfl (by decide)
    (by decide) s hpc (15 * (133 + i)) (by omega) (mnodeA i) (by unfold mnodeA; omega) (by unfold mnodeA; omega) (by unfold mnodeA; omega) h.x8 h.x20 h.out
    (fun k hk => by rw [enc_slot p (by omega) (by omega), hsl, hnd.1, lo0_bit _ hk])
    (fun k hk => by rw [Nat.add_assoc, enc_slot p (by omega) (by omega), hsl, hnd.2.1, lo1_bit _ (by omega)])
  have uF : Fr s u := fr_of_buf ur (by decide) um
  have und := (uF.sig h.sig).nodes i hi
  have u20 := (ur .x20 (by decide)).trans h.x20
  have u9 := (ur .x9 (by decide)).trans h.x9
  have u19 := (ur .x19 (by decide)).trans h.x19
  have hN : (BitVec.ofNat 64 (mnodeA i) + 8#64).toNat = 0x30a0 + 32 * i + 8 := by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, mnodeA]; omega
  have hq := dig_ptr i 144 (by omega)
  have r4 := symRun_reloc nTSym nTi (CodeAt.sub codeAt_SG_pack_sig 93 10 (by decide)) u up
    (by dsimp only [Result.obligs, Oblig.all, nTSym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
        rw [u9, u19, u20, hq, BitVec.add_zero]
        exact ⟨pkAcc (by rw [digA (by omega)]; omega) (by rw [digA (by omega)]; omega), pkAcc (by rw [hN]; omega) (by rw [hN]; omega)⟩)
  set t := nTSym.res.st.toState u _ with ht
  have tr : RegsPreserved [.x5, .x6, .x8, .x9, .x20] u t := regsPreserved_of_sym rfl u _
  have ha : (Addr.eval u { base := some (E.bin BinOp.add (E.reg Reg.x19) (E.bin BinOp.sll (E.bin BinOp.add (E.reg Reg.x9) (E.c 144#64)) (E.c 3#64))), off := 0#64 }) =
      ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (144 + i)) := by
    dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [u9, u19, hq, BitVec.add_zero]
  have tm : MemEqOutside [(0x1a00 + 8 * (144 + i), 0x1a00 + 8 * (144 + i) + 8)] u t := memEq_of_dig (by omega) rfl fun x hx => by
    rw [ht, SymState.toState_getMem]; dsimp only [nTSym.res]; rw [pkMem_cons_ne (by rw [ha]; exact hx)]; rfl
  have hin : InMerkle (wireMerkleExtra i) (p.node i) := by
    have := hp.2.2.2.2.2 ⟨i, hi⟩; rw [← node_val p ⟨i, hi⟩] at this; exact this
  have td : t.getMem (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (144 + i))) = BitVec.ofNat 64 ((smallDigits p).getD (144 + i) 0) := by
    rw [ht, SymState.toState_getMem]; dsimp only [nTSym.res]
    rw [pkMem_cons_eq ha.symm, show (smallDigits p).getD (144 + i) 0 = _ from dig_node p hi, ← node_hiDig_merkle hin]
    dsimp only [E.eval, BinOp.eval]; rw [u20, und.2.1]; rfl
  have tF : Fr s t := uF.trans (fr_of_dig tr (by decide) (by omega) tm)
  have sw : ∀ {a b}, b ≤ 180 → Digs s p a b → Digs u p a b := fun hb hd =>
    hd.keep hb um (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; left; dsimp only; omega)
  refine ⟨t, _, ?_, r1.trans r4, ?_, tF⟩
  · dsimp only [nTSym.res]; omega
  refine ⟨?_, tF.sig h.sig, ?_, ?_, ?_, tF.x19.trans h.x19, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht, SymState.toState_pc]; dsimp only [nTSym.res]
    have hc := next_pc (N := 36) u9 ((ur .x18 (by decide)).trans h.x18) (by omega) (by omega)
    by_cases h6 : i + 1 < 36
    · rw [pkIte_true (by dsimp only [E.eval, BinOp.eval]; rw [hc]; exact decide_eq_true h6), if_pos h6]; dsimp only [E.eval]; exact bv_reloc_off _ _ _ _ rfl
    · rw [pkIte_false (by dsimp only [E.eval, BinOp.eval]; rw [hc]; exact decide_eq_false h6), if_neg h6]; dsimp only [E.eval]; exact bv_reloc_off _ _ _ _ rfl
  · rw [ht, SymState.toState_getReg]; dsimp only [nTSym.res, RegFile.get, E.eval, BinOp.eval]
    rw [ur .x8 (by decide), h.x8, BitVec.add_assoc]; exact congrArg (0x50#64 + ·) (bv_ofNat_add (15 * (133 + i)) 15)
  · rw [ht, SymState.toState_getReg]; dsimp only [nTSym.res, RegFile.get, E.eval, BinOp.eval]; rw [u9]; exact bv_ofNat_add i 1
  · rw [tr .x18 (by decide), ur .x18 (by decide), h.x18]
  · rw [ht, SymState.toState_getReg]; dsimp only [nTSym.res, RegFile.get, E.eval, BinOp.eval]
    rw [u20]; exact bv_ofNat_add (mnodeA i) 32
  · exact (h.mid.keep ur (by decide) (by decide) (by decide)).keep tr (by decide) (by decide) (by decide)
  · exact ub.of_memEqOutside (by omega) tm (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; left; dsimp only; omega)
  · exact (sw (by decide) h.d0).keep (by decide) tm (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; right; dsimp only; omega)
  · exact ((sw (by omega) h.d1).keep (by omega) tm (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; right; dsimp only; omega)).snoc td

theorem ps_nodes (p : ParsedSig) (hp : Encodable p) (s : MachineState) (h : InvC p 133 s) : ∃ t k, k ≤ 2954 ∧ Steps signImage s k k t ∧ InvN p 36 t ∧ Fr s t := by
  have r1 := symRun_reloc nISym nIi (CodeAt.sub codeAt_SG_pack_sig 83 2 (by decide)) s h.pc (by trivial)
  set u := nISym.res.st.toState s _ with hu
  have ur : RegsPreserved [.x9, .x18] s u := regsPreserved_of_sym rfl s _
  have um : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have uF : Fr s u := Fr.mk' ur (by decide) um
  obtain ⟨t, k, hk, st, hi, hf⟩ := loop_run (Inv := InvN p) 36 82 (node_step p hp) u
    ⟨by rw [hu, SymState.toState_pc]; dsimp only [nISym.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl, uF.sig h.sig, (ur .x8 (by decide)).trans h.x8, rfl, rfl,
     uF.x19.trans h.x19, (ur .x20 (by decide)).trans h.x20, h.mid.keep ur (by decide) (by decide) (by decide), h.out.memEq um, h.d0.memEq um, h.d1.memEq um⟩
  exact ⟨t, _, by dsimp only [nISym.res]; omega, r1.trans st, hi, uF.trans hf⟩

/-! ### Carried remainders -/

structure InvR (p : ParsedSig) (i : Nat) (s : MachineState) : Prop where
  pc : s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * (if i < 5 then 107 else 119))
  sig : SigInMem s p
  x8 : s.getReg .x8 = 0x50#64 + BitVec.ofNat 64 (2535 + 13 * i)
  x9 : s.getReg .x9 = BitVec.ofNat 64 i
  x18 : s.getReg .x18 = 5#64
  x19 : s.getReg .x19 = ADDR_SMALL_DIGS
  x20 : s.getReg .x20 = BitVec.ofNat 64 (0x1090 + 16 * i)
  mid : Mid s p 133
  out : SigBytesAt s p (2535 + 13 * i)
  d0 : Digs s p 0 9
  d1 : Digs s p 11 180

theorem ofNat_bit (x : Nat) {k : Nat} (h : k < 64) : (BitVec.ofNat 64 x).getLsbD k = x.testBit k := by
  rw [BitVec.getLsbD_ofNat, decide_eq_true h, Bool.true_and]

private theorem rem_step (p : ParsedSig) : ∀ i < 5, ∀ s, InvR p i s → ∃ t k, k ≤ 68 ∧ Steps signImage s k k t ∧ InvR p (i + 1) t ∧ Fr s t := by
  intro i hi s h
  have hpc := h.pc; rw [if_pos hi] at hpc
  have hnd := h.sig.carried i hi
  have hA : ADDR_CARRY + BitVec.ofNat 64 (16 * i) = BitVec.ofNat 64 (0x1090 + 16 * i) := bv_ofNat_add 0x1090 (16 * i)
  rw [hA] at hnd
  obtain ⟨u, r1, up, ur, um, ub⟩ := ps_pair p 107 5 (by decide) rfl rfl rfl 0xb68ff0ef#32 0xb58ff0ef#32 0x1ff368#21 0x1ff358#21 rfl rfl (by decide) rfl rfl (by decide)
    (by decide) s hpc (2535 + 13 * i) (by omega) (0x1090 + 16 * i) (by omega) (by omega) (by omega) h.x8 h.x20 h.out
    (fun k hk => by rw [enc_rem p hi (by omega), hnd.1, ofNat_bit _ hk])
    (fun k hk => by rw [Nat.add_assoc, enc_rem p hi (by omega), hnd.2, ofNat_bit _ (by omega), Nat.testBit_div_two_pow, Nat.add_comm])
  have uF : Fr s u := fr_of_buf ur (by decide) um
  have u9 := (ur .x9 (by decide)).trans h.x9
  have r4 := symRun_reloc rTSym rTi (CodeAt.sub codeAt_SG_pack_sig 115 4 (by decide)) u up (by trivial)
  set t := rTSym.res.st.toState u _ with ht
  have tr : RegsPreserved [.x8, .x9, .x20] u t := regsPreserved_of_sym rfl u _
  have tm : ∀ a, t.getMem a = u.getMem a := SymState.memEq_of_nil rfl u _
  have tF : Fr s t := uF.trans (Fr.mk' tr (by decide) tm)
  have sw : ∀ {a b}, b ≤ 180 → Digs s p a b → Digs t p a b := fun hb hd =>
    (hd.keep hb um (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; left; dsimp only; omega)).memEq tm
  refine ⟨t, _, ?_, r1.trans r4, ?_, tF⟩
  · dsimp only [rTSym.res]; omega
  refine ⟨?_, tF.sig h.sig, ?_, ?_, ?_, tF.x19.trans h.x19, ?_, ?_, ub.memEq tm, sw (by decide) h.d0, sw (by decide) h.d1⟩
  · rw [ht, SymState.toState_pc]; dsimp only [rTSym.res]
    have hc := next_pc (N := 5) u9 ((ur .x18 (by decide)).trans h.x18) (by omega) (by omega)
    by_cases h6 : i + 1 < 5
    · rw [pkIte_true (by dsimp only [E.eval, BinOp.eval]; rw [hc]; exact decide_eq_true h6), if_pos h6]; dsimp only [E.eval]; exact bv_reloc_off _ _ _ _ rfl
    · rw [pkIte_false (by dsimp only [E.eval, BinOp.eval]; rw [hc]; exact decide_eq_false h6), if_neg h6]; dsimp only [E.eval]; exact bv_reloc_off _ _ _ _ rfl
  · rw [ht, SymState.toState_getReg]; dsimp only [rTSym.res, RegFile.get, E.eval, BinOp.eval]
    rw [ur .x8 (by decide), h.x8, BitVec.add_assoc]; exact congrArg (0x50#64 + ·) (bv_ofNat_add (2535 + 13 * i) 13)
  · rw [ht, SymState.toState_getReg]; dsimp only [rTSym.res, RegFile.get, E.eval, BinOp.eval]; rw [u9]; exact bv_ofNat_add i 1
  · rw [tr .x18 (by decide), ur .x18 (by decide), h.x18]
  · rw [ht, SymState.toState_getReg]; dsimp only [rTSym.res, RegFile.get, E.eval, BinOp.eval]
    rw [ur .x20 (by decide), h.x20]; exact bv_ofNat_add (0x1090 + 16 * i) 16
  · exact (h.mid.keep ur (by decide) (by decide) (by decide)).keep tr (by decide) (by decide) (by decide)

theorem ps_rems (p : ParsedSig) (s : MachineState) (h : InvN p 36 s) : ∃ t k, k ≤ 344 ∧ Steps signImage s k k t ∧ InvR p 5 t ∧ Fr s t := by
  have r1 := symRun_reloc rISym rIi (CodeAt.sub codeAt_SG_pack_sig 103 4 (by decide)) s h.pc (by trivial)
  set u := rISym.res.st.toState s _ with hu
  have ur : RegsPreserved [.x9, .x18, .x20] s u := regsPreserved_of_sym rfl s _
  have um : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have uF : Fr s u := Fr.mk' ur (by decide) um
  obtain ⟨t, k, hk, st, hi, hf⟩ := loop_run (Inv := InvR p) 5 68 (rem_step p) u
    ⟨by rw [hu, SymState.toState_pc]; dsimp only [rISym.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl, uF.sig h.sig, (ur .x8 (by decide)).trans h.x8, rfl, rfl,
     uF.x19.trans h.x19, rfl, h.mid.keep ur (by decide) (by decide) (by decide), h.out.memEq um, h.d0.memEq um, h.d1.memEq um⟩
  exact ⟨t, _, by dsimp only [rISym.res]; omega, r1.trans st, hi, uF.trans hf⟩

/-! ### Salt, middle bits, zeroed limbs -/

theorem enc_saltbit (p : ParsedSig) {k : Nat} (hk : k < 88) : (encodeSig p).getLsbD (8 * 2600 + k) = p.r.getLsbD k := by
  obtain ⟨o1, o2, o3, o4, -, -⟩ := offs
  rw [bits_encode p (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), show 8 * 2600 + k - OFF_SALT = k by omega]
theorem enc_midbit (p : ParsedSig) {k : Nat} (hk : k < 128) : (encodeSig p).getLsbD (8 * 2611 + k) = (p.chainLike k).getLsbD 120 := by
  rw [← enc_mid p hk, offs.2.2.1]

/-- Digit 9: five middle bits. -/
theorem mid_digit {s : MachineState} {p : ParsedSig} (h : Mid s p 133) : s.getReg .x21 = BitVec.ofNat 64 ((smallDigits p).getD 9 0) := by
  have e : (smallDigits p).getD 9 0 = five (fun k => (p.chainLike (128 + k)).getLsbD 120) := by rw [dig_head p (by decide)]; rfl
  obtain ⟨h1, h2⟩ := five_spec fun k => (p.chainLike (128 + k)).getLsbD 120
  rw [e]; apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [(h k hk).2.2, ofNat_bit _ hk]
  by_cases h5 : k < 5
  · rw [h2 k h5]; simp [show 128 + k < 133 by omega]
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega)))]; simp [show ¬ 128 + k < 133 by omega]

/-- Digit 10: eight salt bits. -/
theorem salt_digit (p : ParsedSig) : ((p.r.extractLsb' 64 32).setWidth 64 : Word) >>> 24 &&& 255#64 = BitVec.ofNat 64 ((smallDigits p).getD 10 0) := by
  have e : (smallDigits p).getD 10 0 = p.r.toNat / 2 ^ 88 := by rw [dig_head p (by decide)]; rfl
  have hr : p.r.toNat < 2 ^ 96 := p.r.isLt
  rw [e]; apply BitVec.eq_of_toNat_eq
  rw [show (255#64 : Word) = BitVec.ofNat 64 (2 ^ 8 - 1) from rfl, bv_and_mask_toNat _ 8 (by decide), BitVec.toNat_ushiftRight, BitVec.toNat_setWidth,
    BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  omega

/-- State before the mixed-radix number is computed. -/
structure Ready (p : ParsedSig) (s : MachineState) : Prop where
  pc : s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 150)
  x8 : s.getReg .x8 = 0x50#64 + BitVec.ofNat 64 2627
  x19 : s.getReg .x19 = ADDR_SMALL_DIGS
  out : SigBytesAt s p 2627
  digs : SmallDigsAt s p
  limbs : LimbsAt s (List.replicate 44 0)

theorem ps_salt (p : ParsedSig) (s : MachineState) (h : InvR p 5 s) : ∃ t k, k ≤ 280 ∧ Steps signImage s k k t ∧ Ready p t ∧ Fr s t := by
  have r1 := symRun_reloc sISym sIi (CodeAt.sub codeAt_SG_pack_sig 119 2 (by decide)) s h.pc (by trivial)
  set u := sISym.res.st.toState s _ with hu
  have ur : RegsPreserved [.x20] s u := regsPreserved_of_sym rfl s _
  have um : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have uF : Fr s u := Fr.mk' ur (by decide) um
  have us := uF.sig h.sig
  obtain ⟨v, r2, vp, vr, vm, vb⟩ := ps_pair p 121 3 (by decide) rfl rfl rfl 0xb30ff0ef#32 0xb20ff0ef#32 0x1ff330#21 0x1ff320#21 rfl rfl (by decide) rfl rfl (by decide)
    (by decide) u (by rw [hu, SymState.toState_pc]; dsimp only [sISym.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl) 2600 (by omega) 0x1060 (by omega) (by omega) (by omega)
    ((ur .x8 (by decide)).trans h.x8) rfl (h.out.memEq um)
    (fun k hk => by rw [enc_saltbit p (by omega), show u.getMem (BitVec.ofNat 64 0x1060) = _ from us.r0, BitVec.getLsbD_extractLsb', decide_eq_true hk, Bool.true_and, Nat.zero_add])
    (fun k hk => by
      rw [Nat.add_assoc, enc_saltbit p (by omega), show u.getMem (BitVec.ofNat 64 0x1060 + 8#64) = _ from us.r1, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
        decide_eq_true (show k < 64 by omega), decide_eq_true (show k < 32 by omega), Bool.true_and, Bool.true_and])
  have vF : Fr s v := uF.trans (fr_of_buf vr (by decide) vm)
  have v20 : v.getReg .x20 = ADDR_R97 := vr .x20 (by decide)
  have v19 := vF.x19.trans h.x19
  have vM := (h.mid.keep ur (by decide) (by decide) (by decide)).keep vr (by decide) (by decide) (by decide)
  have r3 := symRun_reloc sCSym sCi (CodeAt.sub codeAt_SG_pack_sig 129 8 (by decide)) v vp
    (by dsimp only [Result.obligs, Oblig.all, sCSym.res, Oblig.holds, Addr.eval, E.eval]; rw [v20, v19]; decide)
  set w := sCSym.res.st.toState v _ with hw
  have wr : RegsPreserved [.x5, .x10, .x11, .x12] v w := regsPreserved_of_sym rfl v _
  have e9 : Addr.eval v { base := some (E.reg Reg.x19), off := 72#64 } = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * 9) := by dsimp only [Addr.eval, E.eval]; rw [v19]
  have e10 : Addr.eval v { base := some (E.reg Reg.x19), off := 80#64 } = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * 10) := by dsimp only [Addr.eval, E.eval]; rw [v19]
  have wm : MemEqOutside [(0x1a48, 0x1a58)] v w := fun x hx => by
    have hx := hx _ (List.mem_singleton.2 rfl); dsimp only at hx
    rw [hw, SymState.toState_getMem]; dsimp only [sCSym.res]
    rw [pkMem_cons_ne, pkMem_cons_ne]; · rfl
    · rw [e10]; intro e; rw [e, digA (by decide)] at hx; omega
    · rw [e9]; intro e; rw [e, digA (by decide)] at hx; omega
  have w9 : w.getMem (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * 9)) = BitVec.ofNat 64 ((smallDigits p).getD 9 0) := by
    rw [hw, SymState.toState_getMem]; dsimp only [sCSym.res]; rw [pkMem_cons_eq e9.symm]; exact mid_digit vM
  have w10 : w.getMem (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * 10)) = BitVec.ofNat 64 ((smallDigits p).getD 10 0) := by
    rw [hw, SymState.toState_getMem]; dsimp only [sCSym.res]; rw [pkMem_cons_ne (by rw [e9]; decide), pkMem_cons_eq e10.symm, ← salt_digit]
    dsimp only [E.eval, BinOp.eval]; rw [v20, show v.getMem (ADDR_R97 + 8#64) = _ from (vF.sig h.sig).r1]; rfl
  have wF : Fr s w := vF.trans ⟨wr.pkWeaken (by decide), wm.pkWeaken (by decide)⟩
  have wM := vM.keep wr (by decide) (by decide) (by decide)
  have w8 : v.getReg .x8 = 0x50#64 + BitVec.ofNat 64 2600 := (vr .x8 (by decide)).trans ((ur .x8 (by decide)).trans h.x8)
  obtain ⟨x, r4, xp, xr, xm, xb⟩ := ps_store p 137 0xafcff0ef#32 0x1ff2fc#21 rfl rfl (by decide) w
    (by rw [hw, SymState.toState_pc]; dsimp only [sCSym.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl) 2611 8 (w.getReg .x22) (by decide) (by decide) (by decide)
    (by rw [hw, SymState.toState_getReg]; dsimp only [sCSym.res, RegFile.get, E.eval, BinOp.eval]; rw [w8]; rfl) rfl rfl
    (vb.of_memEqOutside (by decide) wm (by decide))
    (fun k hk => by rw [enc_midbit p (by omega), (wM k (by omega)).1, decide_eq_true (by omega), Bool.true_and])
  have xF : Fr s x := wF.trans (fr_of_buf xr (by decide) xm)
  have xM := wM.keep xr (by decide) (by decide) (by decide)
  have x8 := (xr .x8 (by decide)).trans ((wr .x8 (by decide)).trans w8)
  have r5 := symRun_reloc sDSym sDi (CodeAt.sub codeAt_SG_pack_sig 138 3 (by decide)) x xp (by trivial)
  set y := sDSym.res.st.toState x _ with hy
  have yr : RegsPreserved [.x10, .x11, .x12] x y := regsPreserved_of_sym rfl x _
  have ym : ∀ a, y.getMem a = x.getMem a := SymState.memEq_of_nil rfl x _
  have yM := xM.keep yr (by decide) (by decide) (by decide)
  obtain ⟨z, r6, zp, zr, zm, zb⟩ := ps_store p 141 0xaecff0ef#32 0x1ff2ec#21 rfl rfl (by decide) y
    (by rw [hy, SymState.toState_pc]; dsimp only [sDSym.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl) 2619 8 (y.getReg .x23) (by decide) (by decide) (by decide)
    (by rw [hy, SymState.toState_getReg]; dsimp only [sDSym.res, RegFile.get, E.eval, BinOp.eval]; rw [x8]; rfl) rfl rfl (xb.memEq ym)
    (fun k hk => by rw [show 8 * 2619 + k = 8 * 2611 + (64 + k) by omega, enc_midbit p (by omega), (yM k (by omega)).2.1, decide_eq_true (by omega), Bool.true_and])
  have zF : Fr s z := (xF.trans (Fr.mk' yr (by decide) ym)).trans (fr_of_buf zr (by decide) zm)
  have r7 := symRun_reloc sESym sEi (CodeAt.sub codeAt_SG_pack_sig 142 5 (by decide)) z zp (by trivial)
  set a := sESym.res.st.toState z _ with ha
  have ar : RegsPreserved [.x5, .x6, .x8] z a := regsPreserved_of_sym rfl z _
  have am : ∀ b, a.getMem b = z.getMem b := SymState.memEq_of_nil rfl z _
  have a8 : a.getReg .x8 = 0x50#64 + BitVec.ofNat 64 2627 := by
    rw [ha, SymState.toState_getReg]; dsimp only [sESym.res, RegFile.get, E.eval, BinOp.eval]
    rw [zr .x8 (by decide), yr .x8 (by decide), x8]; rfl
  obtain ⟨t, r8, tp, tr, tz, tm⟩ := zeroLoop_spec (CodeAt.sub codeAt_SG_pack_sig 147 3 (by decide)) 0x1800 0x1960 (by decide) (by decide) (by decide) (by decide) 43 0x1800
    (by decide) le_rfl (by decide) a (by rw [ha, SymState.toState_pc]; dsimp only [sESym.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl) rfl rfl
  have hwt : MemEqOutside [(0x50, 0xb38), (0x1800, 0x1960)] w t := fun b hb => by
    have h1 := hb _ (List.mem_cons_self ..)
    have h2 := hb (0x1800, 0x1960) (by simp)
    rw [tm b (by simpa using h2), am, zm b (by simpa using h1), ym, xm b (by simpa using h1)]
  refine ⟨t, _, ?_, ((((((r1.trans r2).trans r3).trans r4).trans r5).trans r6).trans r7).trans r8, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · dsimp only [sISym.res, sCSym.res, sDSym.res, sESym.res]; omega
  · rw [tp]; rfl
  · rw [tr .x8 (by decide), a8]
  · rw [tr .x19 (by decide), ar .x19 (by decide), zF.x19, h.x19]
  · exact (zb.memEq am).of_memEqOutside (by decide) tm (by decide)
  · have hd : ∀ {i j}, j ≤ 180 → (j ≤ 9 ∨ 11 ≤ i) → Digs s p i j → Digs w p i j := fun hj h9 hd =>
      ((hd.memEq um).keep hj vm (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; left; dsimp only; omega)).keep hj wm
        (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; dsimp only; omega)
    have d0 := (hd (by decide) (by decide) h.d0).snoc w9 |>.snoc w10
    have d1 := hd (by decide) (by decide) h.d1
    have dw : Digs w p 0 180 := fun k _ hk => by
      by_cases h11 : k < 11
      · exact d0 k (by omega) h11
      · exact d1 k (by omega) hk
    intro k hk
    exact dw.keep le_rfl hwt (by decide) k (by omega) hk
  · refine ⟨rfl, ?_, fun i hi => ?_⟩
    · intro l hl; rw [List.eq_of_mem_replicate hl]; decide
    · have e : ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i) = BitVec.ofNat 64 (0x1800 + 8 * i) := bv_ofNat_add 0x1800 (8 * i)
      rw [e, tz _ (by omega) (by omega) (by omega), List.getD_replicate _ hi]
  · exact (zF.trans (Fr.mk' ar (by decide) am)).trans ⟨tr.pkWeaken (by decide), tm.pkWeaken (by decide)⟩

end ShrincsGolfCandidate.S2795.Machine.PackSig
