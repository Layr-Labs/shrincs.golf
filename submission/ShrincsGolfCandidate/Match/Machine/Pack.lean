import ShrincsGolfCandidate.Match.Machine.PackBody

/-! # `pack_sig`: bit string, remainders, salt, limbs to bytes, prologue and return (`CODE_pack_sig[137..244]`) -/

namespace ShrincsGolfCandidate.S2769.Machine.PackP

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bind2
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.LeafByteSpecs
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

open ShrincsGolfCandidate.S2769.Machine.PathP (sh_lt)

/-! ### Bits of the encoding -/

theorem ofNat_bit (x : Nat) {k : Nat} (h : k < 64) : (BitVec.ofNat 64 x).getLsbD k = x.testBit k := by
  rw [BitVec.getLsbD_ofNat, decide_eq_true h, Bool.true_and]
theorem enc_rem (p : ParsedSig) {c k : Nat} (hc : c < 4) (hk : k < 104) : (encodeSig p).getLsbD (8 * (2513 + 13 * c) + k) = (p.carried c).testBit k := by
  obtain ⟨o1, o2, o3, o4, -⟩ := offs
  rw [bits_encode p (by omega)]
  split_ifs <;> try omega
  rw [show (8 * (2513 + 13 * c) + k - OFF_CARRY) / 104 = c by omega,
    show (8 * (2513 + 13 * c) + k - OFF_CARRY) % 104 = k by omega]
theorem enc_topbit (p : ParsedSig) {k : Nat} (hk : k < 80) : (encodeSig p).getLsbD (8 * 2565 + k) = p.authTopRem.testBit k := by
  obtain ⟨o1, o2, o3, o4, o5, -⟩ := offs
  rw [bits_encode p (by omega)]
  split_ifs <;> try omega
  rw [show 8 * 2565 + k - OFF_TOP = k by omega]
theorem enc_saltbit (p : ParsedSig) {k : Nat} (hk : k < 88) : (encodeSig p).getLsbD (8 * 2575 + k) = p.r.getLsbD k := by
  obtain ⟨o1, o2, o3, o4, o5, o6, -⟩ := offs
  rw [bits_encode p (by omega)]
  split_ifs <;> try omega
  rw [show 8 * 2575 + k - OFF_SALT = k by omega]
theorem enc_midbit (p : ParsedSig) {k : Nat} (hk : k < 128) : (encodeSig p).getLsbD (8 * 2586 + k) = (p.chainLike k).getLsbD 120 := by
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, -⟩ := offs
  rw [bits_encode p (by omega)]
  split_ifs <;> try omega
  rw [show 8 * 2586 + k - OFF_MID = k by omega]

/-- Three instructions that set `a0`, `a1`, `a2`, then the call of `store_le_bytes`. Only the first `m'` bytes count. -/
theorem store3' (p : ParsedSig) {idx fuel : Nat} {r : Result} (hrun : symRun {} (cut idx 3) (PK idx) fuel = some r) (hlen : idx + 3 ≤ 229) (w : BitVec 32) (imm : BitVec 21)
    (hw : CODE_pack_sig[idx + 3]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x1 imm)))
    (htgt : SG_PC_pack_sig + BitVec.ofNat 64 (4 * (idx + 3)) + signExtend21 imm = SG_PC_store_le_bytes)
    (s : MachineState) (hpc : s.pc = PK idx) (ho : r.obligs s) (hst : r.steps = 3 ∧ r.cycles = 3) (hp : (r.toState s).pc = PK (idx + 3))
    (hrg : regFilePreserved [.x10, .x11, .x12] r.st.regs = true) (hm0 : ∀ a, (r.toState s).getMem a = s.getMem a) (n m m' : Nat) (hm' : m' ≤ m) (val : Word)
    (h10 : (r.toState s).getReg .x10 = 0x50#64 + BitVec.ofNat 64 n) (h11 : (r.toState s).getReg .x11 = val) (h12 : (r.toState s).getReg .x12 = BitVec.ofNat 64 m)
    (hm1 : 1 ≤ m) (hm8 : m ≤ 8) (hn : n + m ≤ 2761) (hsig : SigBytesAt s p n) (hbits : ∀ k < 8 * m', (encodeSig p).getLsbD (8 * n + k) = val.getLsbD k) :
    ∃ t, Steps signImage s (6 + 4 * m) (6 + 4 * m) t ∧ t.pc = PK (idx + 4) ∧ RegsPreserved callerClob s t ∧ MemEqOutside [(0x50, 0xb28)] s t ∧ SigBytesAt t p (n + m') := by
  have r1 := blk hrun hlen s hpc ho
  have g1 : RegsPreserved [.x10, .x11, .x12] s (r.toState s) := SymState.regsPreserved hrg s _
  obtain ⟨t, r2, p2, g2, m2, b2⟩ := ps_store' p (idx + 3) w imm hw hdec htgt _ hp n m m' hm' val hm1 hm8 hn h10 h11 h12 (hsig.memEq hm0) hbits
  exact ⟨t, Steps.of_eq (r1.trans r2) (by omega) (by omega), p2, (g1.pcWeaken (by decide)).pcComp g2, fun a ha => (m2 a ha).trans (hm0 a), b2⟩

theorem store3 (p : ParsedSig) {idx fuel : Nat} {r : Result} (hrun : symRun {} (cut idx 3) (PK idx) fuel = some r) (hlen : idx + 3 ≤ 229) (w : BitVec 32) (imm : BitVec 21)
    (hw : CODE_pack_sig[idx + 3]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x1 imm)))
    (htgt : SG_PC_pack_sig + BitVec.ofNat 64 (4 * (idx + 3)) + signExtend21 imm = SG_PC_store_le_bytes)
    (s : MachineState) (hpc : s.pc = PK idx) (ho : r.obligs s) (hst : r.steps = 3 ∧ r.cycles = 3) (hp : (r.toState s).pc = PK (idx + 3))
    (hrg : regFilePreserved [.x10, .x11, .x12] r.st.regs = true) (hm0 : ∀ a, (r.toState s).getMem a = s.getMem a) (n m : Nat) (val : Word)
    (h10 : (r.toState s).getReg .x10 = 0x50#64 + BitVec.ofNat 64 n) (h11 : (r.toState s).getReg .x11 = val) (h12 : (r.toState s).getReg .x12 = BitVec.ofNat 64 m)
    (hm1 : 1 ≤ m) (hm8 : m ≤ 8) (hn : n + m ≤ 2761) (hsig : SigBytesAt s p n) (hbits : ∀ k < 8 * m, (encodeSig p).getLsbD (8 * n + k) = val.getLsbD k) :
    ∃ t, Steps signImage s (6 + 4 * m) (6 + 4 * m) t ∧ t.pc = PK (idx + 4) ∧ RegsPreserved callerClob s t ∧ MemEqOutside [(0x50, 0xb28)] s t ∧ SigBytesAt t p (n + m) :=
  store3' p hrun hlen w imm hw hdec htgt s hpc ho hst hp hrg hm0 n m m le_rfl val h10 h11 h12 hm1 hm8 hn hsig hbits

shrincs_block ptSym := symRun {} (CODE_pack_tail.take 11) SG_PC_pack_tail 60
shrincs_block b125 := symRun {} (cut 125 2) (PK 125) 60
shrincs_block b127 := symRun {} (cut 127 3) (PK 127) 60
shrincs_block b131 := symRun {} (cut 131 3) (PK 131) 60
shrincs_block b134 := symRun {} (cut 134 3) (PK 134) 60
shrincs_block b145 := symRun {} (cut 145 4) (PK 145) 60
shrincs_block b149 := symRun {} (cut 149 3) (PK 149) 60
shrincs_block b153 := symRun {} (cut 153 3) (PK 153) 60
shrincs_block b157 := symRun {} (cut 157 4) (PK 157) 60
shrincs_block b161 := symRun {} (cut 161 3) (PK 161) 60
shrincs_block b165 := symRun {} (cut 165 3) (PK 165) 60
shrincs_block b169 := symRun {} (cut 169 3) (PK 169) 60
shrincs_block b173 := symRun {} (cut 173 3) (PK 173) 60
shrincs_block b177 := symRun {} (cut 177 5) (PK 177) 60

theorem Mid.keep {s t : MachineState} {p : ParsedSig} {i : Nat} {c : List Reg} (h : Mid s p i) (hr : RegsPreserved c s t) (h1 : .x21 ∉ c) (h2 : .x22 ∉ c)
    (h3 : .x23 ∉ c) : Mid t p i := fun k hk => by rw [hr _ h1, hr _ h2, hr _ h3]; exact h k hk
theorem Digs.buf {s t : MachineState} {p : ParsedSig} {a b : Nat} (h : Digs s p a b) (hb : b ≤ 185) (hm : MemEqOutside [(0x50, 0xb28)] s t) : Digs t p a b :=
  h.keep hb hm (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; left; dsimp only; omega)

/-! ### The bit string to bytes -/

/-- The last of the 65 stores writes two bytes behind the stream; the first remainder replaces them. -/
structure InvB (p : ParsedSig) (i : Nat) (s : MachineState) : Prop where
  pc : s.pc = PK (if i < 65 then 127 else 134)
  sig : PkIn s p
  x8 : s.getReg .x8 = 0x50#64 + BitVec.ofNat 64 (1993 + 8 * i)
  x18 : s.getReg .x18 = 0x3808#64
  x19 : s.getReg .x19 = ADDR_SMALL_DIGS
  x20 : s.getReg .x20 = BitVec.ofNat 64 (0x3600 + 8 * i)
  mid : Mid s p 133
  out : SigBytesAt s p (min (1995 + 8 * i) 2513)
  d0 : Digs s p 0 15
  d1 : Digs s p 16 185
  wds : ∀ i < 65, ∀ k < 64, 64 * i + k < 4144 → (encodeSig p).getLsbD (15960 + (64 * i + k)) = (s.getMem (BitVec.ofNat 64 (0x3600 + 8 * i))).getLsbD k

theorem wds_keep {s t : MachineState} (hm : MemEqOutside [(0x50, 0xb28)] s t) {i : Nat} (hi : i ≤ 64) :
    t.getMem (BitVec.ofNat 64 (0x3600 + 8 * i)) = s.getMem (BitVec.ofNat 64 (0x3600 + 8 * i)) :=
  hm _ fun r hr => by simp only [List.mem_singleton] at hr; subst hr; right; rw [strA (by omega)]; dsimp only; omega

theorem bits_start {p : ParsedSig} {nds : List Node} {q : HTPos} (hstr : p.stream = streamOf q nds) (s : MachineState)
    (h : InvS p nds q (shallow 1 q.lf1.val) (shallow 3 q.lf3.val) 36 s) (hgp : s.getReg .x3 = 0x1000#64) : ∃ t, Steps signImage s 15 15 t ∧ InvB p 0 t ∧ Fr s t := by
  have ha := sh_lt 1 q.lf1.val
  have hb := sh_lt 3 q.lf3.val
  rw [streamOf_eq] at hstr
  have hS := h.str
  have hN := strN_lt ha hb nds 36 le_rfl
  rw [(offs_ok _ ha _ hb).2] at hS hN
  generalize shallow 1 q.lf1.val = a at *
  generalize shallow 3 q.lf3.val = b at *
  generalize strN a b nds 36 = N at *
  have e64 : (0x3600#64 : Word) + 512#64 = BitVec.ofNat 64 (0x3600 + 8 * 64) := by decide
  obtain ⟨u, st1, up, ur, um, ura⟩ := pk_call codeAt_SG_pack_sig 124 (jw 124) (ji 124 SG_PC_pack_tail) SG_PC_pack_tail rfl rfl (by decide) s h.pc
  have u10 : u.getReg .x10 = 0x3600#64 := (ur .x10 (by decide)).trans h.x10
  have u8 : u.getReg .x8 = 0x50#64 + BitVec.ofNat 64 1995 := (ur .x8 (by decide)).trans h.x8
  have u3 : u.getReg .x3 = 0x1000#64 := (ur .x3 (by decide)).trans hgp
  have hpt : CodeAt signImage SG_PC_pack_tail (CODE_pack_tail.take 11) := by
    have h' := CodeAt.sub codeAt_SG_pack_tail 0 11 (by decide)
    rwa [show SG_PC_pack_tail + BitVec.ofNat 64 (4 * 0) = SG_PC_pack_tail from BitVec.add_zero _] at h'
  have st2 := symRun_sound ptSym hpt u up (by simp only [Result.obligs, ptSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, u10, u3]; decide)
  set v := ptSym.res.toState u with hv
  have vr : RegsPreserved [.x5, .x6, .x7, .x8] u v := SymState.regsPreserved (by decide) u _
  have vp : v.pc = SG_PC_pack_tail + BitVec.ofNat 64 (4 * 11) := rfl
  have st3 := Steps.of_ret codeAt_SG_pack_tail 11 rfl v vp
  set w := v.setPC (v.getReg .x1 &&& ~~~1#64) with hw
  have wp : w.pc = PK 125 := by dsimp only [w, MachineState.setPC]; rw [vr .x1 (by decide), ura]
  have st4 := blk b125 (by decide) w wp (by simp [Result.obligs, b125.res, Oblig.all])
  set t := b125.res.toState w with ht
  have tr4 : RegsPreserved [.x18, .x20] w t := SymState.regsPreserved (by decide) w _
  have tm4 : ∀ x, t.getMem x = w.getMem x := fun _ => rfl
  have tr : RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x18, .x20] s t := fun r hr => by
    rw [tr4 r (by revert hr; cases r <;> decide), hw, MachineState.getReg_setPC,
      vr r (by revert hr; cases r <;> decide), ur r (by revert hr; cases r <;> decide)]
  have tm' : ∀ x, x ≠ BitVec.ofNat 64 (0x3600 + 8 * 64) → t.getMem x = s.getMem x := fun x hx => by
    rw [tm4, hw, MachineState.getMem_setPC, hv, Result.toState_getMem]; dsimp only [ptSym.res]
    rw [pkMem_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [u10, e64]; exact hx)]; exact um x
  have t64 : t.getMem (BitVec.ofNat 64 (0x3600 + 8 * 64)) =
      PathP.wd N (64 * 64) ||| (((s.getReg .x21 &&& 31#64) ||| (((s.getMem (ADDR_R97 + 8#64) >>> 24) &&& 1#64) <<< 5)) <<< 42) := by
    rw [tm4, hw, MachineState.getMem_setPC, hv, Result.toState_getMem]; dsimp only [ptSym.res]
    rw [pkMem_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [u10, e64])]
    dsimp only [E.eval, BinOp.eval, Addr.eval]
    rw [u10, u3, e64, ur .x21 (by decide)]
    simp only [um]
    rw [hS 64 (by decide)]; rfl
  have tm : MemEqOutside [(0x3600, 0x3810)] s t := fun x hx => tm' x (by
    have hx := hx _ (List.mem_singleton.2 rfl); dsimp only at hx
    rintro rfl; rw [strA (by omega)] at hx; omega)
  have tF : Fr s t := ⟨tr.pcWeaken (by decide), tm.pcWeaken (by decide)⟩
  have sw : ∀ {c d}, d ≤ 185 → Digs s p c d → Digs t p c d := fun hb hd =>
    hd.keep hb tm (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; right; dsimp only; omega)
  refine ⟨_, Steps.of_eq (((st1.trans st2).trans st3).trans st4) rfl rfl,
    ⟨rfl, tF.sig h.sig, ?_, ?_, tF.x19.trans h.x19, ?_, h.mid.keep tr (by decide) (by decide) (by decide),
    h.out.of_memEqOutside (by decide) tm (by decide), sw (by decide) h.d0, sw (by decide) h.d1, fun i hi k hk hik => ?_⟩, tF⟩
  · rw [tr4 .x8 (by decide), hw, MachineState.getReg_setPC, hv, Result.toState_getReg]
    dsimp only [ptSym.res, RegFile.get, E.eval, BinOp.eval]; rw [u8]; rfl
  · rw [ht, Result.toState_getReg]; dsimp only [b125.res, RegFile.get, E.eval, BinOp.eval]
    rw [hw, MachineState.getReg_setPC, vr .x10 (by decide), u10]; rfl
  · rw [ht, Result.toState_getReg]; dsimp only [b125.res, RegFile.get, E.eval, BinOp.eval]
    rw [hw, MachineState.getReg_setPC, vr .x10 (by decide), u10]
  · have str : 64 * i + k < 4138 → (encodeSig p).getLsbD (15960 + (64 * i + k)) = N.testBit (64 * i + k) := fun h1 => by
      rw [enc_str p h1, hstr, BitVec.getLsbD_ofNat, decide_eq_true (show 64 * i + k < STREAM_BITS from h1), Bool.true_and]
    by_cases h6 : i = 64
    · subst h6
      rw [t64, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, PathP.wd_bit, decide_eq_true hk, Bool.true_and, Bool.true_and]
      by_cases h1 : k < 42
      · rw [str (by omega), decide_eq_true h1, Bool.not_true, Bool.false_and, Bool.or_false]
      · by_cases h2 : k < 47
        · obtain ⟨c, rfl⟩ : ∃ c, k = 42 + c := ⟨k - 42, by omega⟩
          have h31 : (31#64 : Word).getLsbD c = true := by
            have : ∀ x < 5, (31#64 : Word).getLsbD x = true := by decide
            exact this c (by omega)
          rw [show 64 * 64 + (42 + c) = 4138 + c by omega, enc_five p (by omega),
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hN (Nat.pow_le_pow_right (by decide) (by omega)))]
          simp only [h1, h31, show c < 5 by omega, show 128 + c < 133 by omega, decide_true, decide_false, Bool.not_true, Bool.not_false,
            Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.false_or, Bool.or_false,
            Nat.add_sub_cancel_left, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
            (h.mid c (by omega)).2.2]
        · obtain rfl : k = 47 := by omega
          rw [show 64 * 64 + 47 = 4143 from rfl, enc_salt88 p,
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hN (Nat.pow_le_pow_right (by decide) (by omega)))]
          simp only [h1, h.sig.r1, show 47 - 42 = 5 from rfl, show (31#64 : Word).getLsbD 5 = false from rfl,
            show (1#64 : Word).getLsbD 0 = true from rfl, show 64 + 24 = 88 from rfl,
            show (5 : Nat) < 64 by decide, show ¬ ((5 : Nat) < 5) by decide, show (24 : Nat) < 64 by decide,
            show (24 : Nat) < 33 by decide, decide_true, decide_false, Bool.not_true, Bool.not_false,
            Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.false_or, Bool.or_false,
            Nat.sub_self, Nat.add_zero, Nat.zero_add, BitVec.getLsbD_or, BitVec.getLsbD_and,
            BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
            BitVec.getLsbD_extractLsb']
    · rw [str (by omega), tm' _ (fun e => h6 (by
        have e := congrArg BitVec.toNat e
        rw [strA (by omega), strA (by omega)] at e; omega)), hS i (by omega), PathP.wd_bit, decide_eq_true hk, Bool.true_and]

theorem bits_step (p : ParsedSig) : ∀ i < 65, ∀ s, InvB p i s → ∃ t k, k ≤ 41 ∧ Steps signImage s k k t ∧ InvB p (i + 1) t ∧ Fr s t := by
  intro i hi s h
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hpc := h.pc; rw [if_pos hi] at hpc
  obtain ⟨u, st1, up, ur, um, ub⟩ := store3' p b127 (by decide) (jw 130) (ji 130 SG_PC_store_le_bytes) rfl rfl (by decide) s hpc
    (by simp only [Result.obligs, b127.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h.x20, BitVec.add_zero, and_true]
        exact pkAcc (by rw [strA (by omega)]; omega) (by rw [strA (by omega)]; omega)) ⟨rfl, rfl⟩ rfl rfl (fun _ => rfl) (1995 + 8 * i) 8 (min 8 (518 - 8 * i)) (by omega)
    (s.getMem (BitVec.ofNat 64 (0x3600 + 8 * i))) (by simp only [Result.toState_getReg, b127.res, RegFile.get, E.eval, BinOp.eval, h.x8]; rw [BitVec.add_assoc]; exact congrArg (0x50#64 + ·) ((bv_ofNat_add (1993 + 8 * i) 2).trans (congrArg _ (by omega))))
    (by simp only [Result.toState_getReg, b127.res, RegFile.get, E.eval, Addr.eval, h.x20, BitVec.add_zero]) rfl (by decide) le_rfl (by omega) (by rw [← Nat.min_eq_left (show 1995 + 8 * i ≤ 2513 by omega)]; exact h.out)
    (fun k hk => by rw [← h.wds i (by omega) k (by omega) (by omega)]; congr 1; omega)
  have uF : Fr s u := fr_of_buf ur (by decide) um
  have u20 := (ur .x20 (by decide)).trans h.x20
  have u18 := (ur .x18 (by decide)).trans h.x18
  have u8 := (ur .x8 (by decide)).trans h.x8
  have st2 := blk b131 (by decide) u up (by simp [Result.obligs, b131.res, Oblig.all])
  set t := b131.res.toState u with ht
  have tr : RegsPreserved [.x8, .x20] u t := SymState.regsPreserved (by decide) u _
  have tm : ∀ a, t.getMem a = u.getMem a := fun _ => rfl
  have tF : Fr s t := uF.trans (Fr.mk' tr (by decide) tm)
  refine ⟨t, _, ?_, st1.trans st2, ⟨?_, tF.sig h.sig, ?_, (tr _ (by decide)).trans u18, tF.x19.trans h.x19, ?_,
    (h.mid.keep ur (by decide) (by decide) (by decide)).keep tr (by decide) (by decide) (by decide),
    (by rw [show min (1995 + 8 * (i + 1)) 2513 = 1995 + 8 * i + min 8 (518 - 8 * i) by omega]; exact ub.memEq tm), (h.d0.buf (by decide) um).memEq tm,
    (h.d1.buf (by decide) um).memEq tm, fun j hj k hk hjk => ?_⟩, tF⟩
  · dsimp only [b131.res]; omega
  · simp only [ht, Result.toState_pc, b131.res, E.eval, BinOp.eval, CmpOp.eval, u20, u18]
    clear * - hi; revert i; decide
  · simp only [ht, Result.toState_getReg, b131.res, RegFile.get, E.eval, BinOp.eval, u8]
    rw [BitVec.add_assoc]; exact congrArg (0x50#64 + ·) (bv_ofNat_add (1993 + 8 * i) 8)
  · simp only [ht, Result.toState_getReg, b131.res, RegFile.get, E.eval, BinOp.eval, u20]; exact bv_ofNat_add _ 8
  · rw [tm, wds_keep um (by omega)]; exact h.wds j hj k hk hjk

/-! ### Carried remainders -/

structure InvR (p : ParsedSig) (i : Nat) (s : MachineState) : Prop where
  pc : s.pc = PK (if i < 4 then 137 else 149)
  sig : PkIn s p
  x8 : s.getReg .x8 = 0x50#64 + BitVec.ofNat 64 (2513 + 13 * i)
  x9 : s.getReg .x9 = BitVec.ofNat 64 i
  x18 : s.getReg .x18 = 4#64
  x19 : s.getReg .x19 = ADDR_SMALL_DIGS
  x20 : s.getReg .x20 = BitVec.ofNat 64 (0x10a0 + 16 * i)
  mid : Mid s p 133
  out : SigBytesAt s p (2513 + 13 * i)
  d0 : Digs s p 0 15
  d1 : Digs s p 16 185

/-- `CODE_pack_sig[124..136]`. -/
theorem ps_bits {p : ParsedSig} {nds : List Node} {q : HTPos} (hstr : p.stream = streamOf q nds) (s : MachineState)
    (h : InvS p nds q (shallow 1 q.lf1.val) (shallow 3 q.lf3.val) 36 s) (hgp : s.getReg .x3 = 0x1000#64) :
    ∃ t k, k ≤ 2698 ∧ Steps signImage s k k t ∧ InvR p 0 t ∧ Fr s t := by
  obtain ⟨u, st1, ui, uF⟩ := bits_start hstr s h hgp
  obtain ⟨v, k, hk, st2, vi, vF⟩ := loop_run (Inv := InvB p) 65 41 (bits_step p) u ui
  have v8 := vi.x8
  have v3 : v.getReg .x3 = 0x1000#64 := (vF.1 .x3 (by decide)).trans ((uF.1 .x3 (by decide)).trans hgp)
  have st4 := blk b134 (by decide) v vi.pc (by simp [Result.obligs, b134.res, Oblig.all])
  set t := b134.res.toState v with ht
  have tr : RegsPreserved [.x9, .x18, .x20] v t := SymState.regsPreserved (by decide) v _
  have tm : ∀ a, t.getMem a = v.getMem a := fun _ => rfl
  have tF : Fr v t := Fr.mk' tr (by decide) tm
  refine ⟨t, _, ?_, (st1.trans st2).trans st4, ⟨rfl, tF.sig vi.sig, (tr _ (by decide)).trans v8, rfl, rfl, tF.x19.trans vi.x19, ?_,
    vi.mid.keep tr (by decide) (by decide) (by decide), vi.out.memEq tm, vi.d0.memEq tm, vi.d1.memEq tm⟩, (uF.trans vF).trans tF⟩
  · dsimp only [b134.res]; omega
  · simp only [ht, Result.toState_getReg, b134.res, RegFile.get, E.eval, BinOp.eval, v3]; decide

theorem rem_step (p : ParsedSig) : ∀ i < 4, ∀ s, InvR p i s → ∃ t k, k ≤ 68 ∧ Steps signImage s k k t ∧ InvR p (i + 1) t ∧ Fr s t := by
  intro i hi s h
  have hpc := h.pc; rw [if_pos hi] at hpc
  have hnd := h.sig.carried i hi
  have hA : ADDR_CARRY + BitVec.ofNat 64 (16 * (i + 1)) = BitVec.ofNat 64 (0x10a0 + 16 * i) := (bv_ofNat_add 0x1090 (16 * (i + 1))).trans (congrArg _ (by omega))
  rw [hA] at hnd
  obtain ⟨u, r1, up, ur, um, ub⟩ := ps_pair p 137 5 (by decide) rfl rfl rfl (jw 140) (jw 144) (ji 140 SG_PC_store_le_bytes) (ji 144 SG_PC_store_le_bytes) rfl rfl (by decide) rfl rfl (by decide)
    (by decide) s hpc (2513 + 13 * i) (by omega) (0x10a0 + 16 * i) (by omega) (by omega) (by omega) h.x8 h.x20 h.out
    (fun k hk => by rw [enc_rem p hi (by omega), hnd.1, ofNat_bit _ hk])
    (fun k hk => by rw [Nat.add_assoc, enc_rem p hi (by omega), hnd.2, ofNat_bit _ (by omega), Nat.testBit_div_two_pow, Nat.add_comm])
  have uF : Fr s u := fr_of_buf ur (by decide) um
  have u8 := (ur .x8 (by decide)).trans h.x8
  have u9 := (ur .x9 (by decide)).trans h.x9
  have u18 := (ur .x18 (by decide)).trans h.x18
  have u20 := (ur .x20 (by decide)).trans h.x20
  have r4 := blk b145 (by decide) u up (by simp [Result.obligs, b145.res, Oblig.all])
  set t := b145.res.toState u with ht
  have tr : RegsPreserved [.x8, .x9, .x20] u t := SymState.regsPreserved (by decide) u _
  have tm : ∀ a, t.getMem a = u.getMem a := fun _ => rfl
  have tF : Fr s t := uF.trans (Fr.mk' tr (by decide) tm)
  refine ⟨t, _, ?_, r1.trans r4, ⟨?_, tF.sig h.sig, ?_, ?_, (tr _ (by decide)).trans u18, tF.x19.trans h.x19, ?_,
    (h.mid.keep ur (by decide) (by decide) (by decide)).keep tr (by decide) (by decide) (by decide), ub.memEq tm, (h.d0.buf (by decide) um).memEq tm,
    (h.d1.buf (by decide) um).memEq tm⟩, tF⟩
  · dsimp only [b145.res]; omega
  · simp only [ht, Result.toState_pc, b145.res, E.eval, BinOp.eval, CmpOp.eval, u9, u18]
    clear * - hi; revert i; decide
  · simp only [ht, Result.toState_getReg, b145.res, RegFile.get, E.eval, BinOp.eval, u8]
    rw [BitVec.add_assoc]; exact congrArg (0x50#64 + ·) (bv_ofNat_add (2513 + 13 * i) 13)
  · simp only [ht, Result.toState_getReg, b145.res, RegFile.get, E.eval, BinOp.eval, u9]; exact bv_ofNat_add i 1
  · simp only [ht, Result.toState_getReg, b145.res, RegFile.get, E.eval, BinOp.eval, u20]; exact bv_ofNat_add _ 16

/-! ### Top remainder, salt, middle bits, zeroed limbs -/

/-- Digit 15: eight salt bits. -/
theorem salt_digit (p : ParsedSig) : ((p.r.extractLsb' 64 33).setWidth 64 : Word) >>> 25 = BitVec.ofNat 64 ((smallDigits p).getD 15 0) := by
  have e : (smallDigits p).getD 15 0 = p.r.toNat / 2 ^ 89 := by rw [dig_head p (by decide)]; rfl
  have hr : p.r.toNat < 2 ^ 97 := p.r.isLt
  rw [e]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  omega

/-- State before the mixed-radix number is computed. -/
structure Ready (p : ParsedSig) (s : MachineState) : Prop where
  pc : s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 185)
  x8 : s.getReg .x8 = 0x50#64 + BitVec.ofNat 64 2602
  x19 : s.getReg .x19 = ADDR_SMALL_DIGS
  out : SigBytesAt s p 2602
  digs : SmallDigsAt s p
  limbs : LimbsAt s (List.replicate 41 0)

/-- `CODE_pack_sig[137..184]`. -/
theorem ps_salt (p : ParsedSig) (s0 : MachineState) (h0 : InvR p 0 s0) : ∃ t k, k ≤ 700 ∧ Steps signImage s0 k k t ∧ Ready p t ∧ Fr s0 t := by
  obtain ⟨s, k0, hk0, r0, h, sF⟩ := loop_run (Inv := InvR p) 4 68 (rem_step p) s0 h0
  -- top remainder
  obtain ⟨u, r1, up, ur, um, ub⟩ := store3 p b149 (by decide) (jw 152) (ji 152 SG_PC_store_le_bytes) rfl rfl (by decide) s h.pc
    (by simp only [Result.obligs, b149.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h.x20]; decide) ⟨rfl, rfl⟩ rfl rfl (fun _ => rfl) 2565 8
    (s.getMem 0x1090#64) (by simp only [Result.toState_getReg, b149.res, RegFile.get, E.eval, BinOp.eval, h.x8, BitVec.add_zero])
    (by simp only [Result.toState_getReg, b149.res, RegFile.get, E.eval, Addr.eval, h.x20]; rfl) rfl (by decide) (by decide) (by decide) h.out
    (fun k hk => by rw [enc_topbit p (by omega), h.sig.top.1, ofNat_bit _ (by omega)])
  have uF : Fr s u := fr_of_buf ur (by decide) um
  have uS := uF.sig h.sig
  have u8 := (ur .x8 (by decide)).trans h.x8
  have u20 := (ur .x20 (by decide)).trans h.x20
  obtain ⟨v, r2, vp, vr, vm, vb⟩ := store3 p b153 (by decide) (jw 156) (ji 156 SG_PC_store_le_bytes) rfl rfl (by decide) u up
    (by simp only [Result.obligs, b153.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, u20]; decide) ⟨rfl, rfl⟩ rfl rfl (fun _ => rfl) 2573 2
    (u.getMem 0x1098#64) (by simp only [Result.toState_getReg, b153.res, RegFile.get, E.eval, BinOp.eval, u8]; rfl)
    (by simp only [Result.toState_getReg, b153.res, RegFile.get, E.eval, Addr.eval, u20]; rfl) rfl (by decide) (by decide) (by decide) ub
    (fun k hk => by rw [show 8 * 2573 + k = 8 * 2565 + (64 + k) by omega, enc_topbit p (by omega), show u.getMem 0x1098#64 = _ from uS.top.2, ofNat_bit _ (by omega),
      Nat.testBit_div_two_pow, Nat.add_comm])
  have vF : Fr s v := uF.trans (fr_of_buf vr (by decide) vm)
  have vS := vF.sig h.sig
  have v19 := vF.x19.trans h.x19
  have v8 := (vr .x8 (by decide)).trans u8
  -- digit 15
  have r3 := blk b157 (by decide) v vp (by simp only [Result.obligs, b157.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, v19]; decide)
  set w := b157.res.toState v with hw
  have wr : RegsPreserved [.x6, .x20] v w := SymState.regsPreserved (by decide) v _
  have ea : Addr.eval v { base := some (E.reg Reg.x19), off := 120#64 } = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * 15) := by dsimp only [Addr.eval, E.eval]; rw [v19]
  have wm := memEq_of_dig (s := v) (t := w) (k := 15) (by decide) rfl fun x hx => by
    rw [hw, Result.toState_getMem]; dsimp only [b157.res]; rw [pkMem_cons_ne (by rw [ea]; exact hx)]; rfl
  have wd15 : w.getMem (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * 15)) = BitVec.ofNat 64 ((smallDigits p).getD 15 0) := by
    rw [hw, Result.toState_getMem]; dsimp only [b157.res]; rw [pkMem_cons_eq ea.symm, ← salt_digit, ← vS.r1]; rfl
  have wF : Fr s w := vF.trans (fr_of_dig wr (by decide) (by decide) wm)
  have wS := wF.sig h.sig
  have w20 : w.getReg .x20 = 0x1000#64 := rfl
  have w8 := (wr .x8 (by decide)).trans v8
  have wM := ((h.mid.keep ur (by decide) (by decide) (by decide)).keep vr (by decide) (by decide) (by decide)).keep wr (by decide) (by decide) (by decide)
  have wD : Digs w p 0 185 := by
    have d0 := (((h.d0.buf (by decide) um).buf (by decide) vm).keep (by decide) wm (by decide)).snoc wd15
    have d1 := ((h.d1.buf (by decide) um).buf (by decide) vm).keep (by decide) wm (by decide)
    intro k _ hk
    by_cases h16 : k < 16
    · exact d0 k (by omega) h16
    · exact d1 k (by omega) hk
  have wp : w.pc = PK 161 := rfl
  have wb := vb.of_memEqOutside (by decide) wm (by decide)
  clear_value w
  -- salt
  obtain ⟨x, r4, xp, xr, xm, xb⟩ := store3 p b161 (by decide) (jw 164) (ji 164 SG_PC_store_le_bytes) rfl rfl (by decide) w wp
    (by simp only [Result.obligs, b161.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, w20]; decide) ⟨rfl, rfl⟩ rfl rfl (fun _ => rfl) 2575 8
    (w.getMem ADDR_R97) (by simp only [Result.toState_getReg, b161.res, RegFile.get, E.eval, BinOp.eval, w8]; rfl)
    (by simp only [Result.toState_getReg, b161.res, RegFile.get, E.eval, Addr.eval, w20]; rfl) rfl (by decide) (by decide) (by decide) wb
    (fun k hk => by rw [enc_saltbit p (by omega), wS.r0, BitVec.getLsbD_extractLsb', decide_eq_true (show k < 64 by omega), Bool.true_and, Nat.zero_add])
  have xS := (fr_of_buf xr (by decide) xm).sig wS
  have x20 := (xr .x20 (by decide)).trans w20
  have x8 := (xr .x8 (by decide)).trans w8
  obtain ⟨y, r5, yp, yr, ym, yb⟩ := store3 p b165 (by decide) (jw 168) (ji 168 SG_PC_store_le_bytes) rfl rfl (by decide) x xp
    (by simp only [Result.obligs, b165.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, x20]; decide) ⟨rfl, rfl⟩ rfl rfl (fun _ => rfl) 2583 3
    (x.getMem (ADDR_R97 + 8#64)) (by simp only [Result.toState_getReg, b165.res, RegFile.get, E.eval, BinOp.eval, x8]; rfl)
    (by simp only [Result.toState_getReg, b165.res, RegFile.get, E.eval, Addr.eval, x20]; rfl) rfl (by decide) (by decide) (by decide) xb
    (fun k hk => by
      rw [show 8 * 2583 + k = 8 * 2575 + (64 + k) by omega, enc_saltbit p (by omega), xS.r1, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
        decide_eq_true (show k < 64 by omega), decide_eq_true (show k < 33 by omega), Bool.true_and, Bool.true_and])
  -- middle bits
  have yM := (wM.keep xr (by decide) (by decide) (by decide)).keep yr (by decide) (by decide) (by decide)
  have y8 := (yr .x8 (by decide)).trans x8
  obtain ⟨z, r6, zp, zr, zm, zb⟩ := store3 p b169 (by decide) (jw 172) (ji 172 SG_PC_store_le_bytes) rfl rfl (by decide) y yp (by simp [Result.obligs, b169.res, Oblig.all]) ⟨rfl, rfl⟩ rfl rfl (fun _ => rfl)
    2586 8 (y.getReg .x22) (by simp only [Result.toState_getReg, b169.res, RegFile.get, E.eval, BinOp.eval, y8]; rfl)
    (by simp only [Result.toState_getReg, b169.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero]) rfl (by decide) (by decide) (by decide) yb
    (fun k hk => by rw [enc_midbit p (by omega), (yM k (by omega)).1, decide_eq_true (by omega), Bool.true_and])
  have zM := yM.keep zr (by decide) (by decide) (by decide)
  have z8 := (zr .x8 (by decide)).trans y8
  obtain ⟨c, r7, cp, cr, cm, cb⟩ := store3 p b173 (by decide) (jw 176) (ji 176 SG_PC_store_le_bytes) rfl rfl (by decide) z zp (by simp [Result.obligs, b173.res, Oblig.all]) ⟨rfl, rfl⟩ rfl rfl (fun _ => rfl)
    2594 8 (z.getReg .x23) (by simp only [Result.toState_getReg, b173.res, RegFile.get, E.eval, BinOp.eval, z8]; rfl)
    (by simp only [Result.toState_getReg, b173.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero]) rfl (by decide) (by decide) (by decide) zb
    (fun k hk => by rw [show 8 * 2594 + k = 8 * 2586 + (64 + k) by omega, enc_midbit p (by omega), (zM k (by omega)).2.1, decide_eq_true (by omega), Bool.true_and])
  have cR : RegsPreserved callerClob w c := ((xr.pcComp yr).pcComp zr).pcComp cr
  have cm' : MemEqOutside [(0x50, 0xb28)] w c := ((xm.trans ym).trans zm).trans cm
  have c8 := (cr .x8 (by decide)).trans z8
  -- limbs
  have r8 := blk b177 (by decide) c cp (by simp [Result.obligs, b177.res, Oblig.all])
  set d := b177.res.toState c with hd
  have dr : RegsPreserved [.x5, .x6, .x8] c d := SymState.regsPreserved (by decide) c _
  have dm : ∀ b, d.getMem b = c.getMem b := fun _ => rfl
  have d8 : d.getReg .x8 = 0x50#64 + BitVec.ofNat 64 2602 := by simp only [hd, Result.toState_getReg, b177.res, RegFile.get, E.eval, BinOp.eval, c8]; rfl
  obtain ⟨t, r9, tp, tr, tz, tm⟩ := zeroLoop_spec (CodeAt.sub codeAt_SG_pack_sig 182 3 (by decide)) 0x1800 0x1948 (by decide) (by decide) (by decide) (by decide) 40 0x1800
    (by decide) le_rfl (by decide) d rfl rfl rfl
  have dF : Fr s d := (wF.trans (fr_of_buf cR (by decide) cm')).trans (Fr.mk' dr (by decide) dm)
  refine ⟨t, _, ?_, ((((((((r0.trans r1).trans r2).trans r3).trans r4).trans r5).trans r6).trans r7).trans r8).trans r9, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · dsimp only [b157.res, b177.res]; omega
  · rw [tp]; rfl
  · rw [tr .x8 (by decide), d8]
  · rw [tr .x19 (by decide), dF.x19, h.x19]
  · exact (cb.memEq dm).of_memEqOutside (by decide) tm (by decide)
  · intro k hk
    exact ((wD.buf le_rfl cm').memEq dm).keep le_rfl tm (by decide) k (by omega) hk
  · refine ⟨rfl, ?_, fun i hi => ?_⟩
    · intro l hl; rw [List.eq_of_mem_replicate hl]; decide
    · have e : ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i) = BitVec.ofNat 64 (0x1800 + 8 * i) := bv_ofNat_add 0x1800 (8 * i)
      rw [e, tz _ (by omega) (by omega) (by omega), List.getD_replicate _ hi]
  · exact (sF.trans dF).trans ⟨tr.pcWeaken (by decide), tm.pcWeaken (by decide)⟩


private def eD : List (BitVec 32) := CODE_pack_sig.take 27
private def eI : List (BitVec 32) := (CODE_pack_sig.drop 212).take 3
private def eA : List (BitVec 32) := (CODE_pack_sig.drop 215).take 3
private def eN : List (BitVec 32) := (CODE_pack_sig.drop 219).take 3
private def eL : List (BitVec 32) := (CODE_pack_sig.drop 222).take 3
private def eX : List (BitVec 32) := (CODE_pack_sig.drop 226).take 2
shrincs_block eDSym := symRun { noAlias := true } eD 0x1000#64 40
shrincs_block eISym := symRun {} eI 0x1000#64 10
shrincs_block eASym := symRun {} eA 0x1000#64 10
shrincs_block eNSym := symRun {} eN 0x1000#64 10
shrincs_block eLSym := symRun {} eL 0x1000#64 10
shrincs_block eXSym := symRun {} eX 0x1000#64 10
private theorem eDi : allPcIndep eD = true := rfl
private theorem eIi : allPcIndep eI = true := rfl
private theorem eAi : allPcIndep eA = true := rfl
private theorem eNi : allPcIndep eN = true := rfl
private theorem eLi : allPcIndep eL = true := rfl
private theorem eXi : allPcIndep eX = true := rfl

/-! ### Digits 0 to 13 -/

private theorem memC_eq {s : MachineState} {a o : Word} {v : E} {m : SymMem} (h : a = o) : memEval s (({ base := none, off := o }, v) :: m) a = v.eval s :=
  pkMem_cons_eq h
private theorem memC_ne {s : MachineState} {a o : Word} {v : E} {m : SymMem} (h : a ≠ o) :
    memEval s (({ base := none, off := o }, v) :: m) a = memEval s m a := pkMem_cons_ne h

theorem ps_digs (p : ParsedSig) (hp : Encodable p) (s : MachineState) (hpc : s.pc = SG_PC_pack_sig) (hgp : s.getReg .x3 = 0x1000#64) (hs : PkIn s p) (hn : Digs s p 4 9) :
    ∃ t, Steps signImage s 27 27 t ∧ t.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 27) ∧ t.getReg .x19 = ADDR_SMALL_DIGS ∧
      RegsPreserved [.x5, .x6, .x19] s t ∧ MemEqOutside [(0x1800, 0x1fd0)] s t ∧ Digs t p 0 14 := by
  have r1 := symRun_reloc eDSym eDi (CodeAt.sub codeAt_SG_pack_sig 0 27 (by decide)) s (hpc.trans (BitVec.add_zero _).symm)
    (by simp only [Result.obligs, Oblig.all, eDSym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hgp]; decide)
  refine ⟨_, r1, by rw [SymState.toState_pc]; dsimp only [eDSym.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl, rfl, regsPreserved_of_sym rfl s _, ?_, ?_⟩
  · apply SymState.memEqOutside; intro kv hkv a ha
    have ha := ha _ (List.mem_singleton.2 rfl); dsimp only at ha
    dsimp only [eDSym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [Addr.eval]; intro e; subst e; revert ha; decide)
  · have ht : s.getMem 0x1098#64 >>> 16 = BitVec.ofNat 64 (p.authTopRem / 2 ^ 80) := by
      have h1 := lt_of_lt_of_le hp.2.2.1 (show AUTH_TOP_HI * 2 ^ 80 ≤ 2 ^ 128 by decide)
      rw [show s.getMem 0x1098#64 = _ from hs.top.2, bv_srli_toNat, bv_ofNat_toNat_of_lt (by omega), Nat.div_div_eq_div_mul]; rfl
    have hd : ∀ c (h : c < 4), s.getMem (BitVec.ofNat 64 (0x10a8 + 16 * c)) >>> 40 = BitVec.ofNat 64 (p.auth0Rem ⟨c, h⟩ / 2 ^ 104) := fun c h => by
      have b : ∀ l : Fin 4, htAuth0HiRadix l.val * 2 ^ 104 ≤ 2 ^ 128 := by decide
      have h1 := lt_of_lt_of_le (hp.2.2.2.1 ⟨c, h⟩) (b _)
      have e : ADDR_CARRY + BitVec.ofNat 64 (16 * (c + 1)) + 8#64 = BitVec.ofNat 64 (0x10a8 + 16 * c) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_CARRY]; omega
      have e2 : p.carried c = p.auth0Rem ⟨c, h⟩ := dif_pos h
      rw [← e, (hs.carried c h).2, e2, bv_srli_toNat, bv_ofNat_toNat_of_lt (by omega), Nat.div_div_eq_div_mul]; rfl
    intro k _ hk
    rw [SymState.toState_getMem, dig_head p (show k < 17 by omega)]; dsimp only [eDSym.res]
    interval_cases k
    · rw [memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_eq (by decide)]; simp only [E.eval, Addr.eval, BinOp.eval, hgp]; exact hs.ctr 0
    · rw [memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_eq (by decide)]; simp only [E.eval, Addr.eval, BinOp.eval, hgp]; exact hs.ctr 1
    · rw [memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_eq (by decide)]; simp only [E.eval, Addr.eval, BinOp.eval, hgp]; exact hs.ctr 2
    · rw [memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_eq (by decide)]; simp only [E.eval, Addr.eval, BinOp.eval, hgp]; exact hs.ctr 3
    · rw [memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide)]; exact (hn 4 (by decide) (by decide)).trans (congrArg _ (dig_head p (by decide)))
    · rw [memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide)]; exact (hn 5 (by decide) (by decide)).trans (congrArg _ (dig_head p (by decide)))
    · rw [memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide)]; exact (hn 6 (by decide) (by decide)).trans (congrArg _ (dig_head p (by decide)))
    · rw [memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide)]; exact (hn 7 (by decide) (by decide)).trans (congrArg _ (dig_head p (by decide)))
    · rw [memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide)]; exact (hn 8 (by decide) (by decide)).trans (congrArg _ (dig_head p (by decide)))
    · rw [memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_eq (by decide)]; simp only [E.eval, Addr.eval, BinOp.eval, hgp]; exact ht
    · rw [memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_eq (by decide)]; simp only [E.eval, Addr.eval, BinOp.eval, hgp]; exact hd 0 (by decide)
    · rw [memC_ne (by decide), memC_ne (by decide), memC_eq (by decide)]; simp only [E.eval, Addr.eval, BinOp.eval, hgp]; exact hd 1 (by decide)
    · rw [memC_ne (by decide), memC_eq (by decide)]; simp only [E.eval, Addr.eval, BinOp.eval, hgp]; exact hd 2 (by decide)
    · rw [memC_eq (by decide)]; simp only [E.eval, Addr.eval, BinOp.eval, hgp]; exact hd 3 (by decide)

/-! ### Limbs to bytes -/

private theorem ofLimbs_testBit (ls : List Nat) (hok : FracCodec.LimbsOK ls) :
    ∀ (k b : Nat), k < ls.length → b < 32 →
      (FracCodec.ofLimbs ls).testBit (32 * k + b) = (ls.getD k 0).testBit b := by
  induction ls with
  | nil => intro _ _ hk; simp at hk
  | cons l rest ih =>
    intro k b hk hb
    have hl : l < 2 ^ 32 := hok l (List.mem_cons_self ..)
    have hrest : FracCodec.LimbsOK rest := fun x hx => hok x (List.mem_cons_of_mem _ hx)
    rw [FracCodec.ofLimbs_cons, Nat.mul_comm (2 ^ 32)]
    have hsplit : ∀ m, (l + FracCodec.ofLimbs rest * 2 ^ 32).testBit m =
        if m < 32 then l.testBit m else (FracCodec.ofLimbs rest).testBit (m - 32) := by
      intro m
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
      by_cases hm : m < 32
      · rw [if_pos hm]
        have hdiv : (l + FracCodec.ofLimbs rest * 2 ^ 32) / 2 ^ m =
            l / 2 ^ m + FracCodec.ofLimbs rest * 2 ^ (32 - m) := by
          have hpow : (2 : Nat) ^ 32 = 2 ^ (32 - m) * 2 ^ m := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
          rw [hpow, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (by positivity)]
        rw [hdiv]
        have hev : (FracCodec.ofLimbs rest * 2 ^ (32 - m)) % 2 = 0 := by
          have : 2 ∣ 2 ^ (32 - m) := dvd_pow_self 2 (by omega)
          exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right this _)
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_comm 1,
          Nat.and_one_is_mod, Nat.and_one_is_mod,
          show (l / 2 ^ m + FracCodec.ofLimbs rest * 2 ^ (32 - m)) % 2 = (l / 2 ^ m) % 2 by omega]
      · rw [if_neg hm]
        have hpow : (2 : Nat) ^ m = 2 ^ 32 * 2 ^ (m - 32) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
        rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (by positivity),
          Nat.div_eq_of_lt hl, Nat.zero_add, Nat.testBit, Nat.shiftRight_eq_div_pow]
    rw [hsplit]
    cases k with
    | zero => simp [hb]
    | succ k' =>
      rw [if_neg (by omega), show 32 * (k' + 1) + b - 32 = 32 * k' + b by omega]
      exact ih hrest k' b (by simpa using hk) hb

theorem enc_limb {p : ParsedSig} {ls : List Nat} (hl : ls.length = 41) (hok : FracCodec.LimbsOK ls)
    (hv : FracCodec.ofLimbs ls = FracCodec.encode smallRad (smallDigits p)) {i k : Nat} (hk : k < 32) (h : 32 * i + k < 1272) :
    (encodeSig p).getLsbD (8 * (2602 + 4 * i) + k) = (BitVec.ofNat 64 (ls.getD i 0)).getLsbD k := by
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, -⟩ := offs
  rw [bits_encode p (by omega)]
  split_ifs <;> try omega
  rw [show 8 * (2602 + 4 * i) + k - OFF_SMALL = 32 * i + k by omega, ← hv, ofLimbs_testBit ls hok i k (by omega) hk, ofNat_bit _ (by omega)]

structure InvL (p : ParsedSig) (ls : List Nat) (i : Nat) (s : MachineState) : Prop where
  pc : s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * (if i < 39 then 215 else 222))
  x8 : s.getReg .x8 = 0x50#64 + BitVec.ofNat 64 (2602 + 4 * i)
  x9 : s.getReg .x9 = ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i)
  x18 : s.getReg .x18 = 0x1938#64
  out : SigBytesAt s p (2602 + 4 * i)
  limbs : LimbsAt s ls

theorem limbA {i : Nat} (h : i < 41) : (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i)).toNat = 0x1800 + 8 * i := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SMALL_LIMBS]; omega

theorem LimbsAt.buf {s t : MachineState} {ls : List Nat} (h : LimbsAt s ls) (hm : MemEqOutside [(0x50, 0xb28)] s t) : LimbsAt t ls :=
  ⟨h.1, h.2.1, fun i hi => (hm _ fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; right; rw [limbA hi]; dsimp only; omega).trans (h.2.2 i hi)⟩

private theorem limb_step (p : ParsedSig) (ls : List Nat) (hv : FracCodec.ofLimbs ls = FracCodec.encode smallRad (smallDigits p)) :
    ∀ i < 39, ∀ s, InvL p ls i s → ∃ t k, k ≤ 25 ∧ Steps signImage s k k t ∧ InvL p ls (i + 1) t ∧ Fr s t := by
  intro i hi s h
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hpc := h.pc; rw [if_pos hi] at hpc
  have r1 := symRun_reloc eASym eAi (CodeAt.sub codeAt_SG_pack_sig 215 3 (by decide)) s hpc
    (by dsimp only [Result.obligs, Oblig.all, eASym.res, Oblig.holds, Addr.eval, E.eval]
        rw [h.x9, BitVec.add_zero]; exact pkAcc (by rw [limbA (by omega)]; omega) (by rw [limbA (by omega)]; omega))
  set u := eASym.res.st.toState s _ with hu
  have ur : RegsPreserved [.x10, .x11, .x12] s u := regsPreserved_of_sym rfl s _
  have um : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  obtain ⟨v, r2, vp, vr, vm, vb⟩ := ps_store p 218 (jw 218) (ji 218 SG_PC_store_le_bytes) rfl rfl (by decide) u
    (by rw [hu, SymState.toState_pc]; dsimp only [eASym.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl) (2602 + 4 * i) 4 (BitVec.ofNat 64 (ls.getD i 0))
    (by decide) (by decide) (by omega) (by rw [hu, SymState.toState_getReg]; exact h.x8)
    (by rw [hu, SymState.toState_getReg]; dsimp only [eASym.res, RegFile.get, E.eval]; rw [h.x9]; exact h.limbs.2.2 i (by omega)) rfl (h.out.memEq um)
    (fun k hk => enc_limb h.limbs.1 h.limbs.2.1 hv hk (by omega))
  have vr' : RegsPreserved callerClob s v := (ur.pcWeaken (by decide)).pcComp vr
  have v9 := (vr' .x9 (by decide)).trans h.x9
  have r3 := symRun_reloc eNSym eNi (CodeAt.sub codeAt_SG_pack_sig 219 3 (by decide)) v vp (by trivial)
  set t := eNSym.res.st.toState v _ with ht
  have tr : RegsPreserved [.x8, .x9] v t := regsPreserved_of_sym rfl v _
  have tm : ∀ a, t.getMem a = v.getMem a := SymState.memEq_of_nil rfl v _
  have h9 : ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i) + 8#64 = ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * (i + 1)) := by
    rw [BitVec.add_assoc]; exact congrArg (ADDR_SMALL_LIMBS + ·) (bv_ofNat_add (8 * i) 8)
  refine ⟨t, _, by decide, (r1.trans r2).trans r3, ⟨?_, ?_, ?_, ?_, vb.memEq tm, ((h.limbs.of_memEq um).buf vm).of_memEq tm⟩,
    (Fr.mk' ur (by decide) um).trans ((fr_of_buf vr (by decide) vm).trans (Fr.mk' tr (by decide) tm))⟩
  · rw [ht, SymState.toState_pc]; dsimp only [eNSym.res]
    have hc : CmpOp.eval .ltu (v.getReg .x9 + 8#64) (v.getReg .x18) = decide (i + 1 < 39) := by
      dsimp only [CmpOp.eval]; rw [v9, vr' .x18 (by decide), h.x18, h9, BitVec.ult, limbA (by omega)]
      exact decide_eq_decide.2 (by show _ < 0x1938 ↔ _; omega)
    by_cases h6 : i + 1 < 39
    · rw [pkIte_true (by dsimp only [E.eval, BinOp.eval]; rw [hc]; exact decide_eq_true h6), if_pos h6]; dsimp only [E.eval]; exact bv_reloc_off _ _ _ _ rfl
    · rw [pkIte_false (by dsimp only [E.eval, BinOp.eval]; rw [hc]; exact decide_eq_false h6), if_neg h6]; dsimp only [E.eval]; exact bv_reloc_off _ _ _ _ rfl
  · rw [ht, SymState.toState_getReg]; dsimp only [eNSym.res, RegFile.get, E.eval, BinOp.eval]
    rw [vr' .x8 (by decide), h.x8, BitVec.add_assoc]; exact congrArg (0x50#64 + ·) (bv_ofNat_add (2602 + 4 * i) 4)
  · rw [ht, SymState.toState_getReg]; dsimp only [eNSym.res, RegFile.get, E.eval, BinOp.eval]; rw [v9, h9]
  · rw [tr .x18 (by decide), vr' .x18 (by decide), h.x18]

/-- `CODE_pack_sig[212..225]`. -/
theorem ps_limbs (p : ParsedSig) (ls : List Nat) (hv : FracCodec.ofLimbs ls = FracCodec.encode smallRad (smallDigits p)) (s : MachineState)
    (hpc : s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 212)) (h8 : s.getReg .x8 = 0x50#64 + BitVec.ofNat 64 2602) (hb : SigBytesAt s p 2602) (hl : LimbsAt s ls) :
    ∃ t k, k ≤ 1080 ∧ Steps signImage s k k t ∧ t.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 226) ∧ SigBytesAt t p 2761 ∧ Fr s t := by
  have r1 := symRun_reloc eISym eIi (CodeAt.sub codeAt_SG_pack_sig 212 3 (by decide)) s hpc (by trivial)
  set u := eISym.res.st.toState s _ with hu
  have ur : RegsPreserved [.x9, .x18] s u := regsPreserved_of_sym rfl s _
  have um : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  obtain ⟨v, k, hk, r2, h, vF⟩ := loop_run (Inv := InvL p ls) 39 25 (limb_step p ls hv) u
    ⟨by rw [hu, SymState.toState_pc]; dsimp only [eISym.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl, (ur .x8 (by decide)).trans h8, rfl, rfl, hb.memEq um, hl.of_memEq um⟩
  have r3 := symRun_reloc eLSym eLi (CodeAt.sub codeAt_SG_pack_sig 222 3 (by decide)) v h.pc
    (by dsimp only [Result.obligs, Oblig.all, eLSym.res, Oblig.holds, Addr.eval, E.eval]; rw [h.x9]; decide)
  set w := eLSym.res.st.toState v _ with hw
  have wr : RegsPreserved [.x10, .x11, .x12] v w := regsPreserved_of_sym rfl v _
  have wm : ∀ a, w.getMem a = v.getMem a := SymState.memEq_of_nil rfl v _
  obtain ⟨t, r4, tp, tr, tm, tb⟩ := ps_store p 225 (jw 225) (ji 225 SG_PC_store_le_bytes) rfl rfl (by decide) w
    (by rw [hw, SymState.toState_pc]; dsimp only [eLSym.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl) (2602 + 4 * 39) 3 (BitVec.ofNat 64 (ls.getD 39 0))
    (by decide) (by decide) (by omega) (by rw [hw, SymState.toState_getReg]; exact h.x8)
    (by rw [hw, SymState.toState_getReg]; dsimp only [eLSym.res, RegFile.get, E.eval]; rw [h.x9]; exact h.limbs.2.2 39 (by omega)) rfl (h.out.memEq wm)
    (fun k hk => enc_limb h.limbs.1 h.limbs.2.1 hv (by omega) (by omega))
  exact ⟨t, _, by dsimp only [eISym.res, eLSym.res]; omega, ((r1.trans r2).trans r3).trans r4, tp, tb,
    ((Fr.mk' ur (by decide) um).trans vF).trans ((Fr.mk' wr (by decide) wm).trans (fr_of_buf tr (by decide) tm))⟩

theorem readBuffer_of_sigBytesAt {t : MachineState} {p : ParsedSig} (hsig : SigBytesAt t p 2761) : readBuffer t 80 S_BYTES = encodeSig p := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hi' : i < 8 * 2761 := hi
  rw [readBuffer_getLsbD t 80 S_BYTES i hi, ← bv_ofNat_add, show BitVec.ofNat 64 80 + BitVec.ofNat 64 (i / 8) = 0x50#64 + BitVec.ofNat 64 (i / 8) from rfl,
    hsig (i / 8) (by omega), BitVec.getLsbD_extractLsb', decide_eq_true (Nat.mod_lt i (by decide)), Bool.true_and, show 8 * (i / 8) + i % 8 = i by omega]

/-! ### The whole routine (frameless direct exit) -/

/-- **`pack_sig` writes `encodeSig p` and halts with `ecall` (`t0 = 1`, `a0 = 0`).** -/
theorem packSig : PackSpec := by
  intro s p nds gd hpc hp hmk hhi hstr hro hsig hdg hgp
  have hin : ∀ j < 36, InMerkle (nds.getD j 0) := fun j _ => by
    by_cases h : j < nds.length
    · rw [List.getD_eq_getElem _ _ h]; exact hmk _ (List.getElem_mem h)
    · rw [List.getD_eq_default _ _ (by omega)]; show (0 : Node).toNat < MERKLE_RADIX; decide
  have hhN : ∀ j < 36, hiN p j = (nds.getD j 0).toNat / 2 ^ 120 := fun j hj => (dif_pos hj).trans (hhi ⟨j, hj⟩)
  have sS : PkIn s p := ⟨hsig.r0, hsig.r1, fun l => (hsig.ctr l.val l.isLt).trans (congrArg _ (dif_pos l.isLt)), hsig.top, hsig.carried, hsig.chains⟩
  have sN : NdIn s nds gd.pos := ⟨hsig.nodes, hdg.leaf 1 (by decide), hdg.leaf 3 (by decide)⟩
  have sD : Digs s p 4 9 := fun k h1 h2 => by
    obtain ⟨t, rfl⟩ : ∃ t, k = 4 + t := ⟨k - 4, by omega⟩
    rw [dig_head p (by omega)]
    refine (hsig.nonce t (by omega)).trans (congrArg _ ?_)
    have ht : t < 5 := by omega
    interval_cases t <;> rfl
  obtain ⟨b, r2, bp, b19, br, bm, bd⟩ := ps_digs p hp s hpc hgp sS sD
  have b3 : b.getReg .x3 = 0x1000#64 := (br .x3 (by decide)).trans hgp
  obtain ⟨c, kc, hkc, r3, cI, cF⟩ := ps_chains p b bp (pkIn_of_memEqOutside sS bm (by decide) (by decide)) b19 bd
  obtain ⟨d, kd, hkd, r4, dI, dF⟩ := ps_nodes hin hhN c cI (cF.nd (ndIn_of_memEqOutside sN bm (by decide) (by decide))) (cF.ro (rodataAt_of_memEqOutside hro bm (by decide)))
  have d3 : d.getReg .x3 = 0x1000#64 := (dF.1 .x3 (by decide)).trans ((cF.1 .x3 (by decide)).trans b3)
  obtain ⟨e, ke, hke, r5, eI, eF⟩ := ps_bits hstr d dI d3
  obtain ⟨f, kf, hkf, r6, fI, fF⟩ := ps_salt p e eI
  have bf : Fr b f := ((cF.trans dF).trans eF).trans fF
  obtain ⟨ls, g, kg, cg, hkg, hcg, r7, gp, gr, gm, gl, gv⟩ := ps_horner_spec p hp f fI.pc (bf.ro (rodataAt_of_memEqOutside hro bm (by decide))) fI.digs fI.limbs fI.x19
  obtain ⟨h, kh, hkh, r8, hp', hb, _⟩ := ps_limbs p ls gv g gp ((gr .x8 (by decide)).trans fI.x8) (fI.out.of_memEqOutside (by decide) gm (by decide)) gl
  have r9 := symRun_reloc eXSym eXi (CodeAt.sub codeAt_SG_pack_sig 226 2 (by decide)) h hp' (by trivial)
  set t := eXSym.res.st.toState h _ with ht
  have tp : t.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 228) := by
    rw [ht, SymState.toState_pc]; dsimp only [eXSym.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  have tm : ∀ a, t.getMem a = h.getMem a := SymState.memEq_of_nil rfl h _
  refine ⟨t, _, _, ?_, ?_, ((((((r2.trans r3).trans r4).trans r5).trans r6).trans r7).trans r8).trans r9, ?_, rfl, rfl, readBuffer_of_sigBytesAt (hb.memEq tm)⟩
  · dsimp only [eXSym.res]; omega
  · dsimp only [eXSym.res]; omega
  · rw [CodeAt.fetch_at codeAt_SG_pack_sig 228 0x00000073#32 rfl t tp, decode_ecall]

end ShrincsGolfCandidate.S2769.Machine.PackP
