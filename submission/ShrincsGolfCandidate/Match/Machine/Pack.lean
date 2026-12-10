import ShrincsGolfCandidate.Match.Machine.PackBody
import ShrincsGolfCandidate.Match.Machine.SgSave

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
theorem enc_rem (p : ParsedSig) {c k : Nat} (hc : c < 4) (hk : k < 104) : (encodeSig p).getLsbD (8 * (2511 + 13 * c) + k) = (p.carried c).testBit k := by
  obtain ⟨o1, o2, o3, o4, -⟩ := offs
  rw [bits_encode p (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), show (8 * (2511 + 13 * c) + k - OFF_CARRY) / 104 = c by omega,
    show (8 * (2511 + 13 * c) + k - OFF_CARRY) % 104 = k by omega]
theorem enc_topbit (p : ParsedSig) {k : Nat} (hk : k < 80) : (encodeSig p).getLsbD (8 * 2563 + k) = p.authTopRem.testBit k := by
  obtain ⟨o1, o2, o3, o4, o5, -⟩ := offs
  rw [bits_encode p (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), show 8 * 2563 + k - OFF_TOP = k by omega]
theorem enc_saltbit (p : ParsedSig) {k : Nat} (hk : k < 88) : (encodeSig p).getLsbD (8 * 2573 + k) = p.r.getLsbD k := by
  obtain ⟨o1, o2, o3, o4, o5, o6, -⟩ := offs
  rw [bits_encode p (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
    show 8 * 2573 + k - OFF_SALT = k by omega]
theorem enc_midbit (p : ParsedSig) {k : Nat} (hk : k < 128) : (encodeSig p).getLsbD (8 * 2584 + k) = (p.chainLike k).getLsbD 120 := by
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, -⟩ := offs
  rw [bits_encode p (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
    show 8 * 2584 + k - OFF_MID = k by omega]

/-- A block of `b` instructions that leaves `a0`, `a1`, `a2` set, then the call of `store_le_bytes`; only the first `m'` bytes count. -/
theorem storeB' (p : ParsedSig) (b : Nat) {idx fuel : Nat} {r : Result} (hrun : symRun {} (cut idx b) (PK idx) fuel = some r) (hlen : idx + b ≤ 186) (w : BitVec 32) (imm : BitVec 21)
    (hw : CODE_pack_sig[idx + b]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x1 imm)))
    (htgt : SG_PC_pack_sig + BitVec.ofNat 64 (4 * (idx + b)) + signExtend21 imm = SG_PC_store_le_bytes)
    (s : MachineState) (hpc : s.pc = PK idx) (ho : r.obligs s) (hst : r.steps = b ∧ r.cycles = b) (hp : (r.toState s).pc = PK (idx + b))
    (hrg : regFilePreserved [.x10, .x11, .x12] r.st.regs = true) (hm0 : ∀ a, (r.toState s).getMem a = s.getMem a) (n m m' : Nat) (hm' : m' ≤ m) (val : Word)
    (h10 : (r.toState s).getReg .x10 = 0x50#64 + BitVec.ofNat 64 n) (h11 : (r.toState s).getReg .x11 = val) (h12 : (r.toState s).getReg .x12 = BitVec.ofNat 64 m)
    (hm1 : 1 ≤ m) (hm8 : m ≤ 8) (hn : n + m ≤ 2760) (hsig : SigBytesAt s p n) (hbits : ∀ k < 8 * m', (encodeSig p).getLsbD (8 * n + k) = val.getLsbD k) :
    ∃ t, Steps signImage s (b + 3 + 4 * m) (b + 3 + 4 * m) t ∧ t.pc = PK (idx + b + 1) ∧ RegsPreserved callerClob s t ∧ MemEqOutside [(0x50, 0xb28)] s t ∧
      SigBytesAt t p (n + m') ∧ t.getReg .x10 = 0x50#64 + BitVec.ofNat 64 (n + m) ∧ t.getReg .x11 = val >>> (8 * m) ∧ t.getReg .x12 = BitVec.ofNat 64 m := by
  have r1 := blk hrun hlen s hpc ho
  have g1 : RegsPreserved [.x10, .x11, .x12] s (r.toState s) := SymState.regsPreserved hrg s _
  obtain ⟨t, r2, p2, g2, m2, b2, t10, t11, t12⟩ := ps_store' p (idx + b) w imm hw hdec htgt _ hp n m m' hm' val hm1 hm8 hn h10 h11 h12 (hsig.memEq hm0) hbits
  exact ⟨t, Steps.of_eq (r1.trans r2) (by omega) (by omega), p2, (g1.pcWeaken (by decide)).pcComp g2, fun a ha => (m2 a ha).trans (hm0 a), b2, t10, t11, t12⟩

theorem storeB (p : ParsedSig) (b : Nat) {idx fuel : Nat} {r : Result} (hrun : symRun {} (cut idx b) (PK idx) fuel = some r) (hlen : idx + b ≤ 186) (w : BitVec 32) (imm : BitVec 21)
    (hw : CODE_pack_sig[idx + b]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x1 imm)))
    (htgt : SG_PC_pack_sig + BitVec.ofNat 64 (4 * (idx + b)) + signExtend21 imm = SG_PC_store_le_bytes)
    (s : MachineState) (hpc : s.pc = PK idx) (ho : r.obligs s) (hst : r.steps = b ∧ r.cycles = b) (hp : (r.toState s).pc = PK (idx + b))
    (hrg : regFilePreserved [.x10, .x11, .x12] r.st.regs = true) (hm0 : ∀ a, (r.toState s).getMem a = s.getMem a) (n m : Nat) (val : Word)
    (h10 : (r.toState s).getReg .x10 = 0x50#64 + BitVec.ofNat 64 n) (h11 : (r.toState s).getReg .x11 = val) (h12 : (r.toState s).getReg .x12 = BitVec.ofNat 64 m)
    (hm1 : 1 ≤ m) (hm8 : m ≤ 8) (hn : n + m ≤ 2760) (hsig : SigBytesAt s p n) (hbits : ∀ k < 8 * m, (encodeSig p).getLsbD (8 * n + k) = val.getLsbD k) :
    ∃ t, Steps signImage s (b + 3 + 4 * m) (b + 3 + 4 * m) t ∧ t.pc = PK (idx + b + 1) ∧ RegsPreserved callerClob s t ∧ MemEqOutside [(0x50, 0xb28)] s t ∧
      SigBytesAt t p (n + m) ∧ t.getReg .x10 = 0x50#64 + BitVec.ofNat 64 (n + m) ∧ t.getReg .x11 = val >>> (8 * m) ∧ t.getReg .x12 = BitVec.ofNat 64 m :=
  storeB' p b hrun hlen w imm hw hdec htgt s hpc ho hst hp hrg hm0 n m m le_rfl val h10 h11 h12 hm1 hm8 hn hsig hbits

shrincs_block b137 := symRun {} (cut 98 8) (PK 98) 60
shrincs_block b144 := symRun {} (cut 106 1) (PK 106) 60
shrincs_block b148 := symRun {} (cut 108 2) (PK 108) 60
shrincs_block b151 := symRun {} (cut 110 5) (PK 110) 60
shrincs_block b163 := symRun {} (cut 121 4) (PK 121) 60
shrincs_block b167 := symRun {} (cut 125 2) (PK 125) 60
shrincs_block b171 := symRun {} (cut 128 2) (PK 128) 60
shrincs_block bDig9 := symRun {} (cut 131 1) (PK 131) 60
shrincs_block b179 := symRun {} (cut 132 2) (PK 132) 60
shrincs_block b183 := symRun {} (cut 135 2) (PK 135) 60
shrincs_block bDig15 := symRun {} (cut 138 1) (PK 138) 60
shrincs_block b187 := symRun {} (cut 139 2) (PK 139) 60
shrincs_block b191 := symRun {} (cut 142 1) (PK 142) 60
shrincs_block b195 := symRun {} (cut 144 3) (PK 144) 60

theorem Mid.keep {s t : MachineState} {p : ParsedSig} {i : Nat} {c : List Reg} (h : Mid s p i) (hr : RegsPreserved c s t) (h1 : .x21 ∉ c) (h2 : .x22 ∉ c)
    (h3 : .x23 ∉ c) : Mid t p i := fun k hk => by rw [hr _ h1, hr _ h2, hr _ h3]; exact h k hk
theorem Digs.buf {s t : MachineState} {p : ParsedSig} {a b : Nat} (h : Digs s p a b) (hb : b ≤ 185) (hm : MemEqOutside [(0x50, 0xb28)] s t) : Digs t p a b :=
  h.keep hb hm (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; left; dsimp only; omega)

/-! ### The bit string to bytes -/

/-- The last of the 65 stores writes four bytes behind the stream; the first remainder replaces them. -/
structure InvB (p : ParsedSig) (i : Nat) (s : MachineState) : Prop where
  pc : s.pc = PK (if i < 65 then 106 else 110)
  sig : PkIn s p
  x10 : s.getReg .x10 = 0x50#64 + BitVec.ofNat 64 (1995 + 8 * i)
  x12 : s.getReg .x12 = 8#64
  x18 : s.getReg .x18 = 0x3808#64
  x19 : s.getReg .x19 = ADDR_SMALL_DIGS
  x20 : s.getReg .x20 = BitVec.ofNat 64 (0x3600 + 8 * i)
  mid : Mid s p 133
  out : SigBytesAt s p (min (1995 + 8 * i) 2511)
  d0 : Digs s p 0 9
  d14 : Digs s p 14 15
  d1 : Digs s p 16 185
  wds : ∀ i < 65, ∀ k < 64, 64 * i + k < 4128 → (encodeSig p).getLsbD (15960 + (64 * i + k)) = (s.getMem (BitVec.ofNat 64 (0x3600 + 8 * i))).getLsbD k

theorem wds_keep {s t : MachineState} (hm : MemEqOutside [(0x50, 0xb28)] s t) {i : Nat} (hi : i ≤ 64) :
    t.getMem (BitVec.ofNat 64 (0x3600 + 8 * i)) = s.getMem (BitVec.ofNat 64 (0x3600 + 8 * i)) :=
  hm _ fun r hr => by simp only [List.mem_singleton] at hr; subst hr; right; rw [strA (by omega)]; dsimp only; omega

theorem bits_start {p : ParsedSig} {nds : List Node} {q : HTPos} (hstr : p.stream = streamOf q nds) (s : MachineState)
    (h : InvS p nds q (shallow 1 q.lf1.val) (shallow 3 q.lf3.val) 36 s) : ∃ t, Steps signImage s 8 8 t ∧ InvB p 0 t ∧ Fr s t := by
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
  have st1 := blk b137 (by decide) s h.pc (by simp only [Result.obligs, b137.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h.x10]; decide)
  set t := b137.res.toState s with ht
  have tr : RegsPreserved [.x5, .x6, .x10, .x12, .x18, .x20] s t := SymState.regsPreserved (by decide) s _
  have tm' : ∀ x, x ≠ BitVec.ofNat 64 (0x3600 + 8 * 64) → t.getMem x = s.getMem x := fun x hx => by
    rw [ht, Result.toState_getMem]; dsimp only [b137.res]
    rw [pkMem_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [h.x10, e64]; exact hx)]; rfl
  have t64 : t.getMem (BitVec.ofNat 64 (0x3600 + 8 * 64)) = PathP.wd N (64 * 64) ||| s.getReg .x21 <<< 31 := by
    rw [ht, Result.toState_getMem]; dsimp only [b137.res]
    rw [pkMem_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [h.x10, e64])]
    dsimp only [E.eval, BinOp.eval, Addr.eval]
    rw [h.x10, e64, hS 64 (by decide)]; rfl
  have tm : MemEqOutside [(0x3600, 0x3810)] s t := fun x hx => tm' x (by
    have hx := hx _ (List.mem_singleton.2 rfl); dsimp only at hx
    rintro rfl; rw [strA (by omega)] at hx; omega)
  have tF : Fr s t := ⟨tr.pcWeaken (by decide), tm.pcWeaken (by decide)⟩
  have sw : ∀ {c d}, d ≤ 185 → Digs s p c d → Digs t p c d := fun hb hd =>
    hd.keep hb tm (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; right; dsimp only; omega)
  refine ⟨_, st1, ⟨rfl, tF.sig h.sig, ?_, rfl, ?_, tF.x19.trans h.x19, ?_, h.mid.keep tr (by decide) (by decide) (by decide),
    h.out.of_memEqOutside (by decide) tm (by decide), sw (by decide) h.d0, sw (by decide) h.d14, sw (by decide) h.d1, fun i hi k hk hik => ?_⟩, tF⟩
  · simp only [ht, Result.toState_getReg, b137.res, RegFile.get, E.eval, BinOp.eval, h.x9]
  · simp only [ht, Result.toState_getReg, b137.res, RegFile.get, E.eval, BinOp.eval, h.x10]; rfl
  · simp only [ht, Result.toState_getReg, b137.res, RegFile.get, E.eval, BinOp.eval, h.x10]
  · have str : 64 * i + k < 4127 → (encodeSig p).getLsbD (15960 + (64 * i + k)) = N.testBit (64 * i + k) := fun h1 => by
      rw [enc_str p h1, hstr, BitVec.getLsbD_ofNat, decide_eq_true (show 64 * i + k < STREAM_BITS from h1), Bool.true_and]
    by_cases h6 : i = 64
    · subst h6
      rw [t64, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, PathP.wd_bit, decide_eq_true hk, Bool.true_and, Bool.true_and]
      by_cases h1 : k < 31
      · rw [str (by omega), decide_eq_true h1, Bool.not_true, Bool.false_and, Bool.or_false]
      · obtain ⟨c, rfl⟩ : ∃ c, k = 31 + c := ⟨k - 31, by omega⟩
        rw [show 64 * 64 + (31 + c) = 4127 + c by omega, enc_one p (by omega), Nat.testBit_lt_two_pow (lt_of_lt_of_le hN (Nat.pow_le_pow_right (by decide) (by omega))),
          decide_eq_false h1, Bool.not_false, Bool.true_and, Bool.false_or, Nat.add_sub_cancel_left, (h.mid c (by omega)).2.2, decide_eq_true (by omega), Bool.true_and]
    · rw [str (by omega), tm' _ (fun e => h6 (by
        have e := congrArg BitVec.toNat e
        rw [strA (by omega), strA (by omega)] at e; omega)), hS i (by omega), PathP.wd_bit, decide_eq_true hk, Bool.true_and]

theorem bits_step (p : ParsedSig) : ∀ i < 65, ∀ s, InvB p i s → ∃ t k, k ≤ 41 ∧ Steps signImage s k k t ∧ InvB p (i + 1) t ∧ Fr s t := by
  intro i hi s h
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hpc := h.pc; rw [if_pos hi] at hpc
  obtain ⟨u, st1, up, ur, um, ub, u10, -, u12⟩ := storeB' p 1 b144 (by decide) (jw 107) (ji 107 SG_PC_store_le_bytes) rfl rfl (by decide) s hpc
    (by simp only [Result.obligs, b144.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h.x20, BitVec.add_zero, and_true]
        exact pkAcc (by rw [strA (by omega)]; omega) (by rw [strA (by omega)]; omega)) ⟨rfl, rfl⟩ rfl rfl (fun _ => rfl) (1995 + 8 * i) 8 (min 8 (516 - 8 * i)) (by omega)
    (s.getMem (BitVec.ofNat 64 (0x3600 + 8 * i))) h.x10
    (by simp only [Result.toState_getReg, b144.res, RegFile.get, E.eval, Addr.eval, h.x20, BitVec.add_zero]) h.x12 (by decide) le_rfl (by omega)
    (by rw [← Nat.min_eq_left (show 1995 + 8 * i ≤ 2511 by omega)]; exact h.out)
    (fun k hk => by rw [← h.wds i (by omega) k (by omega) (by omega)]; congr 1; omega)
  have uF : Fr s u := fr_of_buf ur (by decide) um
  have u20 := (ur .x20 (by decide)).trans h.x20
  have u18 := (ur .x18 (by decide)).trans h.x18
  have st2 := blk b148 (by decide) u up (by simp [Result.obligs, b148.res, Oblig.all])
  set t := b148.res.toState u with ht
  have tr : RegsPreserved [.x20] u t := SymState.regsPreserved (by decide) u _
  have tm : ∀ a, t.getMem a = u.getMem a := fun _ => rfl
  have tF : Fr s t := uF.trans (Fr.mk' tr (by decide) tm)
  refine ⟨t, _, ?_, st1.trans st2, ⟨?_, tF.sig h.sig, ?_, (tr _ (by decide)).trans u12, (tr _ (by decide)).trans u18, tF.x19.trans h.x19, ?_,
    (h.mid.keep ur (by decide) (by decide) (by decide)).keep tr (by decide) (by decide) (by decide),
    (by rw [show min (1995 + 8 * (i + 1)) 2511 = 1995 + 8 * i + min 8 (516 - 8 * i) by omega]; exact ub.memEq tm),
    (h.d0.buf (by decide) um).memEq tm, (h.d14.buf (by decide) um).memEq tm, (h.d1.buf (by decide) um).memEq tm, fun j hj k hk hjk => ?_⟩, tF⟩
  · dsimp only [b148.res]; omega
  · simp only [ht, Result.toState_pc, b148.res, E.eval, BinOp.eval, CmpOp.eval, u20, u18]
    clear * - hi; revert i; decide
  · rw [tr .x10 (by decide), u10, show 1995 + 8 * i + 8 = 1995 + 8 * (i + 1) by omega]
  · simp only [ht, Result.toState_getReg, b148.res, RegFile.get, E.eval, BinOp.eval, u20]; exact bv_ofNat_add _ 8
  · rw [tm, wds_keep um (by omega)]; exact h.wds j hj k hk hjk

/-! ### Carried remainders -/

structure InvR (p : ParsedSig) (i : Nat) (s : MachineState) : Prop where
  pc : s.pc = PK (if i < 4 then 115 else 125)
  sig : PkIn s p
  x9 : s.getReg .x9 = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (10 + i))
  x10 : s.getReg .x10 = 0x50#64 + BitVec.ofNat 64 (2511 + 13 * i)
  x18 : s.getReg .x18 = 0x10e0#64
  x19 : s.getReg .x19 = ADDR_SMALL_DIGS
  x20 : s.getReg .x20 = BitVec.ofNat 64 (0x10a0 + 16 * i)
  mid : Mid s p 133
  out : SigBytesAt s p (2511 + 13 * i)
  d0 : Digs s p 0 9
  d10 : Digs s p 10 (10 + i)
  d14 : Digs s p 14 15
  d1 : Digs s p 16 185

/-- `CODE_pack_sig[98..114]`. -/
theorem ps_bits {p : ParsedSig} {nds : List Node} {q : HTPos} (hstr : p.stream = streamOf q nds) (s : MachineState)
    (h : InvS p nds q (shallow 1 q.lf1.val) (shallow 3 q.lf3.val) 36 s) : ∃ t k, k ≤ 2700 ∧ Steps signImage s k k t ∧ InvR p 0 t ∧ Fr s t := by
  obtain ⟨u, st1, ui, uF⟩ := bits_start hstr s h
  obtain ⟨v, k, hk, st2, vi, vF⟩ := loop_run (Inv := InvB p) 65 41 (bits_step p) u ui
  have v10 := vi.x10
  have v19 := vi.x19
  have st4 := blk b151 (by decide) v vi.pc (by simp [Result.obligs, b151.res, Oblig.all])
  set t := b151.res.toState v with ht
  have tr : RegsPreserved [.x9, .x10, .x18, .x20] v t := SymState.regsPreserved (by decide) v _
  have tm : ∀ a, t.getMem a = v.getMem a := fun _ => rfl
  have tF : Fr v t := Fr.mk' tr (by decide) tm
  refine ⟨t, _, ?_, (st1.trans st2).trans st4, ⟨rfl, tF.sig vi.sig,
    by simp only [ht, Result.toState_getReg, b151.res, RegFile.get, E.eval, BinOp.eval, v19],
    by simp only [ht, Result.toState_getReg, b151.res, RegFile.get, E.eval, BinOp.eval, v10]; rfl,
    rfl, tF.x19.trans vi.x19, rfl,
    vi.mid.keep tr (by decide) (by decide) (by decide), vi.out.memEq tm,
    vi.d0.memEq tm, fun k h1 h2 => absurd h1 (by omega), vi.d14.memEq tm, vi.d1.memEq tm⟩, (uF.trans vF).trans tF⟩
  dsimp only [b151.res]; omega

theorem carried_hi_dig (p : ParsedSig) (hp : Encodable p) {c : Nat} (hc : c < 4) (s : MachineState) (hs : PkIn s p) :
    s.getMem (BitVec.ofNat 64 (0x10a0 + 16 * c) + 8#64) >>> 40 = BitVec.ofNat 64 ((smallDigits p).getD (10 + c) 0) := by
  have b : ∀ l : Fin 4, htAuth0HiRadix l.val * 2 ^ 104 ≤ 2 ^ 128 := by decide
  have h1 := lt_of_lt_of_le (hp.2.2.2.1 ⟨c, hc⟩) (b _)
  have e : ADDR_CARRY + BitVec.ofNat 64 (16 * (c + 1)) = BitVec.ofNat 64 (0x10a0 + 16 * c) :=
    (bv_ofNat_add 0x1090 (16 * (c + 1))).trans (congrArg _ (by omega))
  have e2 : p.carried c = p.auth0Rem ⟨c, hc⟩ := dif_pos hc
  rw [← e, (hs.carried c hc).2, e2, bv_srli_toNat, bv_ofNat_toNat_of_lt (by omega), Nat.div_div_eq_div_mul, dig_head p (by omega)]
  interval_cases c <;> rfl

theorem top_hi_dig (p : ParsedSig) (hp : Encodable p) (s : MachineState) (hs : PkIn s p) :
    s.getMem 0x1098#64 >>> 16 = BitVec.ofNat 64 ((smallDigits p).getD 9 0) := by
  have h1 := lt_of_lt_of_le hp.2.2.1 (show AUTH_TOP_HI * 2 ^ 80 ≤ 2 ^ 128 by decide)
  rw [show s.getMem 0x1098#64 = _ from hs.top.2, bv_srli_toNat, bv_ofNat_toNat_of_lt (by omega), Nat.div_div_eq_div_mul, dig_head p (by decide)]; rfl

theorem rem_step (p : ParsedSig) (hp : Encodable p) : ∀ i < 4, ∀ s, InvR p i s → ∃ t k, k ≤ 68 ∧ Steps signImage s k k t ∧ InvR p (i + 1) t ∧ Fr s t := by
  intro i hi s h
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hpc := h.pc; rw [if_pos hi] at hpc
  have hnd := h.sig.carried i hi
  have hA : ADDR_CARRY + BitVec.ofNat 64 (16 * (i + 1)) = BitVec.ofNat 64 (0x10a0 + 16 * i) := (bv_ofNat_add 0x1090 (16 * (i + 1))).trans (congrArg _ (by omega))
  rw [hA] at hnd
  obtain ⟨u, r1, up, ur, um, ub, u10, u11⟩ := ps_pair p 115 5 (by decide) rfl rfl rfl (jw 117) (jw 120) (ji 117 SG_PC_store_le_bytes) (ji 120 SG_PC_store_le_bytes) rfl rfl (by decide) rfl rfl (by decide)
    (by decide) s hpc (2511 + 13 * i) (by omega) (0x10a0 + 16 * i) (by omega) (by omega) (by omega) h.x10 h.x20 h.out
    (fun k hk => by rw [enc_rem p hi (by omega), hnd.1, ofNat_bit _ hk])
    (fun k hk => by rw [Nat.add_assoc, enc_rem p hi (by omega), hnd.2, ofNat_bit _ (by omega), Nat.testBit_div_two_pow, Nat.add_comm])
  have uF : Fr s u := fr_of_buf ur (by decide) um
  have u9 := (ur .x9 (by decide)).trans h.x9
  have u18 := (ur .x18 (by decide)).trans h.x18
  have u20 := (ur .x20 (by decide)).trans h.x20
  have r4 := blk b163 (by decide) u up (by
    simp only [Result.obligs, b163.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, u9, BitVec.add_zero, and_true]
    exact pkAcc (by rw [digA (by omega)]; omega) (by rw [digA (by omega)]; omega))
  set t := b163.res.toState u with ht
  have tr : RegsPreserved [.x9, .x20] u t := SymState.regsPreserved (by decide) u _
  have ea : Addr.eval u { base := some (E.reg Reg.x9), off := 0#64 } = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (10 + i)) := by
    dsimp only [Addr.eval, E.eval]; rw [u9, BitVec.add_zero]
  have tm := memEq_of_dig (s := u) (t := t) (k := 10 + i) (by omega) rfl fun x hx => by
    rw [ht, Result.toState_getMem]; dsimp only [b163.res]; rw [pkMem_cons_ne (by rw [ea]; exact hx)]; rfl
  have td : t.getMem (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (10 + i))) = BitVec.ofNat 64 ((smallDigits p).getD (10 + i) 0) := by
    rw [ht, Result.toState_getMem]; dsimp only [b163.res]; rw [pkMem_cons_eq ea.symm]
    dsimp only [E.eval]; rw [u11]; exact carried_hi_dig p hp hi s h.sig
  have tF : Fr s t := uF.trans (fr_of_dig tr (by decide) (by omega) tm)
  refine ⟨t, _, ?_, r1.trans r4, ⟨?_, tF.sig h.sig, ?_, ?_, (tr _ (by decide)).trans u18, tF.x19.trans h.x19, ?_,
    (h.mid.keep ur (by decide) (by decide) (by decide)).keep tr (by decide) (by decide) (by decide),
    ub.of_memEqOutside (by omega) tm (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; left; dsimp only; omega),
    (h.d0.buf (by decide) um).keep (by decide) tm (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; right; dsimp only; omega),
    ((h.d10.buf (by omega) um).keep (by omega) tm (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; right; dsimp only; omega)).snoc td,
    (h.d14.buf (by decide) um).keep (by decide) tm (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; left; dsimp only; omega),
    (h.d1.buf (by decide) um).keep (by decide) tm (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; left; dsimp only; omega)⟩, tF⟩
  · dsimp only [b163.res]; omega
  · simp only [ht, Result.toState_pc, b163.res, E.eval, BinOp.eval, CmpOp.eval, u20, u18]
    clear * - hi; revert i; decide
  · simp only [ht, Result.toState_getReg, b163.res, RegFile.get, E.eval, BinOp.eval, u9]
    rw [BitVec.add_assoc]; exact congrArg (ADDR_SMALL_DIGS + ·) (bv_ofNat_add (8 * (10 + i)) 8)
  · rw [tr .x10 (by decide), u10, show 2511 + 13 * i + (8 + 5) = 2511 + 13 * (i + 1) by omega]
  · simp only [ht, Result.toState_getReg, b163.res, RegFile.get, E.eval, BinOp.eval, u20]; exact bv_ofNat_add _ 16

/-! ### Top remainder, salt, middle bits, zeroed limbs -/

/-- Digit 15: nine salt bits. -/
theorem salt_digit (p : ParsedSig) : ((p.r.extractLsb' 64 33).setWidth 64 : Word) >>> 24 = BitVec.ofNat 64 ((smallDigits p).getD 15 0) := by
  have e : (smallDigits p).getD 15 0 = p.r.toNat / 2 ^ 88 := by rw [dig_head p (by decide)]; rfl
  have hr : p.r.toNat < 2 ^ 97 := p.r.isLt
  rw [e]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  omega

/-- State before the mixed-radix number is computed. -/
structure Ready (p : ParsedSig) (s : MachineState) : Prop where
  pc : s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 150)
  x8 : s.getReg .x8 = 0x50#64 + BitVec.ofNat 64 2600
  x19 : s.getReg .x19 = ADDR_SMALL_DIGS
  out : SigBytesAt s p 2600
  digs : SmallDigsAt s p
  limbs : LimbsAt s (List.replicate 40 0)

/-- `CODE_pack_sig[115..149]`. -/
theorem ps_salt (p : ParsedSig) (hp : Encodable p) (s0 : MachineState) (h0 : InvR p 0 s0) : ∃ t k, k ≤ 700 ∧ Steps signImage s0 k k t ∧ Ready p t ∧ Fr s0 t := by
  obtain ⟨s, k0, hk0, r0, h, sF⟩ := loop_run (Inv := InvR p) 4 68 (rem_step p hp) s0 h0
  -- top remainder
  obtain ⟨u, r1, up, ur, um, ub, u10, -, -⟩ := storeB p 2 b167 (by decide) (jw 127) (ji 127 SG_PC_store_le_bytes) rfl rfl (by decide) s h.pc
    (by simp only [Result.obligs, b167.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h.x20]; decide) ⟨rfl, rfl⟩ rfl rfl (fun _ => rfl) 2563 8
    (s.getMem 0x1090#64) h.x10
    (by simp only [Result.toState_getReg, b167.res, RegFile.get, E.eval, Addr.eval, h.x20]; rfl) rfl (by decide) (by decide) (by decide) h.out
    (fun k hk => by rw [enc_topbit p (by omega), h.sig.top.1, ofNat_bit _ (by omega)])
  have uF : Fr s u := fr_of_buf ur (by decide) um
  have uS := uF.sig h.sig
  have u20 := (ur .x20 (by decide)).trans h.x20
  obtain ⟨v, r2, vp, vr, vm, vb, v10, v11, -⟩ := storeB p 2 b171 (by decide) (jw 130) (ji 130 SG_PC_store_le_bytes) rfl rfl (by decide) u up
    (by simp only [Result.obligs, b171.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, u20]; decide) ⟨rfl, rfl⟩ rfl rfl (fun _ => rfl) 2571 2
    (u.getMem 0x1098#64) u10
    (by simp only [Result.toState_getReg, b171.res, RegFile.get, E.eval, Addr.eval, u20]; rfl) rfl (by decide) (by decide) (by decide) ub
    (fun k hk => by rw [show 8 * 2571 + k = 8 * 2563 + (64 + k) by omega, enc_topbit p (by omega), show u.getMem 0x1098#64 = _ from uS.top.2, ofNat_bit _ (by omega),
      Nat.testBit_div_two_pow, Nat.add_comm])
  have vF : Fr s v := uF.trans (fr_of_buf vr (by decide) vm)
  have v19 := vF.x19.trans h.x19
  have v20 := (vr .x20 (by decide)).trans u20
  -- digit 9
  have r3 := blk bDig9 (by decide) v vp (by simp only [Result.obligs, bDig9.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, v19]; decide)
  set w := bDig9.res.toState v with hw
  have wr : RegsPreserved [] v w := SymState.regsPreserved (by decide) v _
  have ea9 : Addr.eval v { base := some (E.reg Reg.x19), off := 72#64 } = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * 9) := by dsimp only [Addr.eval, E.eval]; rw [v19]
  have wm := memEq_of_dig (s := v) (t := w) (k := 9) (by decide) rfl fun x hx => by
    rw [hw, Result.toState_getMem]; dsimp only [bDig9.res]; rw [pkMem_cons_ne (by rw [ea9]; exact hx)]; rfl
  have wd9 : w.getMem (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * 9)) = BitVec.ofNat 64 ((smallDigits p).getD 9 0) := by
    rw [hw, Result.toState_getMem]; dsimp only [bDig9.res]; rw [pkMem_cons_eq ea9.symm]
    dsimp only [E.eval]; rw [v11]; exact top_hi_dig p hp u uS
  have wF : Fr s w := vF.trans (fr_of_dig wr (by decide) (by decide) wm)
  have wS := wF.sig h.sig
  have w10 : w.getReg .x10 = 0x50#64 + BitVec.ofNat 64 2573 := (wr .x10 (by decide)).trans v10
  have w19 : w.getReg .x19 = ADDR_SMALL_DIGS := wF.x19.trans h.x19
  have w20 : w.getReg .x20 = 0x10e0#64 := (wr .x20 (by decide)).trans v20
  have wM := ((h.mid.keep ur (by decide) (by decide) (by decide)).keep vr (by decide) (by decide) (by decide)).keep wr (by decide) (by decide) (by decide)
  have wD0 : Digs w p 0 15 := by
    have d0 := (((h.d0.buf (by decide) um).buf (by decide) vm).keep (by decide) wm (by decide)).snoc wd9
    have d10 := ((h.d10.buf (by decide) um).buf (by decide) vm).keep (by decide) wm (by decide)
    have d14 := ((h.d14.buf (by decide) um).buf (by decide) vm).keep (by decide) wm (by decide)
    intro k _ hk
    by_cases h10 : k < 10
    · exact d0 k (by omega) h10
    · by_cases h14 : k < 14
      · exact d10 k (by omega) h14
      · exact d14 k (by omega) hk
  have wD1 : Digs w p 16 185 := ((h.d1.buf (by decide) um).buf (by decide) vm).keep (by decide) wm (by decide)
  have wp : w.pc = PK 132 := rfl
  have wb := vb.of_memEqOutside (by decide) wm (by decide)
  clear_value w
  -- salt
  obtain ⟨x, r4, xp, xr, xm, xb, x10, -, -⟩ := storeB p 2 b179 (by decide) (jw 134) (ji 134 SG_PC_store_le_bytes) rfl rfl (by decide) w wp
    (by simp only [Result.obligs, b179.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, w20]; decide) ⟨rfl, rfl⟩ rfl rfl (fun _ => rfl) 2573 8
    (w.getMem ADDR_R97) w10
    (by simp only [Result.toState_getReg, b179.res, RegFile.get, E.eval, Addr.eval, w20]; rfl) rfl (by decide) (by decide) (by decide) wb
    (fun k hk => by rw [enc_saltbit p (by omega), wS.r0, BitVec.getLsbD_extractLsb', decide_eq_true (show k < 64 by omega), Bool.true_and, Nat.zero_add])
  have xF : Fr w x := fr_of_buf xr (by decide) xm
  have xS := xF.sig wS
  have x20 := (xr .x20 (by decide)).trans w20
  obtain ⟨y, r5, yp, yr, ym, yb, y10, y11, -⟩ := storeB p 2 b183 (by decide) (jw 137) (ji 137 SG_PC_store_le_bytes) rfl rfl (by decide) x xp
    (by simp only [Result.obligs, b183.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, x20]; decide) ⟨rfl, rfl⟩ rfl rfl (fun _ => rfl) 2581 3
    (x.getMem (ADDR_R97 + 8#64)) x10
    (by simp only [Result.toState_getReg, b183.res, RegFile.get, E.eval, Addr.eval, x20]; rfl) rfl (by decide) (by decide) (by decide) xb
    (fun k hk => by
      rw [show 8 * 2581 + k = 8 * 2573 + (64 + k) by omega, enc_saltbit p (by omega), xS.r1, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
        decide_eq_true (show k < 64 by omega), decide_eq_true (show k < 33 by omega), Bool.true_and, Bool.true_and])
  have yF : Fr w y := xF.trans (fr_of_buf yr (by decide) ym)
  have y19 : y.getReg .x19 = ADDR_SMALL_DIGS := yF.x19.trans w19
  -- digit 15
  have r5d := blk bDig15 (by decide) y yp (by simp only [Result.obligs, bDig15.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, y19]; decide)
  set y' := bDig15.res.toState y with hy'
  have y'r : RegsPreserved [] y y' := SymState.regsPreserved (by decide) y _
  have ea15 : Addr.eval y { base := some (E.reg Reg.x19), off := 120#64 } = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * 15) := by dsimp only [Addr.eval, E.eval]; rw [y19]
  have y'm := memEq_of_dig (s := y) (t := y') (k := 15) (by decide) rfl fun a ha => by
    rw [hy', Result.toState_getMem]; dsimp only [bDig15.res]; rw [pkMem_cons_ne (by rw [ea15]; exact ha)]; rfl
  have y'd15 : y'.getMem (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * 15)) = BitVec.ofNat 64 ((smallDigits p).getD 15 0) := by
    rw [hy', Result.toState_getMem]; dsimp only [bDig15.res]; rw [pkMem_cons_eq ea15.symm]
    dsimp only [E.eval]; rw [y11, xS.r1]; exact salt_digit p
  have y'F : Fr w y' := yF.trans (fr_of_dig y'r (by decide) (by decide) y'm)
  have y'M := ((wM.keep xr (by decide) (by decide) (by decide)).keep yr (by decide) (by decide) (by decide)).keep y'r (by decide) (by decide) (by decide)
  have y'10 : y'.getReg .x10 = 0x50#64 + BitVec.ofNat 64 2584 := (y'r .x10 (by decide)).trans y10
  have y'D : Digs y' p 0 185 := by
    have d0 := (((wD0.buf (by decide) xm).buf (by decide) ym).keep (by decide) y'm (by decide)).snoc y'd15
    have d1 := ((wD1.buf (by decide) xm).buf (by decide) ym).keep (by decide) y'm (by decide)
    intro k _ hk
    by_cases h16 : k < 16
    · exact d0 k (by omega) h16
    · exact d1 k (by omega) hk
  have y'p : y'.pc = PK 139 := rfl
  have y'b := yb.of_memEqOutside (by decide) y'm (by decide)
  clear_value y'
  -- middle bits
  obtain ⟨z, r6, zp, zr, zm, zb, z10, -, z12⟩ := storeB p 2 b187 (by decide) (jw 141) (ji 141 SG_PC_store_le_bytes) rfl rfl (by decide) y' y'p (by simp [Result.obligs, b187.res, Oblig.all]) ⟨rfl, rfl⟩ rfl rfl (fun _ => rfl)
    2584 8 (y'.getReg .x22) y'10
    (by simp only [Result.toState_getReg, b187.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero]) rfl (by decide) (by decide) (by decide) y'b
    (fun k hk => by rw [enc_midbit p (by omega), (y'M k (by omega)).1, decide_eq_true (by omega), Bool.true_and])
  have zM := y'M.keep zr (by decide) (by decide) (by decide)
  obtain ⟨c, r7, cp, cr, cm, cb, c10, -, -⟩ := storeB p 1 b191 (by decide) (jw 143) (ji 143 SG_PC_store_le_bytes) rfl rfl (by decide) z zp (by simp [Result.obligs, b191.res, Oblig.all]) ⟨rfl, rfl⟩ rfl rfl (fun _ => rfl)
    2592 8 (z.getReg .x23) z10
    (by simp only [Result.toState_getReg, b191.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero]) z12 (by decide) (by decide) (by decide) zb
    (fun k hk => by rw [show 8 * 2592 + k = 8 * 2584 + (64 + k) by omega, enc_midbit p (by omega), (zM k (by omega)).2.1, decide_eq_true (by omega), Bool.true_and])
  have cR : RegsPreserved callerClob y' c := zr.pcComp cr
  have cm' : MemEqOutside [(0x50, 0xb28)] y' c := zm.trans cm
  -- limbs
  have r8 := blk b195 (by decide) c cp (by simp [Result.obligs, b195.res, Oblig.all])
  set d := b195.res.toState c with hd
  have dr : RegsPreserved [.x5, .x6, .x8] c d := SymState.regsPreserved (by decide) c _
  have dm : ∀ b, d.getMem b = c.getMem b := fun _ => rfl
  have d8 : d.getReg .x8 = 0x50#64 + BitVec.ofNat 64 2600 := by simp only [hd, Result.toState_getReg, b195.res, RegFile.get, E.eval, BinOp.eval, c10]
  have cF : Fr s c := (wF.trans y'F).trans (fr_of_buf cR (by decide) cm')
  have c19 : c.getReg .x19 = ADDR_SMALL_DIGS := cF.x19.trans h.x19
  have d5 : d.getReg .x5 = 0x1800#64 := by simp only [hd, Result.toState_getReg, b195.res, RegFile.get, E.eval, BinOp.eval, c19]; rfl
  have d6 : d.getReg .x6 = 0x1940#64 := by simp only [hd, Result.toState_getReg, b195.res, RegFile.get, E.eval, BinOp.eval, c19]; rfl
  obtain ⟨t, r9, tp, tr, tz, tm⟩ := zeroLoop_spec (CodeAt.sub codeAt_SG_pack_sig 147 3 (by decide)) 0x1800 0x1940 (by decide) (by decide) (by decide) (by decide) 39 0x1800
    (by decide) le_rfl (by decide) d rfl d5 d6
  have dF : Fr s d := cF.trans (Fr.mk' dr (by decide) dm)
  refine ⟨t, _, ?_, (((((((((r0.trans r1).trans r2).trans r3).trans r4).trans r5).trans r5d).trans r6).trans r7).trans r8).trans r9, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · dsimp only [bDig9.res, bDig15.res, b195.res]; omega
  · rw [tp]; rfl
  · rw [tr .x8 (by decide), d8]
  · rw [tr .x19 (by decide), dF.x19, h.x19]
  · exact (cb.memEq dm).of_memEqOutside (by decide) tm (by decide)
  · intro k hk
    exact ((y'D.buf le_rfl cm').memEq dm).keep le_rfl tm (by decide) k (by omega) hk
  · refine ⟨rfl, ?_, fun i hi => ?_⟩
    · intro l hl; rw [List.eq_of_mem_replicate hl]; decide
    · have e : ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i) = BitVec.ofNat 64 (0x1800 + 8 * i) := bv_ofNat_add 0x1800 (8 * i)
      rw [e, tz _ (by omega) (by omega) (by omega), List.getD_replicate _ hi]
  · exact (sF.trans dF).trans ⟨tr.pcWeaken (by decide), tm.pcWeaken (by decide)⟩


private def eDInit : List (BitVec 32) := (CODE_pack_sig.drop 2).take 4
private def eDLoop : List (BitVec 32) := (CODE_pack_sig.drop 6).take 5
private def eI : List (BitVec 32) := (CODE_pack_sig.drop 173).take 4
private def eA : List (BitVec 32) := (CODE_pack_sig.drop 177).take 1
private def eN : List (BitVec 32) := (CODE_pack_sig.drop 179).take 2
private def eL : List (BitVec 32) := (CODE_pack_sig.drop 181).take 2
private def eJ : List (BitVec 32) := (CODE_pack_sig.drop 184).take 2
private def eR : List (BitVec 32) := (CODE_restore.drop 4).take 10
shrincs_block eDInitSym := symRun {} eDInit 0x1000#64 10
shrincs_block eDLoopSym := symRun {} eDLoop 0x1000#64 10
shrincs_block eISym := symRun {} eI 0x1000#64 10
shrincs_block eASym := symRun {} eA 0x1000#64 10
shrincs_block eNSym := symRun {} eN 0x1000#64 10
shrincs_block eLSym := symRun {} eL 0x1000#64 10
shrincs_block eJSym := symRun {} eJ 0x1000#64 2
shrincs_block eRSym := symRun {} eR 0x1000#64 20
private theorem eDIniti : allPcIndep eDInit = true := rfl
private theorem eDLoopi : allPcIndep eDLoop = true := rfl
private theorem eIi : allPcIndep eI = true := rfl
private theorem eAi : allPcIndep eA = true := rfl
private theorem eNi : allPcIndep eN = true := rfl
private theorem eLi : allPcIndep eL = true := rfl
private theorem eJi : allPcIndep eJ = true := rfl
private theorem eRi : allPcIndep eR = true := rfl

/-! ### Digits 0 to 8 (4-iteration copy loop for counters 0..3) -/

private theorem digs_loop (p : ParsedSig) : ∀ i ≤ 4, ∀ s,
    s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * (if i < 4 then 6 else 11)) →
    s.getReg .x5 = BitVec.ofNat 64 (0x1000 + 8 * i) →
    s.getReg .x7 = 0x1020#64 →
    s.getReg .x19 = BitVec.ofNat 64 (0x19e0 + 8 * i) →
    PkIn s p → Digs s p 0 i → Digs s p 4 9 →
    ∃ t, Steps signImage s (5 * (4 - i)) (5 * (4 - i)) t ∧
      t.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 11) ∧
      t.getReg .x19 = ADDR_SMALL_DIGS ∧
      RegsPreserved [.x5, .x6, .x19] s t ∧ MemEqOutside [(0x1800, 0x1fd0)] s t ∧ Digs t p 0 9 := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  suffices h : ∀ rem i, i + rem = 4 → ∀ s,
      s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * (if i < 4 then 6 else 11)) →
      s.getReg .x5 = BitVec.ofNat 64 (0x1000 + 8 * i) →
      s.getReg .x7 = 0x1020#64 →
      s.getReg .x19 = BitVec.ofNat 64 (0x19e0 + 8 * i) →
      PkIn s p → Digs s p 0 i → Digs s p 4 9 →
      ∃ t, Steps signImage s (5 * rem) (5 * rem) t ∧
        t.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 11) ∧
        t.getReg .x19 = ADDR_SMALL_DIGS ∧
        RegsPreserved [.x5, .x6, .x19] s t ∧ MemEqOutside [(0x1800, 0x1fd0)] s t ∧ Digs t p 0 9 by
    intro i hi; exact h (4 - i) i (by omega)
  intro rem; induction rem with
  | zero =>
    intro i hi s hpc _ _ h19 _ hd0 hd4
    have hi4 : i = 4 := by omega
    subst hi4
    refine ⟨s, Steps.refl _, hpc, h19, fun _ _ => rfl, fun _ _ => rfl, fun k _ hk => ?_⟩
    by_cases h4 : k < 4
    · exact hd0 k (by omega) h4
    · exact hd4 k (by omega) hk
  | succ rem' ih =>
    intro i hi s hpc h5 h7 h19 hs hd0 hd4
    have hi4 : i < 4 := by omega
    rw [if_pos hi4] at hpc
    have hsrc : BitVec.ofNat 64 (0x1000 + 8 * i) + 112#64 = ADDR_CTRS + BitVec.ofNat 64 (8 * i) :=
      (bv_ofNat_add (0x1000 + 8 * i) 112).trans ((congrArg _ (by omega)).trans (bv_ofNat_add 0x1070 (8 * i)).symm)
    have hdst : BitVec.ofNat 64 (0x19e0 + 8 * i) + 32#64 = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * i) :=
      (bv_ofNat_add (0x19e0 + 8 * i) 32).trans ((congrArg _ (by omega)).trans (bv_ofNat_add 0x1a00 (8 * i)).symm)
    have hsrcN : (ADDR_CTRS + BitVec.ofNat 64 (8 * i)).toNat = 0x1070 + 8 * i := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_CTRS]; omega
    have r1 := symRun_reloc eDLoopSym eDLoopi (CodeAt.sub codeAt_SG_pack_sig 6 5 (by decide)) s hpc
      (by dsimp only [Result.obligs, Oblig.all, eDLoopSym.res, Oblig.holds, Addr.eval, E.eval]
          rw [h5, h19, hsrc, hdst]
          exact ⟨pkAcc (by rw [digA (by omega)]; omega) (by rw [digA (by omega)]; omega),
                 pkAcc (by rw [hsrcN]; omega) (by rw [hsrcN]; omega)⟩)
    set u := eDLoopSym.res.st.toState s _ with hu
    have ur : RegsPreserved [.x5, .x6, .x19] s u := regsPreserved_of_sym rfl s _
    have ea : Addr.eval s { base := some (E.reg Reg.x19), off := 32#64 } = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * i) := by
      dsimp only [Addr.eval, E.eval]; rw [h19, hdst]
    have um := memEq_of_dig (s := s) (t := u) (k := i) (by omega) rfl fun x hx => by
      rw [hu, SymState.toState_getMem]; dsimp only [eDLoopSym.res]; rw [pkMem_cons_ne (by rw [ea]; exact hx)]; rfl
    have um' : MemEqOutside [(0x1800, 0x1fd0)] s u := um.pcWeaken fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨(0x1800, 0x1fd0), List.mem_singleton.2 rfl, by dsimp only; omega, by dsimp only; omega⟩
    have ud : u.getMem (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 ((smallDigits p).getD i 0) := by
      rw [hu, SymState.toState_getMem]; dsimp only [eDLoopSym.res]; rw [pkMem_cons_eq ea.symm]
      dsimp only [E.eval, Addr.eval, BinOp.eval]; rw [h5, hsrc, dig_head p (by omega)]
      have hctr := hs.ctr ⟨i, hi4⟩
      interval_cases i <;> exact hctr
    have u5 : u.getReg .x5 = BitVec.ofNat 64 (0x1000 + 8 * (i + 1)) := by
      rw [hu, SymState.toState_getReg]; dsimp only [eDLoopSym.res, RegFile.get, E.eval, BinOp.eval]; rw [h5]; exact bv_ofNat_add _ 8
    have u19 : u.getReg .x19 = BitVec.ofNat 64 (0x19e0 + 8 * (i + 1)) := by
      rw [hu, SymState.toState_getReg]; dsimp only [eDLoopSym.res, RegFile.get, E.eval, BinOp.eval]; rw [h19]; exact bv_ofNat_add _ 8
    have up : u.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * (if i + 1 < 4 then 6 else 11)) := by
      rw [hu, SymState.toState_pc]; dsimp only [eDLoopSym.res]
      have hlt : CmpOp.eval .ltu (s.getReg .x5 + 8#64) (s.getReg .x7) = decide (i + 1 < 4) := by
        dsimp only [CmpOp.eval]; rw [h5, h7, bv_ofNat_add, BitVec.ult, bv_ofNat_toNat_of_lt (by omega), show (0x1020#64 : Word).toNat = 0x1020 from rfl]
        exact decide_eq_decide.2 (by omega)
      by_cases h1 : i + 1 < 4
      · rw [pkIte_true (by dsimp only [E.eval, BinOp.eval]; rw [hlt]; exact decide_eq_true h1), if_pos h1]
        dsimp only [E.eval]; exact bv_reloc_off _ _ _ _ rfl
      · rw [pkIte_false (by dsimp only [E.eval, BinOp.eval]; rw [hlt]; exact decide_eq_false h1), if_neg h1]
        dsimp only [E.eval]; exact bv_reloc_off _ _ _ _ rfl
    obtain ⟨t, r2, tp, t19, tr, tm, td'⟩ := ih (i + 1) (by omega) u up u5 ((ur .x7 (by decide)).trans h7) u19
      (pkIn_of_memEqOutside hs um' (by decide) (by decide))
      ((hd0.keep (by omega) um (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; right; dsimp only; omega)).snoc ud)
      (hd4.keep (by decide) um (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; left; dsimp only; omega))
    exact ⟨t, Steps.of_eq (r1.trans r2) (by dsimp only [eDLoopSym.res]; omega) (by dsimp only [eDLoopSym.res]; omega),
      tp, t19, ur.pcComp tr, um'.trans tm, td'⟩

theorem ps_digs (p : ParsedSig) (s : MachineState) (hpc : s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 2)) (hs : PkIn s p) (hn : Digs s p 4 9) :
    ∃ t, Steps signImage s 24 24 t ∧ t.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 11) ∧ t.getReg .x19 = ADDR_SMALL_DIGS ∧
      RegsPreserved [.x5, .x6, .x7, .x19] s t ∧ MemEqOutside [(0x1800, 0x1fd0)] s t ∧ Digs t p 0 9 := by
  have r1 := symRun_reloc eDInitSym eDIniti (CodeAt.sub codeAt_SG_pack_sig 2 4 (by decide)) s hpc (by trivial)
  set u := eDInitSym.res.st.toState s _ with hu
  have ur : RegsPreserved [.x5, .x7, .x19] s u := regsPreserved_of_sym rfl s _
  have um : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have uS : PkIn u p := pkIn_of_memEqOutside (rs := []) hs (fun a _ => um a) (by decide) (by decide)
  obtain ⟨t, r2, tp, t19, tr, tm, td⟩ := digs_loop p 0 (by decide) u
    (by rw [hu, SymState.toState_pc]; dsimp only [eDInitSym.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl)
    rfl rfl rfl uS (fun k h1 h2 => absurd h1 (by omega)) (hn.memEq um)
  exact ⟨t, Steps.of_eq (r1.trans r2) (by dsimp only [eDInitSym.res]) (by dsimp only [eDInitSym.res]),
    tp, t19, (ur.pcWeaken (by decide)).pcComp (tr.pcWeaken (by decide)), fun a ha => (tm a ha).trans (um a), td⟩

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

theorem enc_limb {p : ParsedSig} {ls : List Nat} (hl : ls.length = 40) (hok : FracCodec.LimbsOK ls)
    (hv : FracCodec.ofLimbs ls = FracCodec.encode smallRad (smallDigits p)) {i k : Nat} (hk : k < 32) (h : 32 * i + k < 1272) :
    (encodeSig p).getLsbD (8 * (2600 + 4 * i) + k) = (BitVec.ofNat 64 (ls.getD i 0)).getLsbD k := by
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, -⟩ := offs
  rw [bits_encode p (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    show 8 * (2600 + 4 * i) + k - OFF_SMALL = 32 * i + k by omega, ← hv, ofLimbs_testBit ls hok i k (by omega) hk, ofNat_bit _ (by omega)]

structure InvL (p : ParsedSig) (ls : List Nat) (i : Nat) (s : MachineState) : Prop where
  pc : s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * (if i < 39 then 177 else 181))
  x9 : s.getReg .x9 = ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i)
  x10 : s.getReg .x10 = 0x50#64 + BitVec.ofNat 64 (2600 + 4 * i)
  x12 : s.getReg .x12 = 4#64
  x18 : s.getReg .x18 = 0x1938#64
  out : SigBytesAt s p (2600 + 4 * i)
  limbs : LimbsAt s ls

theorem limbA {i : Nat} (h : i < 40) : (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i)).toNat = 0x1800 + 8 * i := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SMALL_LIMBS]; omega

theorem LimbsAt.buf {s t : MachineState} {ls : List Nat} (h : LimbsAt s ls) (hm : MemEqOutside [(0x50, 0xb28)] s t) : LimbsAt t ls :=
  ⟨h.1, h.2.1, fun i hi => (hm _ fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; right; rw [limbA hi]; dsimp only; omega).trans (h.2.2 i hi)⟩

private theorem limb_step (p : ParsedSig) (ls : List Nat) (hv : FracCodec.ofLimbs ls = FracCodec.encode smallRad (smallDigits p)) :
    ∀ i < 39, ∀ s, InvL p ls i s → ∃ t k, k ≤ 25 ∧ Steps signImage s k k t ∧ InvL p ls (i + 1) t ∧ Fr s t := by
  intro i hi s h
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hpc := h.pc; rw [if_pos hi] at hpc
  have r1 := symRun_reloc eASym eAi (CodeAt.sub codeAt_SG_pack_sig 177 1 (by decide)) s hpc
    (by dsimp only [Result.obligs, Oblig.all, eASym.res, Oblig.holds, Addr.eval, E.eval]
        rw [h.x9, BitVec.add_zero]; exact pkAcc (by rw [limbA (by omega)]; omega) (by rw [limbA (by omega)]; omega))
  set u := eASym.res.st.toState s _ with hu
  have ur : RegsPreserved [.x11] s u := regsPreserved_of_sym rfl s _
  have um : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  obtain ⟨v, r2, vp, vr, vm, vb, v10, -, v12⟩ := ps_store p 178 (jw 178) (ji 178 SG_PC_store_le_bytes) rfl rfl (by decide) u
    (by rw [hu, SymState.toState_pc]; dsimp only [eASym.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl) (2600 + 4 * i) 4 (BitVec.ofNat 64 (ls.getD i 0))
    (by decide) (by decide) (by omega) ((ur .x10 (by decide)).trans h.x10)
    (by rw [hu, SymState.toState_getReg]; dsimp only [eASym.res, RegFile.get, E.eval]; rw [h.x9]; exact h.limbs.2.2 i (by omega))
    ((ur .x12 (by decide)).trans h.x12) (h.out.memEq um)
    (fun k hk => enc_limb h.limbs.1 h.limbs.2.1 hv hk (by omega))
  have vr' : RegsPreserved callerClob s v := (ur.pcWeaken (by decide)).pcComp vr
  have v9 := (vr' .x9 (by decide)).trans h.x9
  have r3 := symRun_reloc eNSym eNi (CodeAt.sub codeAt_SG_pack_sig 179 2 (by decide)) v vp (by trivial)
  set t := eNSym.res.st.toState v _ with ht
  have tr : RegsPreserved [.x9] v t := regsPreserved_of_sym rfl v _
  have tm : ∀ a, t.getMem a = v.getMem a := SymState.memEq_of_nil rfl v _
  have h9 : ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i) + 8#64 = ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * (i + 1)) := by
    rw [BitVec.add_assoc]; exact congrArg (ADDR_SMALL_LIMBS + ·) (bv_ofNat_add (8 * i) 8)
  refine ⟨t, _, by decide, (r1.trans r2).trans r3, ⟨?_, ?_, ?_, (tr .x12 (by decide)).trans v12, ?_, vb.memEq tm, ((h.limbs.of_memEq um).buf vm).of_memEq tm⟩,
    (Fr.mk' ur (by decide) um).trans ((fr_of_buf vr (by decide) vm).trans (Fr.mk' tr (by decide) tm))⟩
  · rw [ht, SymState.toState_pc]; dsimp only [eNSym.res]
    have hc : CmpOp.eval .ltu (v.getReg .x9 + 8#64) (v.getReg .x18) = decide (i + 1 < 39) := by
      dsimp only [CmpOp.eval]; rw [v9, vr' .x18 (by decide), h.x18, h9, BitVec.ult, limbA (by omega)]
      exact decide_eq_decide.2 (by show _ < 0x1938 ↔ _; omega)
    by_cases h6 : i + 1 < 39
    · rw [pkIte_true (by dsimp only [E.eval, BinOp.eval]; rw [hc]; exact decide_eq_true h6), if_pos h6]; dsimp only [E.eval]; exact bv_reloc_off _ _ _ _ rfl
    · rw [pkIte_false (by dsimp only [E.eval, BinOp.eval]; rw [hc]; exact decide_eq_false h6), if_neg h6]; dsimp only [E.eval]; exact bv_reloc_off _ _ _ _ rfl
  · rw [ht, SymState.toState_getReg]; dsimp only [eNSym.res, RegFile.get, E.eval, BinOp.eval]; rw [v9, h9]
  · rw [tr .x10 (by decide), v10, show 2600 + 4 * i + 4 = 2600 + 4 * (i + 1) by omega]
  · rw [tr .x18 (by decide), vr' .x18 (by decide), h.x18]

/-- `CODE_pack_sig[173..183]`. -/
theorem ps_limbs (p : ParsedSig) (ls : List Nat) (hv : FracCodec.ofLimbs ls = FracCodec.encode smallRad (smallDigits p)) (s : MachineState)
    (hpc : s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 173)) (h8 : s.getReg .x8 = 0x50#64 + BitVec.ofNat 64 2600)
    (h19 : s.getReg .x19 = ADDR_SMALL_DIGS) (hb : SigBytesAt s p 2600) (hl : LimbsAt s ls) :
    ∃ t k, k ≤ 1080 ∧ Steps signImage s k k t ∧ t.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 184) ∧ SigBytesAt t p 2759 ∧ Fr s t := by
  have r1 := symRun_reloc eISym eIi (CodeAt.sub codeAt_SG_pack_sig 173 4 (by decide)) s hpc (by trivial)
  set u := eISym.res.st.toState s _ with hu
  have ur : RegsPreserved [.x9, .x10, .x12, .x18] s u := regsPreserved_of_sym rfl s _
  have um : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  obtain ⟨v, k, hk, r2, h, vF⟩ := loop_run (Inv := InvL p ls) 39 25 (limb_step p ls hv) u
    ⟨by rw [hu, SymState.toState_pc]; dsimp only [eISym.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl,
     by rw [hu, SymState.toState_getReg]; dsimp only [eISym.res, RegFile.get, E.eval, BinOp.eval]; rw [h19]; rfl,
     by rw [hu, SymState.toState_getReg]; dsimp only [eISym.res, RegFile.get, E.eval, BinOp.eval]; rw [h8],
     rfl,
     by rw [hu, SymState.toState_getReg]; dsimp only [eISym.res, RegFile.get, E.eval, BinOp.eval]; rw [h19]; rfl,
     hb.memEq um, hl.of_memEq um⟩
  have r3 := symRun_reloc eLSym eLi (CodeAt.sub codeAt_SG_pack_sig 181 2 (by decide)) v h.pc
    (by dsimp only [Result.obligs, Oblig.all, eLSym.res, Oblig.holds, Addr.eval, E.eval]; rw [h.x9]; decide)
  set w := eLSym.res.st.toState v _ with hw
  have wr : RegsPreserved [.x11, .x12] v w := regsPreserved_of_sym rfl v _
  have wm : ∀ a, w.getMem a = v.getMem a := SymState.memEq_of_nil rfl v _
  obtain ⟨t, r4, tp, tr, tm, tb, -, -, -⟩ := ps_store p 183 (jw 183) (ji 183 SG_PC_store_le_bytes) rfl rfl (by decide) w
    (by rw [hw, SymState.toState_pc]; dsimp only [eLSym.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl) (2600 + 4 * 39) 3 (BitVec.ofNat 64 (ls.getD 39 0))
    (by decide) (by decide) (by omega) ((wr .x10 (by decide)).trans h.x10)
    (by rw [hw, SymState.toState_getReg]; dsimp only [eLSym.res, RegFile.get, E.eval]; rw [h.x9]; exact h.limbs.2.2 39 (by omega)) rfl (h.out.memEq wm)
    (fun k hk => enc_limb h.limbs.1 h.limbs.2.1 hv (by omega) (by omega))
  exact ⟨t, _, by dsimp only [eISym.res, eLSym.res]; omega, ((r1.trans r2).trans r3).trans r4, tp, tb,
    ((Fr.mk' ur (by decide) um).trans vF).trans ((Fr.mk' wr (by decide) wm).trans (fr_of_buf tr (by decide) tm))⟩

/-! ### Prologue and return -/

/-- Registers saved at `N`. -/
def Saved (s t : MachineState) (N : Nat) : Prop :=
  t.getMem (BitVec.ofNat 64 (N + 0)) = s.getReg .x1 ∧
  t.getMem (BitVec.ofNat 64 (N + 8)) = s.getReg .x8 ∧
  t.getMem (BitVec.ofNat 64 (N + 16)) = s.getReg .x9 ∧
  t.getMem (BitVec.ofNat 64 (N + 24)) = s.getReg .x18 ∧
  t.getMem (BitVec.ofNat 64 (N + 32)) = s.getReg .x19 ∧
  t.getMem (BitVec.ofNat 64 (N + 40)) = s.getReg .x20 ∧
  t.getMem (BitVec.ofNat 64 (N + 48)) = s.getReg .x21 ∧
  t.getMem (BitVec.ofNat 64 (N + 56)) = s.getReg .x22 ∧
  t.getMem (BitVec.ofNat 64 (N + 64)) = s.getReg .x23

theorem sp_adr {x : Word} {N : Nat} (hx : x = BitVec.ofNat 64 (N + 80)) (o : Nat) (c : Word) (hc : BitVec.ofNat 64 80 + c = BitVec.ofNat 64 o) :
    x + c = BitVec.ofNat 64 (N + o) := by rw [hx, ← bv_ofNat_add, BitVec.add_assoc, hc, bv_ofNat_add]

theorem ps_prologue (s : MachineState) (hpc : s.pc = SG_PC_pack_sig) (N : Nat) (hN8 : N % 8 = 0) (hN : N + 80 ≤ 0x1000000)
    (hx : s.getReg .x2 = BitVec.ofNat 64 (N + 80)) :
    ∃ t, Steps signImage s 12 12 t ∧ t.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 2) ∧ t.getReg .x2 = BitVec.ofNat 64 N ∧
      RegsPreserved [.x2, .x29] s t ∧ MemEqOutside [(N, N + 80)] s t ∧ Saved s t N := by
  -- `addi sp, sp, -80; jal t4, save + 16` (`SgSave`): the shared save block stores `s7 .. s0, ra`.
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  obtain ⟨t, st, tp, t2, tr, ts, tm⟩ := SgSave.pro_spec (CodeAt.sub codeAt_SG_pack_sig 0 2 (by decide +kernel)) 4 (by decide)
    0xfb0#12 0x1fff20#21 ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ (by decide) s (hpc.trans (by decide)) N
    (SgSave.sp_sub 80 _ hx (by decide) (by decide) (by omega)) hN8 (by rw [hms]; omega)
  refine ⟨t, st, tp.trans (by decide), t2, fun r hr => tr r (by rintro rfl; exact hr (by decide)) (by rintro rfl; exact hr (by decide)),
    SgSave.save_out (by omega) tm 80 (by decide), ?_⟩
  exact ⟨SgSave.slot_at ts 12 0 (by decide) (by decide) rfl, SgSave.slot_at ts 11 8 (by decide) (by decide) rfl,
    SgSave.slot_at ts 10 16 (by decide) (by decide) rfl, SgSave.slot_at ts 9 24 (by decide) (by decide) rfl,
    SgSave.slot_at ts 8 32 (by decide) (by decide) rfl, SgSave.slot_at ts 7 40 (by decide) (by decide) rfl,
    SgSave.slot_at ts 6 48 (by decide) (by decide) rfl, SgSave.slot_at ts 5 56 (by decide) (by decide) rfl,
    SgSave.slot_at ts 4 64 (by decide) (by decide) rfl⟩

/-- `restore_s7`. -/
theorem ps_restore (s0 s : MachineState) (hpc : s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 184)) (N : Nat) (hN8 : N % 8 = 0) (hN : N + 80 ≤ 0x1000000)
    (hx : s.getReg .x2 = BitVec.ofNat 64 N) (hs : Saved s0 s N) (h0 : s0.getReg .x2 = BitVec.ofNat 64 (N + 80))
    (hr : RegsPreserved (.x2 :: .x19 :: bodyClob) s0 s) :
    ∃ t, Steps signImage s 13 13 t ∧ t.pc = s0.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved callerClob s0 t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hA : ∀ o ≤ 64, o % 8 = 0 → accessValid (BitVec.ofNat 64 (N + o)) 8 = true := fun o ho h8 => by
    have : (BitVec.ofNat 64 (N + o)).toNat = N + o := bv_ofNat_toNat_of_lt (by omega)
    exact pkAcc (by rw [this]; omega) (by rw [this]; omega)
  have r1 := symRun_reloc eJSym eJi (CodeAt.sub codeAt_SG_pack_sig 184 2 (by decide)) s hpc (by trivial)
  set u := eJSym.res.st.toState s _ with hu
  have ur : RegsPreserved [.x5] s u := regsPreserved_of_sym rfl s _
  have um : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have u2 := (ur .x2 (by decide)).trans hx
  have u5 : u.getReg .x5 = BitVec.ofNat 64 (N + 80) := by
    rw [hu, SymState.toState_getReg]; dsimp only [eJSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hx]; exact bv_ofNat_add N 80
  have up : u.pc = SG_PC_restore + BitVec.ofNat 64 (4 * 4) := by rw [hu, SymState.toState_pc]; dsimp only [eJSym.res, E.eval]; rfl
  have b0 : u.getReg .x2 + 0#64 = BitVec.ofNat 64 (N + 0) := by rw [u2]; exact bv_ofNat_add N 0
  have b8 : u.getReg .x2 + 8#64 = BitVec.ofNat 64 (N + 8) := by rw [u2]; exact bv_ofNat_add N 8
  have b16 : u.getReg .x2 + 16#64 = BitVec.ofNat 64 (N + 16) := by rw [u2]; exact bv_ofNat_add N 16
  have b24 : u.getReg .x2 + 24#64 = BitVec.ofNat 64 (N + 24) := by rw [u2]; exact bv_ofNat_add N 24
  have b32 : u.getReg .x2 + 32#64 = BitVec.ofNat 64 (N + 32) := by rw [u2]; exact bv_ofNat_add N 32
  have b40 : u.getReg .x2 + 40#64 = BitVec.ofNat 64 (N + 40) := by rw [u2]; exact bv_ofNat_add N 40
  have b48 : u.getReg .x2 + 48#64 = BitVec.ofNat 64 (N + 48) := by rw [u2]; exact bv_ofNat_add N 48
  have b56 : u.getReg .x2 + 56#64 = BitVec.ofNat 64 (N + 56) := by rw [u2]; exact bv_ofNat_add N 56
  have b64 : u.getReg .x2 + 64#64 = BitVec.ofNat 64 (N + 64) := by rw [u2]; exact bv_ofNat_add N 64
  have r2 := symRun_reloc eRSym eRi (CodeAt.sub codeAt_SG_restore 4 10 (by decide)) u up
    (by dsimp only [Result.obligs, Oblig.all, eRSym.res, Oblig.holds, Addr.eval, E.eval]
        rw [b0, b8, b16, b24, b32, b40, b48, b56, b64]
        exact ⟨hA 0 (by decide) rfl, hA 8 (by decide) rfl, hA 16 (by decide) rfl, hA 24 (by decide) rfl, hA 32 (by decide) rfl, hA 40 (by decide) rfl,
          hA 48 (by decide) rfl, hA 56 (by decide) rfl, hA 64 (by decide) rfl⟩)
  set v := eRSym.res.st.toState u _ with hv
  have vr : RegsPreserved [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23] u v := regsPreserved_of_sym rfl u _
  have vm : ∀ a, v.getMem a = u.getMem a := SymState.memEq_of_nil rfl u _
  have vp : v.pc = SG_PC_restore + BitVec.ofNat 64 (4 * 14) := by rw [hv, SymState.toState_pc]; dsimp only [eRSym.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  obtain ⟨m0, m8, m16, m24, m32, m40, m48, m56, m64⟩ := hs
  have v0 : v.getReg .x1 = s0.getReg .x1 := by
    rw [hv, SymState.toState_getReg]; dsimp only [eRSym.res, RegFile.get, E.eval]; rw [u2, um]; exact m0
  have v8 : v.getReg .x8 = s0.getReg .x8 := by
    rw [hv, SymState.toState_getReg]; dsimp only [eRSym.res, RegFile.get, E.eval, BinOp.eval]; rw [b8, um]; exact m8
  have v16 : v.getReg .x9 = s0.getReg .x9 := by
    rw [hv, SymState.toState_getReg]; dsimp only [eRSym.res, RegFile.get, E.eval, BinOp.eval]; rw [b16, um]; exact m16
  have v24 : v.getReg .x18 = s0.getReg .x18 := by
    rw [hv, SymState.toState_getReg]; dsimp only [eRSym.res, RegFile.get, E.eval, BinOp.eval]; rw [b24, um]; exact m24
  have v32 : v.getReg .x19 = s0.getReg .x19 := by
    rw [hv, SymState.toState_getReg]; dsimp only [eRSym.res, RegFile.get, E.eval, BinOp.eval]; rw [b32, um]; exact m32
  have v40 : v.getReg .x20 = s0.getReg .x20 := by
    rw [hv, SymState.toState_getReg]; dsimp only [eRSym.res, RegFile.get, E.eval, BinOp.eval]; rw [b40, um]; exact m40
  have v48 : v.getReg .x21 = s0.getReg .x21 := by
    rw [hv, SymState.toState_getReg]; dsimp only [eRSym.res, RegFile.get, E.eval, BinOp.eval]; rw [b48, um]; exact m48
  have v56 : v.getReg .x22 = s0.getReg .x22 := by
    rw [hv, SymState.toState_getReg]; dsimp only [eRSym.res, RegFile.get, E.eval, BinOp.eval]; rw [b56, um]; exact m56
  have v64 : v.getReg .x23 = s0.getReg .x23 := by
    rw [hv, SymState.toState_getReg]; dsimp only [eRSym.res, RegFile.get, E.eval, BinOp.eval]; rw [b64, um]; exact m64
  have v2 : v.getReg .x2 = s0.getReg .x2 := by rw [hv, SymState.toState_getReg]; dsimp only [eRSym.res, RegFile.get, E.eval]; rw [u5, h0]
  have r3 := Steps.of_ret codeAt_SG_restore 14 rfl v vp
  refine ⟨_, (r1.trans r2).trans r3, by rw [← v0]; rfl, fun r h => ?_, fun a => by rw [MachineState.getMem_setPC, vm, um]⟩
  rw [MachineState.getReg_setPC]
  by_cases h1 : r ∈ [Reg.x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · rw [vr r (by revert h h1; cases r <;> decide), ur r (by revert h h1; cases r <;> decide), hr r (by revert h h1; cases r <;> decide)]

theorem readBuffer_of_sigBytesAt {t : MachineState} {p : ParsedSig} (hsig : SigBytesAt t p 2759) : readBuffer t 80 S_BYTES = encodeSig p := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hi' : i < 8 * 2759 := hi
  rw [readBuffer_getLsbD t 80 S_BYTES i hi, ← bv_ofNat_add, show BitVec.ofNat 64 80 + BitVec.ofNat 64 (i / 8) = 0x50#64 + BitVec.ofNat 64 (i / 8) from rfl,
    hsig (i / 8) (by omega), BitVec.getLsbD_extractLsb', decide_eq_true (Nat.mod_lt i (by decide)), Bool.true_and, show 8 * (i / 8) + i % 8 = i by omega]

/-! ### The whole routine -/

/-- **`pack_sig` writes `encodeSig p`.** -/
theorem packSig : PackSpec := by
  intro s p nds gd hpc hp hmk hhi hstr hro hsig hdg hsp hhs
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
  obtain ⟨h8, hlo, -⟩ := hsp
  have hhi' : (s.getReg .x2).toNat ≤ 0xffe7f0 := hhs
  have hlo' : 0x118000 + 80 ≤ (s.getReg .x2).toNat := le_trans (by decide) hlo
  obtain ⟨N, hN⟩ : ∃ N, (s.getReg .x2).toNat = N + 80 := ⟨(s.getReg .x2).toNat - 80, by omega⟩
  have hx : s.getReg .x2 = BitVec.ofNat 64 (N + 80) := by rw [← hN, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hstk : stk s 80 = (N, N + 80) := by unfold stk; rw [hN, Nat.add_sub_cancel]
  obtain ⟨a, r1, ap, a2, ar, am, as⟩ := ps_prologue s hpc N (by omega) (by omega) hx
  have aS : PkIn a p := pkIn_of_memEqOutside sS am (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; left; dsimp only; omega)
    (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; left; dsimp only; omega)
  have aO : RodataAt a := rodataAt_of_memEqOutside hro am (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; show N + 80 ≤ 0xfffa70; omega)
  have aN : NdIn a nds gd.pos := ndIn_of_memEqOutside sN am (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; left; dsimp only; omega)
    (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; left; dsimp only; omega)
  have aD : Digs a p 4 9 := sD.keep (by decide) am (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; right; dsimp only; omega)
  obtain ⟨b, r2, bp, b19, br, bm, bd⟩ := ps_digs p a ap aS aD
  obtain ⟨c, kc, hkc, r3, cI, cF⟩ := ps_chains p b bp (pkIn_of_memEqOutside aS bm (by decide) (by decide)) b19 bd
  obtain ⟨d, kd, hkd, r4, dI, dF⟩ := ps_nodes hin hhN c cI (cF.nd (ndIn_of_memEqOutside aN bm (by decide) (by decide))) (cF.ro (rodataAt_of_memEqOutside aO bm (by decide)))
  obtain ⟨e, ke, hke, r5, eI, eF⟩ := ps_bits hstr d dI
  obtain ⟨f, kf, hkf, r6, fI, fF⟩ := ps_salt p hp e eI
  have bf : Fr b f := ((cF.trans dF).trans eF).trans fF
  obtain ⟨ls, g, kg, cg, hkg, hcg, r7, gp, gr, gm, gl, gv⟩ := ps_horner_spec p hp f fI.pc (bf.ro (rodataAt_of_memEqOutside aO bm (by decide))) fI.digs fI.limbs fI.x19
  have gF : Fr f g := ⟨gr.pcWeaken (by decide), gm.pcWeaken (by decide)⟩
  obtain ⟨h, kh, hkh, r8, hp', hb, hF⟩ := ps_limbs p ls gv g gp ((gr .x8 (by decide)).trans fI.x8) ((gr .x19 (by decide)).trans fI.x19) (fI.out.of_memEqOutside (by decide) gm (by decide)) gl
  have bh : Fr b h := (bf.trans gF).trans hF
  have ah : MemEqOutside bodyRange a h := (bm.pcWeaken (by decide)).trans bh.2
  have far : ∀ o ≤ 64, h.getMem (BitVec.ofNat 64 (N + o)) = a.getMem (BitVec.ofNat 64 (N + o)) := fun o ho => ah _ fun r hr => by
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp only [bodyRange, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> (right; dsimp only; omega)
  have hS : Saved s h N := by
    obtain ⟨m0, m8, m16, m24, m32, m40, m48, m56, m64⟩ := as
    exact ⟨(far 0 (by decide)).trans m0, (far 8 (by decide)).trans m8, (far 16 (by decide)).trans m16, (far 24 (by decide)).trans m24, (far 32 (by decide)).trans m32,
      (far 40 (by decide)).trans m40, (far 48 (by decide)).trans m48, (far 56 (by decide)).trans m56, (far 64 (by decide)).trans m64⟩
  obtain ⟨t, r9, tp, tr, tm⟩ := ps_restore s h hp' N (by omega) (by omega) ((bh.1 .x2 (by decide)).trans ((br .x2 (by decide)).trans a2)) hS hx
    (((ar.pcWeaken (by decide)).pcComp (br.pcWeaken (by decide))).pcComp (bh.1.pcWeaken (by decide)))
  refine ⟨t, _, _, ?_, ?_, (((((((r1.trans r2).trans r3).trans r4).trans r5).trans r6).trans r7).trans r8).trans r9, ⟨tp, tr, ?_⟩,
    readBuffer_of_sigBytesAt (hb.memEq tm)⟩
  · omega
  · omega
  · rw [hstk]; intro x hx
    rw [tm, ah x fun r hr => hx r (by revert hr; simp only [bodyRange, List.mem_cons, List.not_mem_nil, or_false]; tauto), am x fun r hr => hx r (by
      simp only [List.mem_singleton] at hr; subst hr; simp)]

end ShrincsGolfCandidate.S2769.Machine.PackP
