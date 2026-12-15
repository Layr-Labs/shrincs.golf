-- PiHiker, modified 2026-12-15. Prove the same stack accesses in the order of the new restore code.
-- Based on @abhay, Layr-Labs/shrincs.golf PR 925,
-- 649d9f9df4ce746c269b46f653a196a5ae3f8326 (Apache-2.0).
-- Modified 2026-12-15 (second follow-up entry): the four filler words before the return now write t0 (frame lemma adjusted).
import ShrincsGolfCandidate.Match.Machine.PackBody

/-! # `pack_sig`: bit string, remainders, salt, limbs to bytes, prologue and return (`CODE_pack_sig[137..244]`) -/

namespace ShrincsGolfCandidate.S2769.Machine.PackP

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bind2
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.LeafByteSpecs
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm ShrincsGolfCandidate.S2769.Machine.HybridSafe
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

open ShrincsGolfCandidate.S2769.Machine.PathP (sh_lt)

/-! ### Bits of the encoding -/

theorem ofNat_bit (x : Nat) {k : Nat} (h : k < 64) : (BitVec.ofNat 64 x).getLsbD k = x.testBit k := by
  rw [BitVec.getLsbD_ofNat, decide_eq_true h, Bool.true_and]
theorem enc_rem (p : ParsedSig) {c k : Nat} (hc : c < 4) (hk : k < 105) : (encodeSig p).getLsbD (20076 + 105 * c + k) = (p.carried c).testBit k := by
  obtain ⟨o1, o2, o3, o4, -⟩ := offs
  have o10 := off_bit
  rw [bits_encode p (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), show (20076 + 105 * c + k - OFF_CARRY) / 105 = c by omega,
    show (20076 + 105 * c + k - OFF_CARRY) % 105 = k by omega]
theorem enc_topbit (p : ParsedSig) {k : Nat} (hk : k < 80) : (encodeSig p).getLsbD (8 * 2562 + k) = p.authTopRem.testBit k := by
  obtain ⟨o1, o2, o3, o4, o5, -⟩ := offs
  have o10 := off_bit
  rw [bits_encode p (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), show 8 * 2562 + k - OFF_TOP = k by omega]
theorem enc_saltbit (p : ParsedSig) {k : Nat} (hk : k < 88) : (encodeSig p).getLsbD (8 * 2572 + k) = p.r.getLsbD k := by
  obtain ⟨o1, o2, o3, o4, o5, o6, -⟩ := offs
  have o10 := off_bit
  rw [bits_encode p (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
    show 8 * 2572 + k - OFF_SALT = k by omega]
theorem enc_midbit (p : ParsedSig) {k : Nat} (hk : k < 128) : (encodeSig p).getLsbD (8 * 2583 + k) = (p.chainLike k).getLsbD 120 := by
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, -⟩ := offs
  have o10 := off_bit
  rw [bits_encode p (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
    show 8 * 2583 + k - OFF_MID = k by omega]

/-- Three instructions that set `a0`, `a1`, `a2`, then the call of `store_le_bytes`. Only the first `m'` bytes count. -/
theorem store3' (p : ParsedSig) {idx fuel : Nat} {r : Result} (hrun : symRun {} (cut idx 3) (PK idx) fuel = some r) (hlen : idx + 3 ≤ 246) (w : BitVec 32) (imm : BitVec 21)
    (hw : CODE_pack_sig[idx + 3]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x1 imm)))
    (htgt : SG_PC_pack_sig + BitVec.ofNat 64 (4 * (idx + 3)) + signExtend21 imm = SG_PC_store_le_bytes)
    (s : MachineState) (hpc : s.pc = PK idx) (ho : r.obligsSafe s) (hst : r.steps = 3 ∧ r.cycles = 3) (hp : (r.toState s).pc = PK (idx + 3))
    (hrg : regFilePreserved [.x10, .x11, .x12] r.st.regs = true) (hm0 : ∀ a, (r.toState s).getMem a = s.getMem a) (n m m' : Nat) (hm' : m' ≤ m) (val : Word)
    (h10 : (r.toState s).getReg .x10 = 0x50#64 + BitVec.ofNat 64 n) (h11 : (r.toState s).getReg .x11 = val) (h12 : (r.toState s).getReg .x12 = BitVec.ofNat 64 m)
    (hm1 : 1 ≤ m) (hm8 : m ≤ 8) (hn : n + m ≤ 2756) (hsig : SigBytesAt s p n) (hbits : ∀ k < 8 * m', (encodeSig p).getLsbD (8 * n + k) = val.getLsbD k)
    (hcs : symRunConstSafe {} (cut idx 3) (PK idx) fuel SymState.init = true := by decide)
    (h156 : idx + 3 ≤ 156 ∨ 157 ≤ idx := by decide) :
    ∃ t, ColdSteps s (6 + 4 * m) (6 + 4 * m) t ∧ t.pc = PK (idx + 4) ∧ RegsPreserved callerClob s t ∧ MemEqOutside [(0x50, 0xb28)] s t ∧ SigBytesAt t p (n + m') := by
  have r1 := blk hrun hlen s hpc ho hcs h156
  have g1 : RegsPreserved [.x10, .x11, .x12] s (r.toState s) := SymState.regsPreserved hrg s _
  obtain ⟨t, r2, p2, g2, m2, b2⟩ := ps_store' p (idx + 3) w imm hw hdec htgt _ hp n m m' hm' val hm1 hm8 hn h10 h11 h12 (hsig.memEq hm0) hbits
  exact ⟨t, PSteps.of_eq (r1.trans r2) (by omega) (by omega), p2, (g1.pcWeaken (by decide)).pcComp g2, fun a ha => (m2 a ha).trans (hm0 a), b2⟩

theorem store3 (p : ParsedSig) {idx fuel : Nat} {r : Result} (hrun : symRun {} (cut idx 3) (PK idx) fuel = some r) (hlen : idx + 3 ≤ 246) (w : BitVec 32) (imm : BitVec 21)
    (hw : CODE_pack_sig[idx + 3]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x1 imm)))
    (htgt : SG_PC_pack_sig + BitVec.ofNat 64 (4 * (idx + 3)) + signExtend21 imm = SG_PC_store_le_bytes)
    (s : MachineState) (hpc : s.pc = PK idx) (ho : r.obligsSafe s) (hst : r.steps = 3 ∧ r.cycles = 3) (hp : (r.toState s).pc = PK (idx + 3))
    (hrg : regFilePreserved [.x10, .x11, .x12] r.st.regs = true) (hm0 : ∀ a, (r.toState s).getMem a = s.getMem a) (n m : Nat) (val : Word)
    (h10 : (r.toState s).getReg .x10 = 0x50#64 + BitVec.ofNat 64 n) (h11 : (r.toState s).getReg .x11 = val) (h12 : (r.toState s).getReg .x12 = BitVec.ofNat 64 m)
    (hm1 : 1 ≤ m) (hm8 : m ≤ 8) (hn : n + m ≤ 2756) (hsig : SigBytesAt s p n) (hbits : ∀ k < 8 * m, (encodeSig p).getLsbD (8 * n + k) = val.getLsbD k)
    (hcs : symRunConstSafe {} (cut idx 3) (PK idx) fuel SymState.init = true := by decide)
    (h156 : idx + 3 ≤ 156 ∨ 157 ≤ idx := by decide) :
    ∃ t, ColdSteps s (6 + 4 * m) (6 + 4 * m) t ∧ t.pc = PK (idx + 4) ∧ RegsPreserved callerClob s t ∧ MemEqOutside [(0x50, 0xb28)] s t ∧ SigBytesAt t p (n + m) :=
  store3' p hrun hlen w imm hw hdec htgt s hpc ho hst hp hrg hm0 n m m le_rfl val h10 h11 h12 hm1 hm8 hn hsig hbits hcs h156

shrincs_block b137 := symRun {} (cut 137 3) (PK 137) 60
shrincs_block b140 := symRun {} (cut 140 3) (PK 140) 60
shrincs_block b144 := symRun {} (cut 144 3) (PK 144) 60
shrincs_block b147 := symRun {} (cut 147 8) (PK 147) 60
shrincs_block b155 := symRun {} (cut 155 1) (PK 155) 60
shrincs_block bShift := symRun {} CODE_salt_tail SG_PC_fold_ok_pad 60
shrincs_block b157 := symRun {} (cut 157 1) (PK 157) 60
shrincs_block b159 := symRun {} (cut 159 3) (PK 159) 60
shrincs_block b163 := symRun {} (cut 163 4) (PK 163) 60
shrincs_block b167 := symRun {} (cut 167 3) (PK 167) 60
shrincs_block b171 := symRun {} (cut 171 3) (PK 171) 60
shrincs_block b175 := symRun {} (cut 175 4) (PK 175) 60
shrincs_block b179 := symRun {} (cut 179 3) (PK 179) 60
shrincs_block b183 := symRun {} (cut 183 3) (PK 183) 60
shrincs_block b187 := symRun {} (cut 187 3) (PK 187) 60
shrincs_block b191 := symRun {} (cut 191 3) (PK 191) 60
shrincs_block b195 := symRun {} (cut 195 5) (PK 195) 60

theorem Mid.keep {s t : MachineState} {p : ParsedSig} {i : Nat} {c : List Reg} (h : Mid s p i) (hr : RegsPreserved c s t) (h1 : .x21 ∉ c) (h2 : .x22 ∉ c)
    (h3 : .x23 ∉ c) : Mid t p i := fun k hk => by rw [hr _ h1, hr _ h2, hr _ h3]; exact h k hk
theorem Digs.buf {s t : MachineState} {p : ParsedSig} {a b : Nat} (h : Digs s p a b) (hb : b ≤ 185) (hm : MemEqOutside [(0x50, 0xb28)] s t) : Digs t p a b :=
  h.keep hb hm (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; left; dsimp only; omega)

/-! ### The bit string to bytes -/

/-- Keep only two bytes of the last word. The first shifted remainder
writes the high salt nibble at the following byte. -/
structure InvB (p : ParsedSig) (i : Nat) (s : MachineState) : Prop where
  pc : s.pc = PK (if i < 65 then 140 else 147)
  sig : PkIn s p
  x8 : s.getReg .x8 = 0x50#64 + BitVec.ofNat 64 (1990 + 8 * i)
  x18 : s.getReg .x18 = 0x3808#64
  x19 : s.getReg .x19 = ADDR_SMALL_DIGS
  x20 : s.getReg .x20 = BitVec.ofNat 64 (0x3600 + 8 * i)
  mid : Mid s p 133
  out : SigBytesAt s p (min (1995 + 8 * i) 2509)
  d0 : Digs s p 0 15
  d1 : Digs s p 16 185
  wds : ∀ i < 65, ∀ k < 64, 64 * i + k < 4112 → (encodeSig p).getLsbD (15960 + (64 * i + k)) = (s.getMem (BitVec.ofNat 64 (0x3600 + 8 * i))).getLsbD k

theorem wds_keep {s t : MachineState} (hm : MemEqOutside [(0x50, 0xb28)] s t) {i : Nat} (hi : i ≤ 64) :
    t.getMem (BitVec.ofNat 64 (0x3600 + 8 * i)) = s.getMem (BitVec.ofNat 64 (0x3600 + 8 * i)) :=
  hm _ fun r hr => by simp only [List.mem_singleton] at hr; subst hr; right; rw [strA (by omega)]; dsimp only; omega

theorem bits_start {p : ParsedSig} {nds : List Node} {q : HTPos} (hstr : p.stream = streamOf q nds) (s : MachineState)
    (h : InvS p nds q (shallow 1 q.lf1.val) (shallow 3 q.lf3.val) 36 s) : ∃ t, ColdSteps s 3 3 t ∧ InvB p 0 t ∧ Fr s t := by
  have ha := sh_lt 1 q.lf1.val
  have hb := sh_lt 3 q.lf3.val
  rw [streamOf_eq] at hstr
  have hS := h.str
  rw [(offs_ok _ ha _ hb).2] at hS
  have st := blk b137 (by decide) s h.pc (by simp [Result.obligsSafe, b137.res, Oblig.allSafe])
  set t := b137.res.toState s with ht
  have tr : RegsPreserved [.x8, .x18, .x20] s t := SymState.regsPreserved (by decide) s _
  have tm : ∀ a, t.getMem a = s.getMem a := fun _ => rfl
  have tF := Fr.mk' tr (by decide) tm
  refine ⟨_, st, ⟨rfl, tF.sig h.sig, ?_, ?_, tF.x19.trans h.x19, ?_,
    h.mid.keep tr (by decide) (by decide) (by decide), h.out.memEq tm,
    h.d0.memEq tm, h.d1.memEq tm, fun i hi k hk hik => ?_⟩, tF⟩
  · simp only [ht, Result.toState_getReg, b137.res, RegFile.get, E.eval, BinOp.eval, h.x8]; rfl
  · simp only [ht, Result.toState_getReg, b137.res, RegFile.get, E.eval, BinOp.eval, h.x10]; rfl
  · simp only [ht, Result.toState_getReg, b137.res, RegFile.get, E.eval, BinOp.eval, h.x10]
  · rw [enc_str p hik, hstr, BitVec.getLsbD_ofNat, decide_eq_true (show 64 * i + k < STREAM_BITS from hik), Bool.true_and,
      tm, hS i (by omega), PathP.wd_bit, decide_eq_true hk, Bool.true_and]

theorem bits_step (p : ParsedSig) : ∀ i < 65, ∀ s, InvB p i s → ∃ t k, k ≤ 41 ∧ ColdSteps s k k t ∧ InvB p (i + 1) t ∧ Fr s t := by
  intro i hi s h
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hpc := h.pc; rw [if_pos hi] at hpc
  obtain ⟨u, st1, up, ur, um, ub⟩ := store3' p b140 (by decide) (jw 143) (ji 143 SG_PC_store_le_bytes) rfl rfl (by decide) s hpc
    (by simp only [Result.obligsSafe, b140.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h.x20, BitVec.add_zero, and_true]
        exact pkSAcc (by rw [strA (by omega)]; unfold VM_LO; omega) (by rw [strA (by omega)]; omega)) ⟨rfl, rfl⟩ rfl rfl (fun _ => rfl) (1995 + 8 * i) 8 (min 8 (514 - 8 * i)) (by omega)
    (s.getMem (BitVec.ofNat 64 (0x3600 + 8 * i))) (by simp only [Result.toState_getReg, b140.res, RegFile.get, E.eval, BinOp.eval, h.x8]; rw [BitVec.add_assoc]; exact congrArg (0x50#64 + ·) ((bv_ofNat_add (1990 + 8 * i) 5).trans (congrArg _ (by omega))))
    (by simp only [Result.toState_getReg, b140.res, RegFile.get, E.eval, Addr.eval, h.x20, BitVec.add_zero]) rfl (by decide) le_rfl (by omega) (by rw [← Nat.min_eq_left (show 1995 + 8 * i ≤ 2509 by omega)]; exact h.out)
    (fun k hk => by rw [← h.wds i (by omega) k (by omega) (by omega)]; congr 1; omega)
  have uF : Fr s u := fr_of_buf ur (by decide) um
  have u20 := (ur .x20 (by decide)).trans h.x20
  have u18 := (ur .x18 (by decide)).trans h.x18
  have u8 := (ur .x8 (by decide)).trans h.x8
  have st2 := blk b144 (by decide) u up (by simp [Result.obligsSafe, b144.res, Oblig.allSafe])
  set t := b144.res.toState u with ht
  have tr : RegsPreserved [.x8, .x20] u t := SymState.regsPreserved (by decide) u _
  have tm : ∀ a, t.getMem a = u.getMem a := fun _ => rfl
  have tF : Fr s t := uF.trans (Fr.mk' tr (by decide) tm)
  refine ⟨t, _, ?_, st1.trans st2, ⟨?_, tF.sig h.sig, ?_, (tr _ (by decide)).trans u18, tF.x19.trans h.x19, ?_,
    (h.mid.keep ur (by decide) (by decide) (by decide)).keep tr (by decide) (by decide) (by decide),
    (by rw [show min (1995 + 8 * (i + 1)) 2509 = 1995 + 8 * i + min 8 (514 - 8 * i) by omega]; exact ub.memEq tm), (h.d0.buf (by decide) um).memEq tm,
    (h.d1.buf (by decide) um).memEq tm, fun j hj k hk hjk => ?_⟩, tF⟩
  · dsimp only [b144.res]; omega
  · simp only [ht, Result.toState_pc, b144.res, E.eval, BinOp.eval, CmpOp.eval, u20, u18]
    clear * - hi; revert i; decide
  · simp only [ht, Result.toState_getReg, b144.res, RegFile.get, E.eval, BinOp.eval, u8]
    rw [BitVec.add_assoc]; exact congrArg (0x50#64 + ·) (bv_ofNat_add (1990 + 8 * i) 8)
  · simp only [ht, Result.toState_getReg, b144.res, RegFile.get, E.eval, BinOp.eval, u20]; exact bv_ofNat_add _ 8
  · rw [tm, wds_keep um (by omega)]; exact h.wds j hj k hk hjk

/-! ### Carried remainders -/

/-- Digit 14 has been written, freeing x21 for the overlapping byte. -/
def Mid128 (s : MachineState) (p : ParsedSig) : Prop := ∀ k < 64,
  (s.getReg .x22).getLsbD k = (decide (k < 133) && (p.chainLike k).getLsbD 120) ∧
  (s.getReg .x23).getLsbD k = (decide (64 + k < 133) && (p.chainLike (64 + k)).getLsbD 120)

theorem Mid128.keep {s t : MachineState} {p : ParsedSig} {c : List Reg} (h : Mid128 s p)
    (hr : RegsPreserved c s t) (h2 : .x22 ∉ c) (h3 : .x23 ∉ c) : Mid128 t p :=
  fun k hk => by rw [hr _ h2, hr _ h3]; exact h k hk

def spill (p : ParsedSig) (i : Nat) (w : Word) : Prop :=
  ∀ k < 64, w.getLsbD (40 + k) =
    (decide (k < 4 + i) && (encodeSig p).getLsbD (8 * (2509 + 13 * i) + k))

def rHi (x d : Nat) : Word :=
  (((BitVec.ofNat 64 (x / 2 ^ 64) <<< 23) >>> 23) <<< d) ||| (BitVec.ofNat 64 x >>> (64 - d))

theorem rHi_bit (x d k : Nat) (hd : 4 ≤ d ∧ d ≤ 7) :
    (rHi x d).getLsbD k = (decide (k < 41 + d) && x.testBit (64 + k - d)) := by
  simp only [rHi, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ofNat, Nat.testBit_div_two_pow]
  by_cases h : k < d
  · simp [h, show 64 + k - d < 64 by omega, show 64 - d + k < 64 by omega, show 64 - d + k = 64 + k - d by omega,
      show k < 41 + d by omega]
  by_cases h' : k < 41 + d
  · simp [h, h', show k < 64 by omega, show ¬ 64 - d + k < 64 by omega,
      show 23 + (k - d) < 64 by omega, show ¬ 23 + (k - d) < 23 by omega,
      show 23 + (k - d) - 23 = k - d by omega, show k - d < 64 by omega,
      show k - d + 64 = 64 + k - d by omega]
  · simp [h', show ¬ 64 - d + k < 64 by omega, show ¬ 23 + (k - d) < 64 by omega]

theorem spill_next (p : ParsedSig) {i : Nat} (hi : i < 4) :
    spill p (i + 1) (rHi (p.carried i) (4 + i)) := by
  intro k hk
  rw [rHi_bit _ _ _ (by omega)]
  by_cases h : k < 4 + (i + 1)
  · rw [show 8 * (2509 + 13 * (i + 1)) + k = 20076 + 105 * i + (64 + (40 + k) - (4 + i)) by omega,
        enc_rem p hi (by omega), decide_eq_true h, decide_eq_true (by omega)]
  · rw [decide_eq_false h, decide_eq_false (by omega), Bool.false_and, Bool.false_and]

theorem rem_low (p : ParsedSig) {i : Nat} (hi : i < 4) {w : Word} (hw : spill p i w)
    (k : Nat) (hk : k < 64) :
    (encodeSig p).getLsbD (8 * (2509 + 13 * i) + k) =
      ((BitVec.ofNat 64 (p.carried i) <<< (4 + i)) ||| (w >>> 40)).getLsbD k := by
  rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hw k hk]
  by_cases h : k < 4 + i
  · simp [h]
  · simp [h, hk, show k - (4 + i) < 64 by omega,
      show 8 * (2509 + 13 * i) + k = 20076 + 105 * i + (k - (4 + i)) by omega,
      enc_rem p hi (show k - (4 + i) < 105 by omega)]
    rw [← BitVec.getLsbD_eq_getElem, ofNat_bit _ (by omega)]

structure InvR (p : ParsedSig) (i : Nat) (s : MachineState) : Prop where
  pc : s.pc = PK (if i < 4 then 155 else 167)
  sig : PkIn s p
  x8 : s.getReg .x8 = 0x50#64 + BitVec.ofNat 64 (2510 + 13 * i)
  x9 : s.getReg .x9 = BitVec.ofNat 64 (4 + i)
  x18 : s.getReg .x18 = 8#64
  x19 : s.getReg .x19 = ADDR_SMALL_DIGS
  x20 : s.getReg .x20 = BitVec.ofNat 64 (0x10a0 + 16 * i)
  x21 : spill p i (s.getReg .x21)
  mid : Mid128 s p
  out : SigBytesAt s p (2509 + 13 * i + (if i < 4 then 0 else 1))
  d0 : Digs s p 0 15
  d1 : Digs s p 16 185

theorem ps_bits {p : ParsedSig} {nds : List Node} {q : HTPos} (hstr : p.stream = streamOf q nds) (s : MachineState)
    (h : InvS p nds q (shallow 1 q.lf1.val) (shallow 3 q.lf3.val) 36 s) : ∃ t k, k ≤ 2698 ∧ ColdSteps s k k t ∧ InvR p 0 t ∧ Fr s t := by
  obtain ⟨u, st1, ui, uF⟩ := bits_start hstr s h
  obtain ⟨v, k, hk, st2, vi, vF⟩ := loop_run (Inv := InvB p) 65 41 (bits_step p) u ui
  have st4 := blk b147 (by decide) v vi.pc (by simp [Result.obligsSafe, b147.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval])
  set t := b147.res.toState v with ht
  have tr : RegsPreserved [.x5, .x9, .x18, .x20, .x21] v t := SymState.regsPreserved (by decide) v _
  have tm : ∀ a, t.getMem a = v.getMem a := fun _ => rfl
  have tF : Fr v t := Fr.mk' tr (by decide) tm
  have mid : Mid128 v p := fun j hj => ⟨(vi.mid j hj).1, (vi.mid j hj).2.1⟩
  refine ⟨t, _, ?_, (st1.trans st2).trans st4, ⟨rfl, tF.sig vi.sig, (tr _ (by decide)).trans vi.x8, rfl, rfl, tF.x19.trans vi.x19, rfl,
    ?_, mid.keep tr (by decide) (by decide), vi.out.memEq tm, vi.d0.memEq tm, vi.d1.memEq tm⟩, (uF.trans vF).trans tF⟩
  · dsimp only [b147.res]; omega
  · intro j hj
    change ((v.getMem (ADDR_R97 + 8#64) >>> 24) <<< 40).getLsbD _ = _
    rw [vi.sig.r1, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
    by_cases h4 : j < 4
    · have h1 := offs.1
      have h2 := off_bit
      rw [bits_encode p (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega)]
      simp [SALT_HI, SALT_BITS, h4, show 40 + j < 64 by omega, show ¬ 40 + j < 40 by omega,
        show 24 + j < 64 by omega, show 24 + j < 28 by omega, show 64 + (24 + j) = 88 + j by omega,
        show 8 * (2509 + 13 * 0) + j - 20072 = j by omega]
    · simp [SALT_HI, SALT_BITS, h4, show ¬ 24 + j < 28 by omega]

theorem rem_shift {p : ParsedSig} {i : Nat} {s : MachineState} (hi : i < 4) (h : InvR p i s) :
    ∃ t, ColdSteps s 15 15 t ∧ t.pc = PK 158 ∧
      RegsPreserved [.x5,.x6,.x7,.x10,.x11,.x12,.x21] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x10 = 0x50#64 + BitVec.ofNat 64 (2509 + 13*i) ∧
      t.getReg .x11 = (BitVec.ofNat 64 (p.carried i) <<< (4+i)) ||| (s.getReg .x21 >>> 40) ∧
      t.getReg .x12 = 8#64 ∧ t.getReg .x21 = rHi (p.carried i) (4+i) := by
  have hpc := h.pc
  rw [if_pos hi] at hpc
  have st := blk b155 (by decide) s hpc (by simp [Result.obligsSafe, b155.res, Oblig.allSafe])
  have vv : ∀ i < 4, safeAccessValid (BitVec.ofNat 64 (0x10a0 + 16*i)) 8 = true ∧
      safeAccessValid (BitVec.ofNat 64 (0x10a0 + 16*i) + 8#64) 8 = true := by decide
  have st' := symRun_cold_sound bShift codeAt_SG_salt_tail _ (show (b155.res.toState s).pc = _ from rfl) (by
    have e : (b155.res.toState s).getReg .x20 = _ := h.x20
    simp only [Result.obligsSafe, bShift.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, e, BitVec.add_zero,
      (vv i hi).1, (vv i hi).2, and_true])
  have st'' := blk b157 (by decide) _ (show (bShift.res.toState (b155.res.toState s)).pc = _ from rfl)
    (by simp [Result.obligsSafe, b157.res, Oblig.allSafe])
  have eq : bShift.res.toState (b155.res.toState s) = bShift.res.toState s := by
    apply ShrincsGolfCandidate.M167_2832.Machine.Rv.MachineState.ext' <;> try rfl
    funext r
    cases r <;> rfl
  have all := (st.trans st').trans st''
  rw [eq] at all
  have r : RegsPreserved [.x5,.x6,.x7,.x10,.x11,.x21] s (bShift.res.toState s) := SymState.regsPreserved (by decide) s _
  have r' : RegsPreserved [.x12] (bShift.res.toState s) (b157.res.toState (bShift.res.toState s)) := SymState.regsPreserved (by decide) _ _
  have sh : (BitVec.ofNat 64 (4+i)).toNat % 64 = 4+i := by interval_cases i <;> decide
  have neg : (0#64 - BitVec.ofNat 64 (4+i)).toNat % 64 = 64-(4+i) := by interval_cases i <;> decide
  have hnd := h.sig.carried i hi
  rw [show ADDR_CARRY + BitVec.ofNat 64 (16 * (i + 1)) = BitVec.ofNat 64 (0x10a0 + 16 * i) by interval_cases i <;> decide] at hnd
  refine ⟨_, all, rfl, r.trans r' (by decide) (by decide), fun _ => rfl, ?_, ?_, rfl, ?_⟩
  · rw [r' .x10 (by decide)]
    simp only [Result.toState_getReg, bShift.res, RegFile.get, E.eval, BinOp.eval, h.x8]
    interval_cases i <;> decide
  · rw [r' .x11 (by decide)]
    simp only [Result.toState_getReg, bShift.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h.x20, h.x9, sh, BitVec.add_zero, hnd.1]
    rfl
  · rw [r' .x21 (by decide)]
    simp only [Result.toState_getReg, bShift.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h.x20, h.x9, sh, neg, BitVec.add_zero, hnd.1, hnd.2]
    rfl

theorem rem_step (p : ParsedSig) : ∀ i < 4, ∀ s, InvR p i s → ∃ t k, k ≤ 90 ∧ ColdSteps s k k t ∧ InvR p (i + 1) t ∧ Fr s t := by
  intro i hi s h
  obtain ⟨v, st, vp, vr, vm, a0, a1, a2, a21⟩ := rem_shift hi h
  have vF := Fr.mk' vr (by decide) vm
  have out := h.out.memEq vm
  rw [if_pos hi, Nat.add_zero] at out
  obtain ⟨w, sw, wp, wr, wm, wb⟩ := ps_store p 158 (jw 158) (ji 158 SG_PC_store_le_bytes)
    rfl rfl (by decide) v vp (2509 + 13*i) 8 _ (by decide) (by decide) (by omega) a0 a1 a2 out (rem_low p hi h.x21)
  have w8 := (wr .x8 (by decide)).trans ((vr _ (by decide)).trans h.x8)
  have w21 := (wr .x21 (by decide)).trans a21
  obtain ⟨u, su, up, ur, um, ub⟩ := store3' p b159 (by decide) (jw 162) (ji 162 SG_PC_store_le_bytes)
    rfl rfl (by decide) w wp (by simp [Result.obligsSafe, b159.res, Oblig.allSafe]) ⟨rfl,rfl⟩ rfl rfl (fun _ => rfl)
    (2509 + 13*i + 8) 6 (if i + 1 < 4 then 5 else 6) (by split <;> decide) (rHi (p.carried i) (4+i))
    (by simp only [Result.toState_getReg, b159.res, RegFile.get, E.eval, BinOp.eval, w8]; interval_cases i <;> decide)
    w21 rfl (by decide) (by decide) (by omega) wb (fun k hk => by
      have hk' : k < 41 + (4+i) := by split at hk <;> omega
      rw [rHi_bit _ _ _ (by omega), decide_eq_true hk', Bool.true_and,
        show 8 * (2509 + 13*i + 8) + k = 20076 + 105*i + (64 + k - (4+i)) by omega,
        enc_rem p hi (by omega)])
  have wF := wr.pcComp ur
  have uF : Fr s u := vF.trans (fr_of_buf wF (by decide) (wm.trans um))
  have u8 := (ur .x8 (by decide)).trans w8
  have u9 := (wF .x9 (by decide)).trans ((vr _ (by decide)).trans h.x9)
  have u18 := (wF .x18 (by decide)).trans ((vr _ (by decide)).trans h.x18)
  have u20 := (wF .x20 (by decide)).trans ((vr _ (by decide)).trans h.x20)
  have r4 := blk b163 (by decide) u up (by simp [Result.obligsSafe, b163.res, Oblig.allSafe])
  set t := b163.res.toState u with ht
  have tr : RegsPreserved [.x8, .x9, .x20] u t := SymState.regsPreserved (by decide) u _
  have tm : ∀ a, t.getMem a = u.getMem a := fun _ => rfl
  have tF : Fr s t := uF.trans (Fr.mk' tr (by decide) tm)
  refine ⟨t, _, by decide, ((st.trans sw).trans su).trans r4, ⟨?_, tF.sig h.sig, ?_, ?_, (tr _ (by decide)).trans u18, tF.x19.trans h.x19, ?_,
    ?_, ((h.mid.keep vr (by decide) (by decide)).keep wF (by decide) (by decide)).keep tr (by decide) (by decide), ?_,
    ((h.d0.memEq vm).buf (by decide) (wm.trans um)).memEq tm, ((h.d1.memEq vm).buf (by decide) (wm.trans um)).memEq tm⟩, tF⟩
  · simp only [ht, Result.toState_pc, b163.res, E.eval, BinOp.eval, CmpOp.eval, u9, u18]
    clear * - hi; revert i; decide
  · simp only [ht, Result.toState_getReg, b163.res, RegFile.get, E.eval, BinOp.eval, u8]
    rw [BitVec.add_assoc]; exact congrArg (0x50#64 + ·) (bv_ofNat_add (2510 + 13 * i) 13)
  · simp only [ht, Result.toState_getReg, b163.res, RegFile.get, E.eval, BinOp.eval, u9]; exact bv_ofNat_add (4+i) 1
  · simp only [ht, Result.toState_getReg, b163.res, RegFile.get, E.eval, BinOp.eval, u20]; exact bv_ofNat_add _ 16
  · rw [tr _ (by decide), ur _ (by decide), w21]; exact spill_next p hi
  · rw [show 2509 + 13 * (i+1) + (if i+1 < 4 then 0 else 1) =
        2509 + 13*i + 8 + (if i+1 < 4 then 5 else 6) by split <;> omega]
    exact ub.memEq tm

/-! ### Top remainder, salt, middle bits, zeroed limbs -/

/-- Digit 15 is zero. The four salt bits follow the path. -/
theorem salt_digit (p : ParsedSig) : ((p.r.extractLsb' 64 SALT_HI).setWidth 64 : Word) >>> 28 = BitVec.ofNat 64 ((smallDigits p).getD 15 0) := by
  have e : (smallDigits p).getD 15 0 = 0 := by rw [dig_head p (by decide)]; rfl
  have hr : p.r.toNat < 2 ^ SALT_BITS := p.r.isLt
  rw [e]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  simp only [SALT_BITS, SALT_HI, SALT_SH] at *; omega

/-- State before the mixed-radix number is computed. -/
structure Ready (p : ParsedSig) (s : MachineState) : Prop where
  pc : s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 203)
  x8 : s.getReg .x8 = 0x50#64 + BitVec.ofNat 64 2599
  x19 : s.getReg .x19 = ADDR_SMALL_DIGS
  out : SigBytesAt s p 2599
  digs : SmallDigsAt s p
  limbs : LimbsAt s (List.replicate 40 0)

private theorem zeroLoop_spec_cold {base : Word}
    (hcode : CodeAt signImage base CODE_zeroLoop)
    (hcold : ∀ j < CODE_zeroLoop.length, ColdPC (base + BitVec.ofNat 64 (4 * j)))
    (lo hi : Nat) (hlo8 : lo % 8 = 0) (hhi8 : hi % 8 = 0) (hle : lo < hi) (hhiM : hi ≤ VM_LO) :
    ∀ (cnt : Nat) (cur : Nat) (_hcur8 : cur % 8 = 0) (_hlo_cur : lo ≤ cur)
      (_hcnt : cur + 8 * (cnt + 1) = hi) (s : MachineState),
      s.pc = base →
      s.getReg .x5 = BitVec.ofNat 64 cur →
      s.getReg .x6 = BitVec.ofNat 64 hi →
      ∃ t : MachineState,
        ColdSteps s (3 * (cnt + 1)) (3 * (cnt + 1)) t ∧
        t.pc = base + 12#64 ∧
        RegsPreserved [.x5] s t ∧
        (∀ j, cur ≤ j → j < hi → j % 8 = 0 → t.getMem (BitVec.ofNat 64 j) = 0#64) ∧
        MemEqOutside [(cur, hi)] s t := by
  intro cnt
  induction cnt with
  | zero =>
    intro cur hcur8 hlo_cur hcnt s hpc hx5 hx6
    have hobl : zeroLoopSym.res.obligsSafe s := by
      simp only [Result.obligsSafe, zeroLoopSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hx5, BitVec.add_zero, and_true]
      exact pkSAcc (by rw [bv_ofNat_toNat_of_lt (by unfold VM_LO at *; omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by unfold VM_LO at *; omega)]; exact hcur8)
    have hst := symRun_psteps_reloc zeroLoopSym (by decide) (codeAt_sgGuest_of_sign hcode) hcold s hpc hobl (by decide)
    set u := zeroLoopSym.res.st.toState s (zeroLoopSym.res.pc.eval s + (base - 0x1000#64)) with hu
    have hadd8 : BitVec.ofNat 64 cur + 8#64 = BitVec.ofNat 64 hi := by
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
    have hultF : (BitVec.ofNat 64 hi).ult (BitVec.ofNat 64 hi) = false := by simp [BitVec.ult]
    refine ⟨u, PSteps.of_eq hst (by simp [zeroLoopSym.res]) (by simp [zeroLoopSym.res]), ?_, SymState.regsPreserved (by decide) s _, ?_, ?_⟩
    · simp only [hu, SymState.toState_pc, zeroLoopSym.res, E.eval, BinOp.eval, CmpOp.eval, hx5, hx6, hadd8, hultF, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_eq base _ _ rfl
    · intro j hj1 hj2 hj8; have hjc : j = cur := (by omega); subst hjc
      simp [hu, SymState.toState_getMem, zeroLoopSym.res, memEval, Addr.eval, E.eval, hx5, BitVec.add_zero]
    · apply SymState.memEqOutside s _; intro kv hkv a ha; have h0 := ha (cur, hi) (by simp)
      simp only [zeroLoopSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv; rcases hkv with rfl
      intro heq; have := congrArg BitVec.toNat heq
      simp only [Addr.eval, E.eval, hx5, BitVec.add_zero, bv_ofNat_toNat_of_lt (by unfold VM_LO at *; omega : cur < 2 ^ 64)] at this; omega
  | succ k ih =>
    intro cur hcur8 hlo_cur hcnt s hpc hx5 hx6
    have hobl : zeroLoopSym.res.obligsSafe s := by
      simp only [Result.obligsSafe, zeroLoopSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hx5, BitVec.add_zero, and_true]
      exact pkSAcc (by rw [bv_ofNat_toNat_of_lt (by unfold VM_LO at *; omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by unfold VM_LO at *; omega)]; exact hcur8)
    have hst := symRun_psteps_reloc zeroLoopSym (by decide) (codeAt_sgGuest_of_sign hcode) hcold s hpc hobl (by decide)
    set u := zeroLoopSym.res.st.toState s (zeroLoopSym.res.pc.eval s + (base - 0x1000#64)) with hu
    have hadd8 : BitVec.ofNat 64 cur + 8#64 = BitVec.ofNat 64 (cur + 8) := by rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
    have hultT : (BitVec.ofNat 64 (cur + 8)).ult (BitVec.ofNat 64 hi) = true := by
      rw [BitVec.ult, bv_ofNat_toNat_of_lt (by unfold VM_LO at *; omega : cur + 8 < 2 ^ 64), bv_ofNat_toNat_of_lt (by unfold VM_LO at *; omega : hi < 2 ^ 64), decide_eq_true (by omega)]
    have hupc : u.pc = base := by
      simp only [hu, SymState.toState_pc, zeroLoopSym.res, E.eval, BinOp.eval, CmpOp.eval, hx5, hx6, hadd8, hultT, ↓reduceIte]
      have h := bv_reloc_eq base 0x1000#64 0#64 rfl; simp only [BitVec.add_zero] at h; exact h
    have hreg1 : RegsPreserved [.x5] s u := SymState.regsPreserved (by decide) s _
    have hmem1 : MemEqOutside [(cur, hi)] s u := by
      apply SymState.memEqOutside s _; intro kv hkv a ha; have h0 := ha (cur, hi) (by simp)
      simp only [zeroLoopSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv; rcases hkv with rfl
      intro heq; have := congrArg BitVec.toNat heq
      simp only [Addr.eval, E.eval, hx5, BitVec.add_zero, bv_ofNat_toNat_of_lt (by unfold VM_LO at *; omega : cur < 2 ^ 64)] at this; omega
    obtain ⟨t, hstT, htpc, hregT, hzeroT, hmemT⟩ := ih (cur + 8) (by omega) (by omega) (by omega) u hupc
      (by simp [hu, zeroLoopSym.res, RegFile.get, E.eval, BinOp.eval, hx5, hadd8]) (by rw [hreg1 .x6 (by decide), hx6])
    refine ⟨t, PSteps.of_eq (hst.trans hstT) (by simp [zeroLoopSym.res]; omega) (by simp [zeroLoopSym.res]; omega),
      htpc, hreg1.trans hregT (fun _ h => h) (fun _ h => h), ?_, ?_⟩
    · intro j hj1 hj2 hj8
      by_cases hjc : j = cur
      · subst hjc
        rw [hmemT (BitVec.ofNat 64 j) (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
          left; rw [bv_ofNat_toNat_of_lt (by unfold VM_LO at *; omega)]; omega)]
        simp [hu, SymState.toState_getMem, zeroLoopSym.res, memEval, Addr.eval, E.eval, hx5, BitVec.add_zero]
      · exact hzeroT j (by omega) hj2 hj8
    · intro a ha; have h0 := ha (cur, hi) (by simp)
      rw [hmemT a (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; omega)]
      exact hmem1 a ha

/-- `CODE_pack_sig[155..202]`. -/
theorem ps_salt (p : ParsedSig) (s0 : MachineState) (h0 : InvR p 0 s0) : ∃ t k, k ≤ 800 ∧ ColdSteps s0 k k t ∧ Ready p t ∧ Fr s0 t := by
  obtain ⟨s, k0, hk0, r0, h, sF⟩ := loop_run (Inv := InvR p) 4 90 (rem_step p) s0 h0
  -- top remainder
  obtain ⟨u, r1, up, ur, um, ub⟩ := store3 p b167 (by decide) (jw 170) (ji 170 SG_PC_store_le_bytes) rfl rfl (by decide) s h.pc
    (by simp only [Result.obligsSafe, b167.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h.x20]; decide) ⟨rfl, rfl⟩ rfl rfl (fun _ => rfl) 2562 8
    (s.getMem 0x1090#64) (by simp only [Result.toState_getReg, b167.res, RegFile.get, E.eval, BinOp.eval, h.x8, BitVec.add_zero])
    (by simp only [Result.toState_getReg, b167.res, RegFile.get, E.eval, Addr.eval, h.x20]; rfl) rfl (by decide) (by decide) (by decide) h.out
    (fun k hk => by rw [enc_topbit p (by omega), h.sig.top.1, ofNat_bit _ (by omega)])
  have uF : Fr s u := fr_of_buf ur (by decide) um
  have uS := uF.sig h.sig
  have u8 := (ur .x8 (by decide)).trans h.x8
  have u20 := (ur .x20 (by decide)).trans h.x20
  obtain ⟨v, r2, vp, vr, vm, vb⟩ := store3 p b171 (by decide) (jw 174) (ji 174 SG_PC_store_le_bytes) rfl rfl (by decide) u up
    (by simp only [Result.obligsSafe, b171.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, u20]; decide) ⟨rfl, rfl⟩ rfl rfl (fun _ => rfl) 2570 2
    (u.getMem 0x1098#64) (by simp only [Result.toState_getReg, b171.res, RegFile.get, E.eval, BinOp.eval, u8]; rfl)
    (by simp only [Result.toState_getReg, b171.res, RegFile.get, E.eval, Addr.eval, u20]; rfl) rfl (by decide) (by decide) (by decide) ub
    (fun k hk => by rw [show 8 * 2570 + k = 8 * 2562 + (64 + k) by omega, enc_topbit p (by omega), show u.getMem 0x1098#64 = _ from uS.top.2, ofNat_bit _ (by omega),
      Nat.testBit_div_two_pow, Nat.add_comm])
  have vF : Fr s v := uF.trans (fr_of_buf vr (by decide) vm)
  have vS := vF.sig h.sig
  have v19 := vF.x19.trans h.x19
  have v8 := (vr .x8 (by decide)).trans u8
  -- digit 15
  have r3 := blk b175 (by decide) v vp (by simp only [Result.obligsSafe, b175.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, v19]; decide)
  set w := b175.res.toState v with hw
  have wr : RegsPreserved [.x6, .x20] v w := SymState.regsPreserved (by decide) v _
  have ea : Addr.eval v { base := some (E.reg Reg.x19), off := 120#64 } = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * 15) := by dsimp only [Addr.eval, E.eval]; rw [v19]
  have wm := memEq_of_dig (s := v) (t := w) (k := 15) (by decide) rfl fun x hx => by
    rw [hw, Result.toState_getMem]; dsimp only [b175.res]; rw [pkMem_cons_ne (by rw [ea]; exact hx)]; rfl
  have wd15 : w.getMem (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * 15)) = BitVec.ofNat 64 ((smallDigits p).getD 15 0) := by
    rw [hw, Result.toState_getMem]; dsimp only [b175.res]; rw [pkMem_cons_eq ea.symm, ← salt_digit, ← vS.r1]; rfl
  have wF : Fr s w := vF.trans (fr_of_dig wr (by decide) (by decide) wm)
  have wS := wF.sig h.sig
  have w20 : w.getReg .x20 = 0x1000#64 := rfl
  have w8 := (wr .x8 (by decide)).trans v8
  have wM := ((h.mid.keep ur (by decide) (by decide)).keep vr (by decide) (by decide)).keep wr (by decide) (by decide)
  have wD : Digs w p 0 185 := by
    have d0 := (((h.d0.buf (by decide) um).buf (by decide) vm).keep (by decide) wm (by decide)).snoc wd15
    have d1 := ((h.d1.buf (by decide) um).buf (by decide) vm).keep (by decide) wm (by decide)
    intro k _ hk
    by_cases h16 : k < 16
    · exact d0 k (by omega) h16
    · exact d1 k (by omega) hk
  have wp : w.pc = PK 179 := rfl
  have wb := vb.of_memEqOutside (by decide) wm (by decide)
  clear_value w
  -- salt
  obtain ⟨x, r4, xp, xr, xm, xb⟩ := store3 p b179 (by decide) (jw 182) (ji 182 SG_PC_store_le_bytes) rfl rfl (by decide) w wp
    (by simp only [Result.obligsSafe, b179.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, w20]; decide) ⟨rfl, rfl⟩ rfl rfl (fun _ => rfl) 2572 8
    (w.getMem ADDR_R97) (by simp only [Result.toState_getReg, b179.res, RegFile.get, E.eval, BinOp.eval, w8]; rfl)
    (by simp only [Result.toState_getReg, b179.res, RegFile.get, E.eval, Addr.eval, w20]; rfl) rfl (by decide) (by decide) (by decide) wb
    (fun k hk => by rw [enc_saltbit p (by omega), wS.r0, BitVec.getLsbD_extractLsb', decide_eq_true (show k < 64 by omega), Bool.true_and, Nat.zero_add])
  have xS := (fr_of_buf xr (by decide) xm).sig wS
  have x20 := (xr .x20 (by decide)).trans w20
  have x8 := (xr .x8 (by decide)).trans w8
  obtain ⟨y, r5, yp, yr, ym, yb⟩ := store3 p b183 (by decide) (jw 186) (ji 186 SG_PC_store_le_bytes) rfl rfl (by decide) x xp
    (by simp only [Result.obligsSafe, b183.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, x20]; decide) ⟨rfl, rfl⟩ rfl rfl (fun _ => rfl) 2580 3
    (x.getMem (ADDR_R97 + 8#64)) (by simp only [Result.toState_getReg, b183.res, RegFile.get, E.eval, BinOp.eval, x8]; rfl)
    (by simp only [Result.toState_getReg, b183.res, RegFile.get, E.eval, Addr.eval, x20]; rfl) rfl (by decide) (by decide) (by decide) xb
    (fun k hk => by
      rw [show 8 * 2580 + k = 8 * 2572 + (64 + k) by omega, enc_saltbit p (by omega), xS.r1, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
        decide_eq_true (show k < 64 by omega), decide_eq_true (show k < SALT_HI by simp only [SALT_HI, SALT_BITS]; omega), Bool.true_and, Bool.true_and])
  -- middle bits
  have yM := (wM.keep xr (by decide) (by decide)).keep yr (by decide) (by decide)
  have y8 := (yr .x8 (by decide)).trans x8
  obtain ⟨z, r6, zp, zr, zm, zb⟩ := store3 p b187 (by decide) (jw 190) (ji 190 SG_PC_store_le_bytes) rfl rfl (by decide) y yp (by simp [Result.obligsSafe, b187.res, Oblig.allSafe]) ⟨rfl, rfl⟩ rfl rfl (fun _ => rfl)
    2583 8 (y.getReg .x22) (by simp only [Result.toState_getReg, b187.res, RegFile.get, E.eval, BinOp.eval, y8]; rfl)
    (by simp only [Result.toState_getReg, b187.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero]) rfl (by decide) (by decide) (by decide) yb
    (fun k hk => by rw [enc_midbit p (by omega), (yM k (by omega)).1, decide_eq_true (by omega), Bool.true_and])
  have zM := yM.keep zr (by decide) (by decide)
  have z8 := (zr .x8 (by decide)).trans y8
  obtain ⟨c, r7, cp, cr, cm, cb⟩ := store3 p b191 (by decide) (jw 194) (ji 194 SG_PC_store_le_bytes) rfl rfl (by decide) z zp (by simp [Result.obligsSafe, b191.res, Oblig.allSafe]) ⟨rfl, rfl⟩ rfl rfl (fun _ => rfl)
    2591 8 (z.getReg .x23) (by simp only [Result.toState_getReg, b191.res, RegFile.get, E.eval, BinOp.eval, z8]; rfl)
    (by simp only [Result.toState_getReg, b191.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero]) rfl (by decide) (by decide) (by decide) zb
    (fun k hk => by rw [show 8 * 2591 + k = 8 * 2583 + (64 + k) by omega, enc_midbit p (by omega), (zM k (by omega)).2, decide_eq_true (by omega), Bool.true_and])
  have cR : RegsPreserved callerClob w c := ((xr.pcComp yr).pcComp zr).pcComp cr
  have cm' : MemEqOutside [(0x50, 0xb28)] w c := ((xm.trans ym).trans zm).trans cm
  have c8 := (cr .x8 (by decide)).trans z8
  -- limbs
  have r8 := blk b195 (by decide) c cp (by simp [Result.obligsSafe, b195.res, Oblig.allSafe])
  set d := b195.res.toState c with hd
  have dr : RegsPreserved [.x5, .x6, .x8] c d := SymState.regsPreserved (by decide) c _
  have dm : ∀ b, d.getMem b = c.getMem b := fun _ => rfl
  have d8 : d.getReg .x8 = 0x50#64 + BitVec.ofNat 64 2599 := by simp only [hd, Result.toState_getReg, b195.res, RegFile.get, E.eval, BinOp.eval, c8]; rfl
  obtain ⟨t, r9, tp, tr, tz, tm⟩ := zeroLoop_spec_cold (CodeAt.sub codeAt_SG_pack_sig 200 3 (by decide))
    (fun j hj => by have : CODE_zeroLoop.length = 3 := rfl; rw [BitVec.add_assoc, bv_ofNat_add, show 4 * 200 + 4 * j = 4 * (200 + j) by omega]; exact pack_cold (200 + j) (by omega) (by omega))
    0x1800 0x1940 (by decide) (by decide) (by decide) (by decide) 39 0x1800
    (by decide) le_rfl (by decide) d rfl rfl rfl
  have dF : Fr s d := (wF.trans (fr_of_buf cR (by decide) cm')).trans (Fr.mk' dr (by decide) dm)
  refine ⟨t, _, ?_, ((((((((r0.trans r1).trans r2).trans r3).trans r4).trans r5).trans r6).trans r7).trans r8).trans r9, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · dsimp only [b175.res, b195.res]; omega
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


private def eP : List (BitVec 32) := CODE_pack_sig.take 10
private def eD : List (BitVec 32) := (CODE_pack_sig.drop 10).take 29
private def eI : List (BitVec 32) := (CODE_pack_sig.drop 230).take 3
private def eA : List (BitVec 32) := (CODE_pack_sig.drop 233).take 3
private def eN : List (BitVec 32) := (CODE_pack_sig.drop 237).take 3
private def eL : List (BitVec 32) := (CODE_pack_sig.drop 240).take 4
private def eJ : List (BitVec 32) := (CODE_pack_sig.drop 244).take 2
private def eR : List (BitVec 32) := (CODE_restore.drop 4).take 10
shrincs_block ePSym := symRun {} eP 0x1000#64 20
shrincs_block eDSym := symRun {} eD 0x1000#64 40
shrincs_block eISym := symRun {} eI 0x1000#64 10
shrincs_block eASym := symRun {} eA 0x1000#64 10
shrincs_block eNSym := symRun {} eN 0x1000#64 10
shrincs_block eLSym := symRun {} eL 0x1000#64 10
shrincs_block eJSym := symRun {} eJ 0x1000#64 2
shrincs_block eRSym := symRun {} eR 0x1000#64 20
private theorem ePi : allPcIndep eP = true := rfl
private theorem eDi : allPcIndep eD = true := rfl
private theorem eIi : allPcIndep eI = true := rfl
private theorem eAi : allPcIndep eA = true := rfl
private theorem eNi : allPcIndep eN = true := rfl
private theorem eLi : allPcIndep eL = true := rfl
private theorem eJi : allPcIndep eJ = true := rfl
private theorem eRi : allPcIndep eR = true := rfl

/-! ### Digits 0 to 13 -/

private theorem memC_eq {s : MachineState} {a o : Word} {v : E} {m : SymMem} (h : a = o) : memEval s (({ base := none, off := o }, v) :: m) a = v.eval s :=
  pkMem_cons_eq h
private theorem memC_ne {s : MachineState} {a o : Word} {v : E} {m : SymMem} (h : a ≠ o) :
    memEval s (({ base := none, off := o }, v) :: m) a = memEval s m a := pkMem_cons_ne h

theorem ps_digs (p : ParsedSig) (hp : Encodable p) (s : MachineState) (hpc : s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 10)) (hs : PkIn s p) (hn : Digs s p 4 9) :
    ∃ t, ColdSteps s 29 29 t ∧ t.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 39) ∧ t.getReg .x19 = ADDR_SMALL_DIGS ∧
      RegsPreserved [.x5, .x6, .x19] s t ∧ MemEqOutside [(0x1800, 0x1fd0)] s t ∧ Digs t p 0 14 := by
  have r1 := symRun_cold_reloc eDSym eDi (CodeAt.sub codeAt_SG_pack_sig 10 29 (by decide)) s hpc (by trivial)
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
    have hd : ∀ c (h : c < 4), s.getMem (BitVec.ofNat 64 (0x10a8 + 16 * c)) >>> 41 = BitVec.ofNat 64 (p.auth0Rem ⟨c, h⟩ / 2 ^ 105) := fun c h => by
      have b : ∀ l : Fin 4, htAuth0HiRadix l.val * 2 ^ 105 ≤ 2 ^ 128 := by decide
      have h1 := lt_of_lt_of_le (hp.2.2.2.1 ⟨c, h⟩) (b _)
      have e : ADDR_CARRY + BitVec.ofNat 64 (16 * (c + 1)) + 8#64 = BitVec.ofNat 64 (0x10a8 + 16 * c) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_CARRY]; omega
      have e2 : p.carried c = p.auth0Rem ⟨c, h⟩ := dif_pos h
      rw [← e, (hs.carried c h).2, e2, bv_srli_toNat, bv_ofNat_toNat_of_lt (by omega), Nat.div_div_eq_div_mul]; rfl
    intro k _ hk
    rw [SymState.toState_getMem, dig_head p (show k < 17 by omega)]; dsimp only [eDSym.res]
    interval_cases k
    · rw [memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_eq (by decide)]; exact hs.ctr 0
    · rw [memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_eq (by decide)]; exact hs.ctr 1
    · rw [memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_eq (by decide)]; exact hs.ctr 2
    · rw [memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_eq (by decide)]; exact hs.ctr 3
    · rw [memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide)]; exact (hn 4 (by decide) (by decide)).trans (congrArg _ (dig_head p (by decide)))
    · rw [memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide)]; exact (hn 5 (by decide) (by decide)).trans (congrArg _ (dig_head p (by decide)))
    · rw [memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide)]; exact (hn 6 (by decide) (by decide)).trans (congrArg _ (dig_head p (by decide)))
    · rw [memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide)]; exact (hn 7 (by decide) (by decide)).trans (congrArg _ (dig_head p (by decide)))
    · rw [memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide)]; exact (hn 8 (by decide) (by decide)).trans (congrArg _ (dig_head p (by decide)))
    · rw [memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_eq (by decide)]; exact ht
    · rw [memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_eq (by decide)]; exact hd 0 (by decide)
    · rw [memC_ne (by decide), memC_ne (by decide), memC_eq (by decide)]; exact hd 1 (by decide)
    · rw [memC_ne (by decide), memC_eq (by decide)]; exact hd 2 (by decide)
    · rw [memC_eq (by decide)]; exact hd 3 (by decide)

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
    (hv : FracCodec.ofLimbs ls = FracCodec.encode smallRad (smallDigits p)) {i k : Nat} (hk : k < 32) (h : 32 * i + k < 1248) :
    (encodeSig p).getLsbD (8 * (2599 + 4 * i) + k) = (BitVec.ofNat 64 (ls.getD i 0)).getLsbD k := by
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, -⟩ := offs
  have o10 := off_bit
  rw [bits_encode p (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    show 8 * (2599 + 4 * i) + k - OFF_SMALL = 32 * i + k by omega, ← hv, ofLimbs_testBit ls hok i k (by omega) hk, ofNat_bit _ (by omega)]

structure InvL (p : ParsedSig) (ls : List Nat) (i : Nat) (s : MachineState) : Prop where
  pc : s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * (if i < 39 then 233 else 240))
  x8 : s.getReg .x8 = 0x50#64 + BitVec.ofNat 64 (2599 + 4 * i)
  x9 : s.getReg .x9 = ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i)
  x18 : s.getReg .x18 = 0x1938#64
  out : SigBytesAt s p (2599 + 4 * i)
  limbs : LimbsAt s ls

theorem limbA {i : Nat} (h : i < 40) : (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i)).toNat = 0x1800 + 8 * i := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SMALL_LIMBS]; omega

theorem LimbsAt.buf {s t : MachineState} {ls : List Nat} (h : LimbsAt s ls) (hm : MemEqOutside [(0x50, 0xb28)] s t) : LimbsAt t ls :=
  ⟨h.1, h.2.1, fun i hi => (hm _ fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; right; rw [limbA hi]; dsimp only; omega).trans (h.2.2 i hi)⟩

private theorem limb_step (p : ParsedSig) (ls : List Nat) (hv : FracCodec.ofLimbs ls = FracCodec.encode smallRad (smallDigits p)) :
    ∀ i < 39, ∀ s, InvL p ls i s → ∃ t k, k ≤ 25 ∧ ColdSteps s k k t ∧ InvL p ls (i + 1) t ∧ Fr s t := by
  intro i hi s h
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hpc := h.pc; rw [if_pos hi] at hpc
  have r1 := symRun_cold_reloc eASym eAi (CodeAt.sub codeAt_SG_pack_sig 233 3 (by decide)) s hpc
    (by dsimp only [Result.obligsSafe, Oblig.allSafe, eASym.res, Oblig.holdsSafe, Addr.eval, E.eval]
        rw [h.x9, BitVec.add_zero]; exact pkSAcc (by rw [limbA (by omega)]; unfold VM_LO; omega) (by rw [limbA (by omega)]; omega))
  set u := eASym.res.st.toState s _ with hu
  have ur : RegsPreserved [.x10, .x11, .x12] s u := regsPreserved_of_sym rfl s _
  have um : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  obtain ⟨v, r2, vp, vr, vm, vb⟩ := ps_store p 236 (jw 236) (ji 236 SG_PC_store_le_bytes) rfl rfl (by decide) u
    (by rw [hu, SymState.toState_pc]; dsimp only [eASym.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl) (2599 + 4 * i) 4 (BitVec.ofNat 64 (ls.getD i 0))
    (by decide) (by decide) (by omega) (by rw [hu, SymState.toState_getReg]; exact h.x8)
    (by rw [hu, SymState.toState_getReg]; dsimp only [eASym.res, RegFile.get, E.eval]; rw [h.x9]; exact h.limbs.2.2 i (by omega)) rfl (h.out.memEq um)
    (fun k hk => enc_limb h.limbs.1 h.limbs.2.1 hv hk (by omega))
  have vr' : RegsPreserved callerClob s v := (ur.pcWeaken (by decide)).pcComp vr
  have v9 := (vr' .x9 (by decide)).trans h.x9
  have r3 := symRun_cold_reloc eNSym eNi (CodeAt.sub codeAt_SG_pack_sig 237 3 (by decide)) v vp (by trivial)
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
    rw [vr' .x8 (by decide), h.x8, BitVec.add_assoc]; exact congrArg (0x50#64 + ·) (bv_ofNat_add (2599 + 4 * i) 4)
  · rw [ht, SymState.toState_getReg]; dsimp only [eNSym.res, RegFile.get, E.eval, BinOp.eval]; rw [v9, h9]
  · rw [tr .x18 (by decide), vr' .x18 (by decide), h.x18]

/-- `CODE_pack_sig[230..243]`. -/
theorem ps_limbs (p : ParsedSig) (ls : List Nat) (hv : FracCodec.ofLimbs ls = FracCodec.encode smallRad (smallDigits p)) (s : MachineState)
    (hpc : s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 230)) (h8 : s.getReg .x8 = 0x50#64 + BitVec.ofNat 64 2599) (hb : SigBytesAt s p 2599) (hl : LimbsAt s ls) :
    ∃ t k, k ≤ 1080 ∧ ColdSteps s k k t ∧ t.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 244) ∧ SigBytesAt t p 2755 ∧ Fr s t := by
  have r1 := symRun_cold_reloc eISym eIi (CodeAt.sub codeAt_SG_pack_sig 230 3 (by decide)) s hpc (by trivial)
  set u := eISym.res.st.toState s _ with hu
  have ur : RegsPreserved [.x9, .x18] s u := regsPreserved_of_sym rfl s _
  have um : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  obtain ⟨v, k, hk, r2, h, vF⟩ := loop_run (Inv := InvL p ls) 39 25 (limb_step p ls hv) u
    ⟨by rw [hu, SymState.toState_pc]; dsimp only [eISym.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl, (ur .x8 (by decide)).trans h8, rfl, rfl, hb.memEq um, hl.of_memEq um⟩
  have r3 := symRun_cold_reloc eLSym eLi (CodeAt.sub codeAt_SG_pack_sig 240 4 (by decide)) v h.pc (by trivial)
  exact ⟨_, _, by dsimp only [eISym.res, eLSym.res]; omega, (r1.trans r2).trans r3,
    by rw [SymState.toState_pc]; dsimp only [eLSym.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl,
    h.out.memEq (SymState.memEq_of_nil rfl v _),
    ((Fr.mk' ur (by decide) um).trans vF).trans (Fr.mk' (regsPreserved_of_sym (clob := [.x5]) rfl v _)
      (by decide) (SymState.memEq_of_nil rfl v _))⟩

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

theorem ps_prologue (s : MachineState) (hpc : s.pc = SG_PC_pack_sig) (N : Nat) (hN8 : N % 8 = 0)
    (hNsafe : N + 80 ≤ VM_LO ∨ VM_HI ≤ N) (hN : N + 80 ≤ 0x1000000)
    (hx : s.getReg .x2 = BitVec.ofNat 64 (N + 80)) :
    ∃ t, ColdSteps s 10 10 t ∧ t.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 10) ∧ t.getReg .x2 = BitVec.ofNat 64 N ∧
      RegsPreserved [.x2] s t ∧ MemEqOutside [(N, N + 80)] s t ∧ Saved s t N := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hT : ∀ o ≤ 80, (BitVec.ofNat 64 (N + o)).toNat = N + o := fun o ho => bv_ofNat_toNat_of_lt (by omega)
  have hA : ∀ o ≤ 64, o % 8 = 0 → safeAccessValid (BitVec.ofNat 64 (N + o)) 8 = true := fun o ho h8 => by
    rcases hNsafe with hlo | hhi
    · exact pkSAcc (by rw [hT o (by omega)]; omega) (by rw [hT o (by omega)]; omega)
    · exact pkSAccHi (by rw [hT o (by omega)]; omega) (by rw [hT o (by omega)]; unfold MEMORY_BYTES; omega) (by rw [hT o (by omega)]; omega)
  have a0 := sp_adr hx 0 18446744073709551536#64 (by decide)
  have a8 := sp_adr hx 8 18446744073709551544#64 (by decide)
  have a16 := sp_adr hx 16 18446744073709551552#64 (by decide)
  have a24 := sp_adr hx 24 18446744073709551560#64 (by decide)
  have a32 := sp_adr hx 32 18446744073709551568#64 (by decide)
  have a40 := sp_adr hx 40 18446744073709551576#64 (by decide)
  have a48 := sp_adr hx 48 18446744073709551584#64 (by decide)
  have a56 := sp_adr hx 56 18446744073709551592#64 (by decide)
  have a64 := sp_adr hx 64 18446744073709551600#64 (by decide)
  have r1 := symRun_cold_reloc ePSym ePi (CodeAt.sub codeAt_SG_pack_sig 0 10 (by decide)) s (hpc.trans (BitVec.add_zero _).symm)
    (by dsimp only [Result.obligsSafe, Oblig.allSafe, ePSym.res, Oblig.holdsSafe, Addr.eval, E.eval]
        rw [a0, a8, a16, a24, a32, a40, a48, a56, a64]
        exact ⟨hA 64 (by decide) rfl, hA 56 (by decide) rfl, hA 48 (by decide) rfl, hA 40 (by decide) rfl, hA 32 (by decide) rfl, hA 24 (by decide) rfl,
          hA 16 (by decide) rfl, hA 8 (by decide) rfl, hA 0 (by decide) rfl⟩)
  have ne : ∀ a b, a ≤ 80 → b ≤ 80 → a ≠ b → BitVec.ofNat 64 (N + a) ≠ BitVec.ofNat 64 (N + b) := fun a b ha hb h e => by
    have := congrArg BitVec.toNat e; rw [hT a ha, hT b hb] at this; omega
  refine ⟨_, r1, ?_, ?_, regsPreserved_of_sym rfl s _, ?_, ?_⟩
  · rw [SymState.toState_pc]; dsimp only [ePSym.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  · rw [SymState.toState_getReg]; dsimp only [ePSym.res, RegFile.get, E.eval, BinOp.eval]; rw [a0, Nat.add_zero]
  · apply SymState.memEqOutside; intro kv hkv a ha
    have ha := ha _ (List.mem_singleton.2 rfl); dsimp only at ha
    dsimp only [ePSym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · dsimp only [Addr.eval, E.eval]; rw [a64]; intro e; rw [e, hT 64 (by decide)] at ha; omega
    · dsimp only [Addr.eval, E.eval]; rw [a56]; intro e; rw [e, hT 56 (by decide)] at ha; omega
    · dsimp only [Addr.eval, E.eval]; rw [a48]; intro e; rw [e, hT 48 (by decide)] at ha; omega
    · dsimp only [Addr.eval, E.eval]; rw [a40]; intro e; rw [e, hT 40 (by decide)] at ha; omega
    · dsimp only [Addr.eval, E.eval]; rw [a32]; intro e; rw [e, hT 32 (by decide)] at ha; omega
    · dsimp only [Addr.eval, E.eval]; rw [a24]; intro e; rw [e, hT 24 (by decide)] at ha; omega
    · dsimp only [Addr.eval, E.eval]; rw [a16]; intro e; rw [e, hT 16 (by decide)] at ha; omega
    · dsimp only [Addr.eval, E.eval]; rw [a8]; intro e; rw [e, hT 8 (by decide)] at ha; omega
    · dsimp only [Addr.eval, E.eval]; rw [a0]; intro e; rw [e, hT 0 (by decide)] at ha; omega
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [SymState.toState_getMem] <;> dsimp only [ePSym.res]
    · rw [pkMem_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [a64]; exact ne _ _ (by decide) (by decide) (by decide)),
        pkMem_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [a56]; exact ne _ _ (by decide) (by decide) (by decide)),
        pkMem_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [a48]; exact ne _ _ (by decide) (by decide) (by decide)),
        pkMem_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [a40]; exact ne _ _ (by decide) (by decide) (by decide)),
        pkMem_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [a32]; exact ne _ _ (by decide) (by decide) (by decide)),
        pkMem_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [a24]; exact ne _ _ (by decide) (by decide) (by decide)),
        pkMem_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [a16]; exact ne _ _ (by decide) (by decide) (by decide)),
        pkMem_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [a8]; exact ne _ _ (by decide) (by decide) (by decide)),
        pkMem_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [a0])]; rfl
    · rw [pkMem_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [a64]; exact ne _ _ (by decide) (by decide) (by decide)),
        pkMem_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [a56]; exact ne _ _ (by decide) (by decide) (by decide)),
        pkMem_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [a48]; exact ne _ _ (by decide) (by decide) (by decide)),
        pkMem_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [a40]; exact ne _ _ (by decide) (by decide) (by decide)),
        pkMem_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [a32]; exact ne _ _ (by decide) (by decide) (by decide)),
        pkMem_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [a24]; exact ne _ _ (by decide) (by decide) (by decide)),
        pkMem_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [a16]; exact ne _ _ (by decide) (by decide) (by decide)),
        pkMem_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [a8])]; rfl
    · rw [pkMem_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [a64]; exact ne _ _ (by decide) (by decide) (by decide)),
        pkMem_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [a56]; exact ne _ _ (by decide) (by decide) (by decide)),
        pkMem_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [a48]; exact ne _ _ (by decide) (by decide) (by decide)),
        pkMem_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [a40]; exact ne _ _ (by decide) (by decide) (by decide)),
        pkMem_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [a32]; exact ne _ _ (by decide) (by decide) (by decide)),
        pkMem_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [a24]; exact ne _ _ (by decide) (by decide) (by decide)),
        pkMem_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [a16])]; rfl
    · rw [pkMem_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [a64]; exact ne _ _ (by decide) (by decide) (by decide)),
        pkMem_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [a56]; exact ne _ _ (by decide) (by decide) (by decide)),
        pkMem_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [a48]; exact ne _ _ (by decide) (by decide) (by decide)),
        pkMem_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [a40]; exact ne _ _ (by decide) (by decide) (by decide)),
        pkMem_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [a32]; exact ne _ _ (by decide) (by decide) (by decide)),
        pkMem_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [a24])]; rfl
    · rw [pkMem_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [a64]; exact ne _ _ (by decide) (by decide) (by decide)),
        pkMem_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [a56]; exact ne _ _ (by decide) (by decide) (by decide)),
        pkMem_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [a48]; exact ne _ _ (by decide) (by decide) (by decide)),
        pkMem_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [a40]; exact ne _ _ (by decide) (by decide) (by decide)),
        pkMem_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [a32])]; rfl
    · rw [pkMem_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [a64]; exact ne _ _ (by decide) (by decide) (by decide)),
        pkMem_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [a56]; exact ne _ _ (by decide) (by decide) (by decide)),
        pkMem_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [a48]; exact ne _ _ (by decide) (by decide) (by decide)),
        pkMem_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [a40])]; rfl
    · rw [pkMem_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [a64]; exact ne _ _ (by decide) (by decide) (by decide)),
        pkMem_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [a56]; exact ne _ _ (by decide) (by decide) (by decide)),
        pkMem_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [a48])]; rfl
    · rw [pkMem_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [a64]; exact ne _ _ (by decide) (by decide) (by decide)),
        pkMem_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [a56])]; rfl
    · rw [pkMem_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [a64])]; rfl

/-- `restore_s7`. -/
theorem ps_restore (s0 s : MachineState) (hpc : s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 244)) (N : Nat) (hN8 : N % 8 = 0)
    (hNsafe : N + 80 ≤ VM_LO ∨ VM_HI ≤ N) (hN : N + 80 ≤ 0x1000000)
    (hx : s.getReg .x2 = BitVec.ofNat 64 N) (hs : Saved s0 s N) (h0 : s0.getReg .x2 = BitVec.ofNat 64 (N + 80))
    (hr : RegsPreserved (.x2 :: .x19 :: bodyClob) s0 s) :
    ∃ t, ColdSteps s 13 13 t ∧ t.pc = s0.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved callerClob s0 t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hA : ∀ o ≤ 64, o % 8 = 0 → safeAccessValid (BitVec.ofNat 64 (N + o)) 8 = true := fun o ho h8 => by
    have : (BitVec.ofNat 64 (N + o)).toNat = N + o := bv_ofNat_toNat_of_lt (by omega)
    rcases hNsafe with hlo | hhi
    · exact pkSAcc (by rw [this]; omega) (by rw [this]; omega)
    · exact pkSAccHi (by rw [this]; omega) (by rw [this]; unfold MEMORY_BYTES; omega) (by rw [this]; omega)
  have r1 := symRun_cold_reloc eJSym eJi (CodeAt.sub codeAt_SG_pack_sig 244 2 (by decide)) s hpc (by trivial)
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
  have r2 := symRun_cold_reloc eRSym eRi (CodeAt.sub codeAt_SG_restore 4 10 (by decide)) u up
    (by dsimp only [Result.obligsSafe, Oblig.allSafe, eRSym.res, Oblig.holdsSafe, Addr.eval, E.eval]
        rw [b0, b8, b16, b24, b32, b40, b48, b56, b64]
        exact ⟨hA 64 (by decide) rfl, hA 56 (by decide) rfl, hA 48 (by decide) rfl, hA 40 (by decide) rfl, hA 32 (by decide) rfl, hA 24 (by decide) rfl,
          hA 16 (by decide) rfl, hA 8 (by decide) rfl, hA 0 (by decide) rfl⟩)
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
  have r3 := PSteps.of_ret (P := ColdPC) (codeAt_sgGuest_of_sign codeAt_SG_restore) 14 rfl v vp (vp ▸ restore_cold 14 (by decide))
  refine ⟨_, (r1.trans r2).trans r3, by rw [← v0]; rfl, fun r h => ?_, fun a => by rw [MachineState.getMem_setPC, vm, um]⟩
  rw [MachineState.getReg_setPC]
  by_cases h1 : r ∈ [Reg.x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · rw [vr r (by revert h h1; cases r <;> decide), ur r (by revert h h1; cases r <;> decide), hr r (by revert h h1; cases r <;> decide)]

theorem readBuffer_of_sigBytesAt {t : MachineState} {p : ParsedSig} (hsig : SigBytesAt t p 2755) : readBuffer t 80 S_BYTES = encodeSig p := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hi' : i < 8 * 2755 := hi
  rw [readBuffer_getLsbD t 80 S_BYTES i hi, ← bv_ofNat_add, show BitVec.ofNat 64 80 + BitVec.ofNat 64 (i / 8) = 0x50#64 + BitVec.ofNat 64 (i / 8) from rfl,
    hsig (i / 8) (by omega), BitVec.getLsbD_extractLsb', decide_eq_true (Nat.mod_lt i (by decide)), Bool.true_and, show 8 * (i / 8) + i % 8 = i by omega]

/-! ### The whole routine -/

/-- Host step/cycle budget for `pack_sig` on the cold VM (`21 * 80,000`). -/
def PACK_HYB_CYC : Nat := 1680000

/-- **`pack_sig` writes `encodeSig p` (`ColdSteps`).** -/
def PackSpecCold : Prop :=
  ∀ (s : MachineState) (p : ParsedSig) (nds : List Node) (gd : GoodDigest), s.pc = SG_PC_pack_sig → Encodable p → (∀ x ∈ nds, InMerkle x) →
    (∀ j : Fin N_MERKLE, p.hi j = (nds.getD j.val 0).toNat / 2 ^ 120) → p.stream = streamOf gd.pos nds → RodataAt s → PackMem s p nds → DigestInMem s gd →
    StackMS s 80 → ((s.getReg .x2).toNat ≤ VM_LO ∨ VM_HI + 80 ≤ (s.getReg .x2).toNat) → (s.getReg .x2).toNat ≤ RO_MS →
    ∃ t k cyc, k ≤ 80000 ∧ cyc ≤ 80000 ∧ ColdSteps s k cyc t ∧ Ret s t callerClob [(80, 2856), (0x1800, 0x1fd0), (0x3600, 0x3810), stk s 80] ∧
      readBuffer t 80 S_BYTES = encodeSig p

/-- **`pack_sig` writes `encodeSig p` (VM-safe `ColdSteps`).** -/
theorem packSig_cold : PackSpecCold := by
  intro s p nds gd hpc hp hmk hhi hstr hro hsig hdg hsp hsafe hhs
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
  have hNsafe : N + 80 ≤ VM_LO ∨ VM_HI ≤ N := by rcases hsafe with h1 | h2 <;> [exact Or.inl (by omega); exact Or.inr (by omega)]
  obtain ⟨a, r1, ap, a2, ar, am, as⟩ := ps_prologue s hpc N (by omega) hNsafe (by omega) hx
  have aS : PkIn a p := pkIn_of_memEqOutside sS am (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; left; dsimp only; omega)
    (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; left; dsimp only; omega)
  have aO : RodataAt a := rodataAt_of_memEqOutside hro am (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; show N + 80 ≤ 0xfffa70; omega)
  have aN : NdIn a nds gd.pos := ndIn_of_memEqOutside sN am (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; left; dsimp only; omega)
    (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; left; dsimp only; omega)
  have aD : Digs a p 4 9 := sD.keep (by decide) am (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; right; dsimp only; omega)
  obtain ⟨b, r2, bp, b19, br, bm, bd⟩ := ps_digs p hp a ap aS aD
  obtain ⟨c, kc, hkc, r3, cI, cF⟩ := ps_chains p b bp (pkIn_of_memEqOutside aS bm (by decide) (by decide)) b19 bd
  obtain ⟨d, kd, hkd, r4, dI, dF⟩ := ps_nodes hin hhN c cI (cF.nd (ndIn_of_memEqOutside aN bm (by decide) (by decide))) (cF.ro (rodataAt_of_memEqOutside aO bm (by decide)))
  obtain ⟨e, ke, hke, r5, eI, eF⟩ := ps_bits hstr d dI
  obtain ⟨f, kf, hkf, r6, fI, fF⟩ := ps_salt p e eI
  have bf : Fr b f := ((cF.trans dF).trans eF).trans fF
  obtain ⟨ls, g, kg, cg, hkg, hcg, r7, gp, gr, gm, gl, gv⟩ := ps_horner_spec p hp f fI.pc (bf.ro (rodataAt_of_memEqOutside aO bm (by decide))) fI.digs fI.limbs fI.x19
  have gF : Fr f g := ⟨gr.pcWeaken (by decide), gm.pcWeaken (by decide)⟩
  obtain ⟨h, kh, hkh, r8, hp', hb, hF⟩ := ps_limbs p ls gv g gp ((gr .x8 (by decide)).trans fI.x8) (fI.out.of_memEqOutside (by decide) gm (by decide)) gl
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
  obtain ⟨t, r9, tp, tr, tm⟩ := ps_restore s h hp' N (by omega) hNsafe (by omega) ((bh.1 .x2 (by decide)).trans ((br .x2 (by decide)).trans a2)) hS hx
    (((ar.pcWeaken (by decide)).pcComp (br.pcWeaken (by decide))).pcComp (bh.1.pcWeaken (by decide)))
  refine ⟨t, _, _, ?_, ?_, (((((((r1.trans r2).trans r3).trans r4).trans r5).trans r6).trans r7).trans r8).trans r9, ⟨tp, tr, ?_⟩,
    readBuffer_of_sigBytesAt (hb.memEq tm)⟩
  · omega
  · omega
  · rw [hstk]; intro x hx
    rw [tm, ah x fun r hr => hx r (by revert hr; simp only [bodyRange, List.mem_cons, List.not_mem_nil, or_false]; tauto), am x fun r hr => hx r (by
      simp only [List.mem_singleton] at hr; subst hr; simp)]

/-- **`pack_sig` writes `encodeSig p` (`HybRun`).** -/
def PackSpecHyb : Prop :=
  ∀ (s : MachineState) (p : ParsedSig) (nds : List Node) (gd : GoodDigest), s.pc = SG_PC_pack_sig → Encodable p → (∀ x ∈ nds, InMerkle x) →
    (∀ j : Fin N_MERKLE, p.hi j = (nds.getD j.val 0).toNat / 2 ^ 120) → p.stream = streamOf gd.pos nds → RodataAt s → PackMem s p nds → DigestInMem s gd →
    StackMS s 80 → ((s.getReg .x2).toNat ≤ VM_LO ∨ VM_HI + 80 ≤ (s.getReg .x2).toNat) → (s.getReg .x2).toNat ≤ RO_MS →
    HybRun s (pure ()) PACK_HYB_CYC (fun t _ c =>
      Ret s t callerClob [(80, 2856), (0x1800, 0x1fd0), (0x3600, 0x3810), stk s 80] ∧
      Cost c PACK_HYB_CYC 0 ∧
      readBuffer t 80 S_BYTES = encodeSig p)

theorem packSig_hyb_at {rb : Word} (hrb : validRegBase rb)
    (s : MachineState) (p : ParsedSig) (nds : List Node) (gd : GoodDigest)
    (hpc : s.pc = SG_PC_pack_sig) (hp : Encodable p) (hmk : ∀ x ∈ nds, InMerkle x)
    (hhi : ∀ j : Fin N_MERKLE, p.hi j = (nds.getD j.val 0).toNat / 2 ^ 120)
    (hstr : p.stream = streamOf gd.pos nds) (hro : RodataAt s) (hsig : PackMem s p nds) (hdg : DigestInMem s gd)
    (hsp : StackMS s 80) (hsafe : (s.getReg .x2).toNat ≤ VM_LO ∨ VM_HI + 80 ≤ (s.getReg .x2).toNat)
    (hhs : (s.getReg .x2).toNat ≤ RO_MS) :
    HybRunAt rb s (pure ()) PACK_HYB_CYC (fun t _ c =>
      Ret s t callerClob [(80, 2856), (0x1800, 0x1fd0), (0x3600, 0x3810), stk s 80] ∧
      Cost c PACK_HYB_CYC 0 ∧
      readBuffer t 80 S_BYTES = encodeSig p) := by
  obtain ⟨t, k, cyc, hk, hcyc, hcs, hret, hbuf⟩ :=
    packSig_cold s p nds gd hpc hp hmk hhi hstr hro hsig hdg hsp hsafe hhs
  refine (HybRunAt.of_cold_steps hrb hcs).conseq (by unfold PACK_HYB_CYC; omega) ?_
  rintro u _ c ⟨rfl, _, hcle, hbl, _⟩ _
  exact ⟨hret, ⟨by rw [hbl, Nat.mul_zero, Nat.zero_add]; unfold PACK_HYB_CYC; omega, by omega⟩, hbuf⟩

theorem packSig_hyb : PackSpecHyb := fun s p nds gd hpc hp hmk hhi hstr hro hsig hdg hsp hsafe hhs =>
  packSig_hyb_at (Or.inl rfl) s p nds gd hpc hp hmk hhi hstr hro hsig hdg hsp hsafe hhs

end ShrincsGolfCandidate.S2769.Machine.PackP
