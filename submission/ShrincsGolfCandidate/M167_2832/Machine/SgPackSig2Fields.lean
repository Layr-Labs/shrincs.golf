import ShrincsGolfCandidate.M167_2832.Machine.SgPackSig2Nodes

/-!
# `M167_2832` Compact `pack_sig`: Carries, `r97`, `D[9]`, `D[10]`, Counters (`SgPackSig2Fields.lean`)

Instructions `33..58`: `D[9]` (the 5 spare mid bits), the 5 carry records with `D[4..8]`, the `r97` record
with `D[10]`, and the counters `D[0..3]`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgPackSig2

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.LeafByteSpecs
open ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsCommon
open ShrincsGolfCandidate.M167_2832.Machine.SgHtLeafSkipProof
open ShrincsGolfCandidate.M167_2832.Machine.SgHtSubtreeBase
open ShrincsGolfCandidate.M167_2832.Machine.SgPackSigCommon
open ShrincsGolfCandidate.M167_2832.Machine.SgPackSigTail
open ShrincsGolfCandidate.M167_2832.Machine.SgMilli

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### 1. Helpers -/

theorem encodeSig_byte_r1_hi2 (p : ParsedSig) (c b : Nat) (hc : c < 5) (hb : b < 5) :
    (encodeSig p).extractLsb' (8 * (2550 + 13 * c + 8 + b)) 8 =
      (BitVec.ofNat 64 (p.carryRem ⟨c, hc⟩ / 2 ^ 64)).extractLsb' (8 * b) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro bit hbit
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
  simp only [encodeSig, getLsbD_bitVecOfFn,
    show 8 * (2550 + 13 * c + 8 + b) + bit < 8 * S_BYTES by unfold S_BYTES; omega,
    show ¬ (8 * (2550 + 13 * c + 8 + b) + bit < BIT_OFF_R1) by unfold BIT_OFF_R1 REGION0_BYTES; omega,
    show 8 * (2550 + 13 * c + 8 + b) + bit < BIT_OFF_R2 by unfold BIT_OFF_R2 REGION0_BYTES REGION1_BYTES; omega,
    show (8 * (2550 + 13 * c + 8 + b) + bit - BIT_OFF_R1) / 104 = c by unfold BIT_OFF_R1 REGION0_BYTES; omega,
    show (8 * (2550 + 13 * c + 8 + b) + bit - BIT_OFF_R1) % 104 = 64 + (8 * b + bit) by unfold BIT_OFF_R1 REGION0_BYTES; omega,
    hbit, ↓reduceDIte, decide_true, Bool.true_and]
  rw [← BitVec.testBit_toNat, BitVec.toNat_ofNat, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  simp only [show 8 * b + bit < 64 by omega, decide_true, Bool.true_and]
  rw [Nat.add_comm (8 * b + bit) 64]

/-- The small digits `D[j]` for `P j` are in place (when `p` is encodable). -/
def DigSet (s : MachineState) (p : ParsedSig) (P : Nat → Prop) : Prop :=
  Encodable p → ∀ j < 181, P j → DigAt s p j

theorem DigSet.mono {s : MachineState} {p : ParsedSig} {P Q : Nat → Prop} (h : DigSet s p P)
    (hq : ∀ j, Q j → P j) : DigSet s p Q := fun hp j hj hQ => h hp j hj (hq j hQ)

theorem DigSet.write {s t : MachineState} {p : ParsedSig} {P : Nat → Prop} {rs : List (Nat × Nat)} (w : Nat)
    (h : DigSet s p P) (hm : MemEqOutside rs s t)
    (hout : ∀ j < 181, j ≠ w → ∀ rng ∈ rs, 0x1a00 + 8 * j < rng.1 ∨ rng.2 ≤ 0x1a00 + 8 * j)
    (hw : Encodable p → DigAt t p w) : DigSet t p (fun j => P j ∨ j = w) := by
  intro hp j hj hPj
  by_cases hjw : j = w
  · subst hjw; exact hw hp
  · rcases hPj with hPj | hPj
    · unfold DigAt
      have hjN : (BitVec.ofNat 64 (0x1a00 + 8 * j)).toNat = 0x1a00 + 8 * j := bv_ofNat_toNat_of_lt (by omega)
      rw [hm _ (fun rng hr => by rw [hjN]; exact hout j hj hjw rng hr)]
      exact h hp j hj hPj
    · exact absurd hPj hjw

theorem DigSet.keep {s t : MachineState} {p : ParsedSig} {P : Nat → Prop} {rs : List (Nat × Nat)}
    (h : DigSet s p P) (hm : MemEqOutside rs s t)
    (hout : ∀ j < 181, ∀ rng ∈ rs, 0x1a00 + 8 * j < rng.1 ∨ rng.2 ≤ 0x1a00 + 8 * j) : DigSet t p P := by
  intro hp j hj hPj
  unfold DigAt
  have hjN : (BitVec.ofNat 64 (0x1a00 + 8 * j)).toNat = 0x1a00 + 8 * j := bv_ofNat_toNat_of_lt (by omega)
  rw [hm _ (fun rng hr => by rw [hjN]; exact hout j hj rng hr)]
  exact h hp j hj hPj

theorem SigRange.keepHigh {s t : MachineState} {p : ParsedSig} {lo hi : Nat} {rs : List (Nat × Nat)}
    (h : SigRange s p lo hi) (hhi : hi ≤ 2803) (hm : MemEqOutside rs s t)
    (hout : ∀ rng ∈ rs, 0xb60 ≤ rng.1) : SigRange t p lo hi := by
  intro k hk1 hk2
  have hkN : (BitVec.ofNat 64 (0x50 + k)).toNat = 0x50 + k := bv_ofNat_toNat_of_lt (by omega)
  unfold MachineState.getByte
  rw [hm _ (fun rng hr => by left; rw [alignToDword_toNat, hkN]; have := hout rng hr; omega)]
  exact h k hk1 hk2

theorem SigRange.keepBytes {s t : MachineState} {p : ParsedSig} {lo hi : Nat}
    (h : SigRange s p lo hi)
    (hb : ∀ k, lo ≤ k → k < hi → t.getByte (BitVec.ofNat 64 (0x50 + k)) = s.getByte (BitVec.ofNat 64 (0x50 + k))) :
    SigRange t p lo hi := fun k hk1 hk2 => (hb k hk1 hk2).trans (h k hk1 hk2)

theorem ps2_out3 {x : Word} (h1 : 0xb60 ≤ x.toNat) (h2 : x.toNat < 0x1a00) :
    ∀ rng ∈ [((0x50 : Nat), (0xb60 : Nat)), ((0x1a00 : Nat), (0x1fb0 : Nat))], x.toNat < rng.1 ∨ rng.2 ≤ x.toNat := by
  intro rng hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · right; dsimp only; omega
  · left; dsimp only; omega

theorem bvA (x : Word) {a c : Nat} (b : Nat) (hx : x = BitVec.ofNat 64 a) (h : a + b = c) :
    x + BitVec.ofNat 64 b = BitVec.ofNat 64 c := by rw [hx, bv_ofNat_add, h]

theorem bv_ofNat_congr {a b : Nat} (h : a = b) : BitVec.ofNat 64 a = BitVec.ofNat 64 b := h ▸ rfl

def ps2CarryClob : List Reg := [.x1, .x5, .x10, .x11, .x12, .x13, .x31, .x18, .x20]

/-! ### 2. One carry record (idx 39..44) -/

theorem ps2_carry_iter {image : Image} (hc : PackSig2Code image) (p : ParsedSig) (s0 : MachineState)
    (hpm : ParsedSigInMem s0 p) (c : Nat) (hc5 : c < 5) (s : MachineState)
    (hpc : s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 39))
    (hm0 : MemEqOutside [(0x50, 0xb60), (0x1a00, 0x1fb0)] s0 s)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 (0x50 + (2550 + 13 * c)))
    (h20 : s.getReg .x20 = BitVec.ofNat 64 (0x1090 + 16 * c))
    (h18 : s.getReg .x18 = BitVec.ofNat 64 (0x1a20 + 8 * c))
    (h9 : s.getReg .x9 = BitVec.ofNat 64 0x1a48) (h8 : s.getReg .x8 = BitVec.ofNat 64 5)
    (hsig : SigRange s p 0 (2550 + 13 * c)) (hmid : SigRange s p 2626 2642)
    (P : Nat → Prop) (hdig : DigSet s p P) :
    ∃ st t, Steps image s st st t ∧ st ≤ 70 ∧
      (c + 1 < 5 → t.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 39)) ∧
      (c + 1 = 5 → t.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 45)) ∧
      MemEqOutside [(0x50, 0xb60), (0x1a00, 0x1fb0)] s0 t ∧
      t.getReg .x10 = BitVec.ofNat 64 (0x50 + (2550 + 13 * (c + 1))) ∧
      t.getReg .x20 = BitVec.ofNat 64 (0x1090 + 16 * (c + 1)) ∧
      t.getReg .x18 = BitVec.ofNat 64 (0x1a20 + 8 * (c + 1)) ∧
      RegsPreserved ps2CarryClob s t ∧
      SigRange t p 0 (2550 + 13 * (c + 1)) ∧ SigRange t p 2626 2642 ∧
      DigSet t p (fun j => P j ∨ j = 4 + c) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hsrcN : (BitVec.ofNat 64 (0x1090 + 16 * c)).toNat = 0x1090 + 16 * c := bv_ofNat_toNat_of_lt (by omega)
  have hsrc8 : (BitVec.ofNat 64 (0x1090 + 16 * c) + 8#64).toNat = 0x1098 + 16 * c := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  obtain ⟨hlo0, hhi0⟩ := hpm.2.2.2.1 ⟨c, hc5⟩
  have haddr : ADDR_CARRY_REM + BitVec.ofNat 64 (16 * c) = BitVec.ofNat 64 (0x1090 + 16 * c) := by
    rw [show ADDR_CARRY_REM = BitVec.ofNat 64 0x1090 from rfl, bv_ofNat_add]
  rw [haddr] at hlo0 hhi0
  have hs_lo : s.getMem (BitVec.ofNat 64 (0x1090 + 16 * c)) = BitVec.ofNat 64 (p.carryRem ⟨c, hc5⟩ % 2 ^ 64) := by
    rw [hm0 _ (ps2_out3 (by rw [hsrcN]; omega) (by rw [hsrcN]; omega))]; exact hlo0
  have hs_hi : s.getMem (BitVec.ofNat 64 (0x1090 + 16 * c) + 8#64) = BitVec.ofNat 64 (p.carryRem ⟨c, hc5⟩ / 2 ^ 64) := by
    rw [hm0 _ (ps2_out3 (by rw [hsrc8]; omega) (by rw [hsrc8]; omega))]; exact hhi0
  -- 1. record (8 + 5 bytes)
  obtain ⟨s1, hst1, hs1pc, hs1_10, hs1_13, hs1pr, hs1m, hs1b0, hs1b1, hs1bo⟩ :=
    ps2_rec hc 39 0x0cc00fef#32 0xcc#21 rfl rfl (by decide) s hpc (0x50 + (2550 + 13 * c)) 5 (by decide) (by decide)
      (by omega) (by omega) (BitVec.ofNat 64 (0x1090 + 16 * c)) (by rw [hsrcN]; omega) (by rw [hsrcN]; omega)
      (by rw [hsrcN]; omega) h10 h8 h20
  have hs1r : ∀ r, r ∉ [.x1, .x5, .x10, .x11, .x12, .x13, .x31] → s1.getReg r = s.getReg r := hs1pr
  have hs1_18 : s1.getReg .x18 = BitVec.ofNat 64 (0x1a20 + 8 * c) := (hs1r .x18 (by decide)).trans h18
  have hs1_9 : s1.getReg .x9 = BitVec.ofNat 64 0x1a48 := (hs1r .x9 (by decide)).trans h9
  have hs1_20 : s1.getReg .x20 = BitVec.ofNat 64 (0x1090 + 16 * c) := (hs1r .x20 (by decide)).trans h20
  have hD18N : (BitVec.ofNat 64 (0x1a20 + 8 * c)).toNat = 0x1a20 + 8 * c := bv_ofNat_toNat_of_lt (by omega)
  -- 2. C1 (idx 40..44): `srli t0, a3, 40; sd t0, 0(s2); addi s4, 16; addi s2, 8; bltu s2, s1`
  have hst2 := symRun_reloc psC1Sym psIndepC1 (CodeAt.sub hc.ps 40 5 (by decide)) s1 hs1pc
    (by dsimp only [Result.obligs, Oblig.all, psC1Sym.res, Oblig.holds, Addr.eval, E.eval]
        rw [hs1_18, BitVec.add_zero]; exact bgsAccessValid8 (by rw [hD18N]; omega) (by rw [hD18N]; omega))
  set t := psC1Sym.res.st.toState s1
    (psC1Sym.res.pc.eval s1 + ((SG_PC_pack_sig + BitVec.ofNat 64 (4 * 40)) - 0x1000#64)) with ht
  have htpr : RegsPreserved [.x5, .x18, .x20] s1 t := regsPreserved_of_sym psPresC1 s1 _
  have h18' : s1.getReg .x18 + 8#64 = BitVec.ofNat 64 (0x1a20 + 8 * (c + 1)) := bvA _ 8 hs1_18 (by omega)
  have htm : MemEqOutside [(0x1a20 + 8 * c, 0x1a20 + 8 * c + 8)] s1 t := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [psC1Sym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
    dsimp only [Addr.eval, E.eval]
    rw [hs1_18, BitVec.add_zero]
    intro heq; subst heq
    rcases ha _ (List.mem_cons_self ..) with h | h <;> (dsimp only at h; rw [hD18N] at h; omega)
  have htD : t.getMem (BitVec.ofNat 64 (0x1a20 + 8 * c)) = s1.getReg .x13 >>> (40 : Nat) := by
    rw [ht, SymState.toState_getMem]; dsimp only [psC1Sym.res]
    rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hs1_18, BitVec.add_zero])]
    dsimp only [E.eval, BinOp.eval, RegFile.get]
    rw [show (40#64 : Word).toNat % 64 = 40 from rfl]
  have htb : ∀ x : Word, x.toNat < 0xb60 → t.getByte x = s1.getByte x := by
    intro x hx; unfold MachineState.getByte
    rw [htm _ (fun rng hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
      left; rw [alignToDword_toNat]; dsimp only; omega)]
  refine ⟨_, t, Steps.of_eq (hst1.trans hst2) rfl (by simp [psC1Sym.res]),
    by first | omega | (simp [psC1Sym.res] <;> omega), fun hlt => ?_, fun heq => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht, SymState.toState_pc]; dsimp only [psC1Sym.res]
    rw [sgEval_ite_true (by
      dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [h18', hs1_9]
      simp [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : 0x1a20 + 8 * (c + 1) < 2 ^ 64)]; omega)]
    dsimp only [E.eval]; exact bv_reloc_off _ _ _ _ (by decide)
  · rw [ht, SymState.toState_pc]; dsimp only [psC1Sym.res]
    rw [sgEval_ite_false (by
      dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [h18', hs1_9]
      simp [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : 0x1a20 + 8 * (c + 1) < 2 ^ 64)]; omega)]
    dsimp only [E.eval]; exact bv_reloc_off _ _ _ _ (by decide)
  · intro a ha
    have ha1 := ha _ (List.mem_cons_self ..)
    have ha2 := ha _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    dsimp only at ha1 ha2
    rw [htm a (fun rng hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; dsimp only; omega),
      hs1m a (fun rng hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; dsimp only; omega),
      hm0 a ha]
  · rw [htpr .x10 (by decide), hs1_10]; all_goals exact bv_ofNat_congr (by omega)
  · rw [ht, SymState.toState_getReg]; dsimp only [psC1Sym.res, RegFile.get, E.eval, BinOp.eval]
    exact bvA _ 16 hs1_20 (by omega)
  · rw [ht, SymState.toState_getReg]; dsimp only [psC1Sym.res, RegFile.get, E.eval, BinOp.eval]
    exact h18'
  · exact (hs1pr.sgWeaken (by decide)).sgComp (htpr.sgWeaken (by decide))
  · intro k hk1 hk2
    have hkN : (BitVec.ofNat 64 (0x50 + k)).toNat = 0x50 + k := bv_ofNat_toNat_of_lt (by omega)
    rw [htb _ (by rw [hkN]; omega)]
    by_cases hk : k < 2550 + 13 * c
    · rw [hs1bo _ (fun j hj => bv_ofNat_ne_of_lt (by omega) (by omega) (by omega))]; exact hsig k hk1 hk
    · by_cases hk8 : k < 2550 + 13 * c + 8
      · rw [show 0x50 + k = 0x50 + (2550 + 13 * c) + (k - (2550 + 13 * c)) by omega,
          hs1b0 (k - (2550 + 13 * c)) (by omega), hs_lo,
          show k = 2550 + 13 * c + (k - (2550 + 13 * c)) by omega,
          encodeSig_byte_r1_lo p c (k - (2550 + 13 * c)) hc5 (by omega)]
        congr 2; omega
      · rw [show 0x50 + k = 0x50 + (2550 + 13 * c) + 8 + (k - (2550 + 13 * c) - 8) by omega,
          hs1b1 (k - (2550 + 13 * c) - 8) (by omega), hs_hi,
          show k = 2550 + 13 * c + 8 + (k - (2550 + 13 * c) - 8) by omega,
          encodeSig_byte_r1_hi2 p c (k - (2550 + 13 * c) - 8) hc5 (by omega)]
        congr 2; omega
  · intro k hk1 hk2
    have hkN : (BitVec.ofNat 64 (0x50 + k)).toNat = 0x50 + k := bv_ofNat_toNat_of_lt (by omega)
    rw [htb _ (by rw [hkN]; omega), hs1bo _ (fun j hj => bv_ofNat_ne_of_lt (by omega) (by omega) (by omega))]
    exact hmid k hk1 hk2
  · have hd1 : DigSet s1 p P := hdig.keep hs1m (fun j hj rng hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; right; dsimp only; omega)
    refine hd1.write (4 + c) htm (fun j hj hne rng hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; dsimp only; omega) (fun hp => ?_)
    unfold DigAt
    rw [show 0x1a00 + 8 * (4 + c) = 0x1a20 + 8 * c by omega, htD, hs1_13, hs_hi, bv_srli_toNat,
      bv_ofNat_toNat_of_lt (by have := ps_carryRem_lt hp c hc5; omega), Nat.div_div_eq_div_mul,
      show (2 : Nat) ^ 64 * 2 ^ 40 = 2 ^ 104 by norm_num, (smallDigitsOf_getD_eq p).2.1 c hc5]

/-! ### 3. The carry loop (idx 39..44, 5 iterations) -/

theorem ps2_carry_loop {image : Image} (hc : PackSig2Code image) (p : ParsedSig) (s0 : MachineState)
    (hpm : ParsedSigInMem s0 p) :
    ∀ (m c : Nat) (s : MachineState), c + m = 5 → 0 < m →
      s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 39) →
      MemEqOutside [(0x50, 0xb60), (0x1a00, 0x1fb0)] s0 s →
      s.getReg .x10 = BitVec.ofNat 64 (0x50 + (2550 + 13 * c)) →
      s.getReg .x20 = BitVec.ofNat 64 (0x1090 + 16 * c) →
      s.getReg .x18 = BitVec.ofNat 64 (0x1a20 + 8 * c) →
      s.getReg .x9 = BitVec.ofNat 64 0x1a48 → s.getReg .x8 = BitVec.ofNat 64 5 →
      SigRange s p 0 (2550 + 13 * c) → SigRange s p 2626 2642 →
      ∀ (P : Nat → Prop), DigSet s p P →
      ∃ st t, Steps image s st st t ∧ st ≤ 70 * m ∧
        t.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 45) ∧
        MemEqOutside [(0x50, 0xb60), (0x1a00, 0x1fb0)] s0 t ∧
        t.getReg .x10 = BitVec.ofNat 64 (0x50 + 2615) ∧
        t.getReg .x20 = BitVec.ofNat 64 (0x1090 + 80) ∧
        RegsPreserved ps2CarryClob s t ∧
        SigRange t p 0 2615 ∧ SigRange t p 2626 2642 ∧
        DigSet t p (fun j => P j ∨ (4 + c ≤ j ∧ j < 9)) := by
  intro m
  induction m with
  | zero => intro _ _ _ hm; omega
  | succ m ih =>
    intro c s hcm _ hpc hm0 h10 h20 h18 h9 h8 hsig hmid P hdig
    obtain ⟨st, t, hst, hstle, htpcL, htpcE, htm, ht10, ht20, ht18, htpr, htsig, htmid, htdig⟩ :=
      ps2_carry_iter hc p s0 hpm c (by omega) s hpc hm0 h10 h20 h18 h9 h8 hsig hmid P hdig
    by_cases hlast : c + 1 = 5
    · refine ⟨st, t, hst, by omega, htpcE hlast, htm, ?_, ?_, htpr, ?_, htmid, ?_⟩
      · rw [ht10, hlast]
      · rw [ht20, hlast]
      · rw [show 2615 = 2550 + 13 * (c + 1) by omega]; exact htsig
      · exact htdig.mono (fun j hj => by rcases hj with hj | hj; exact Or.inl hj; right; omega)
    · obtain ⟨st', t', hst', hst'le, ht'pc, ht'm, ht'10, ht'20, ht'pr, ht'sig, ht'mid, ht'dig⟩ :=
        ih (c + 1) t (by omega) (by omega) (htpcL (by omega)) htm ht10 ht20 ht18
          ((htpr .x9 (by decide)).trans h9) ((htpr .x8 (by decide)).trans h8) htsig htmid _ htdig
      refine ⟨st + st', t', hst.trans hst', by rw [Nat.mul_succ]; omega, ht'pc, ht'm, ht'10, ht'20,
        htpr.sgComp ht'pr, ht'sig, ht'mid, ht'dig.mono (fun j hj => ?_)⟩
      rcases hj with hj | hj
      · exact Or.inl (Or.inl hj)
      · by_cases hjc : j = 4 + c
        · exact Or.inl (Or.inr hjc)
        · exact Or.inr ⟨by omega, hj.2⟩

/-! ### 4. Instructions 33..58 -/

def ps2FieldsClob : List Reg := [.x1, .x5, .x8, .x9, .x10, .x11, .x12, .x13, .x18, .x20, .x31]

theorem ps2_out_dig {j : Nat} (hj : j < 181) (rs : List (Nat × Nat)) (hrs : rs = [(0x50, 0xb60)]) :
    ∀ rng ∈ rs, 0x1a00 + 8 * j < rng.1 ∨ rng.2 ≤ 0x1a00 + 8 * j := by
  subst hrs; intro rng hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
  right; dsimp only; omega

theorem ps2_fields {image : Image} (hc : PackSig2Code image) (p : ParsedSig) (s0 : MachineState)
    (hpm : ParsedSigInMem s0 p) (s : MachineState)
    (hpc : s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 33))
    (hm0 : MemEqOutside [(0x50, 0xb60), (0x1a00, 0x1fb0)] s0 s)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 (0x50 + 2550))
    (h19 : s.getReg .x19 = BitVec.ofNat 64 0x1a00)
    (hsig : SigRange s p 0 2550) (hmid : SigRange s p 2626 2642)
    (hdig : Encodable p → ∀ j < 170, DigAt s p (11 + j))
    (ht5 : T5Inv p 133 (s.getReg .x30)) :
    ∃ st t, Steps image s st st t ∧ st ≤ 430 ∧
      t.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 59) ∧
      MemEqOutside [(0x50, 0xb60), (0x1a00, 0x1fb0)] s0 t ∧
      RegsPreserved ps2FieldsClob s t ∧
      SigRange t p 0 2642 ∧
      (Encodable p → ∀ j < 181, DigAt t p j) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  -- 0. N7 (idx 33..38): `sd t5, 72(s3)`; s4 = 0x1090, s2 = s3+32, s1 = s3+72, s0 = 5
  have hst1 := symRun_reloc psN7Sym psIndepN7 (CodeAt.sub hc.ps 33 6 (by decide)) s hpc
    (by dsimp only [Result.obligs, Oblig.all, psN7Sym.res, Oblig.holds, Addr.eval, E.eval]; rw [h19]; decide)
  set u1 := psN7Sym.res.st.toState s
    (psN7Sym.res.pc.eval s + ((SG_PC_pack_sig + BitVec.ofNat 64 (4 * 33)) - 0x1000#64)) with hu1
  have hu1pc : u1.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 39) := by
    rw [hu1, SymState.toState_pc]; dsimp only [psN7Sym.res, E.eval]; exact bv_reloc_off _ _ _ _ (by decide)
  have hu1pr : RegsPreserved [.x8, .x9, .x18, .x20] s u1 := regsPreserved_of_sym psPresN7 s _
  have hu1_20 : u1.getReg .x20 = BitVec.ofNat 64 (0x1090 + 16 * 0) := by
    rw [hu1, SymState.toState_getReg]; dsimp only [psN7Sym.res, RegFile.get, E.eval, BinOp.eval]
    all_goals (first | rfl | decide)
  have hu1_18 : u1.getReg .x18 = BitVec.ofNat 64 (0x1a20 + 8 * 0) := by
    rw [hu1, SymState.toState_getReg]; dsimp only [psN7Sym.res, RegFile.get, E.eval, BinOp.eval]
    rw [h19]; first | rfl | decide
  have hu1_9 : u1.getReg .x9 = BitVec.ofNat 64 0x1a48 := by
    rw [hu1, SymState.toState_getReg]; dsimp only [psN7Sym.res, RegFile.get, E.eval, BinOp.eval]
    rw [h19]; first | rfl | decide
  have hu1_8 : u1.getReg .x8 = BitVec.ofNat 64 5 := by
    rw [hu1, SymState.toState_getReg]; dsimp only [psN7Sym.res, RegFile.get, E.eval, BinOp.eval]
    all_goals (first | rfl | decide)
  have hu1m : MemEqOutside [(0x1a48, 0x1a50)] s u1 := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [psN7Sym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
    dsimp only [Addr.eval, E.eval]
    rw [h19]
    intro heq; subst heq
    rcases ha _ (List.mem_cons_self ..) with h | h <;> (dsimp only at h; revert h; decide)
  have hbits : ∀ k < 64, (s.getReg .x30).getLsbD k =
      if hk : k < 5 then (p.chainLike ⟨128 + k, by unfold N_CHAIN_LIKE; omega⟩).getLsbD 120 else false := by
    intro k hk
    rw [ht5 (by decide) k hk, show 133 % 8 = 5 from rfl]
    by_cases hk5 : k < 5
    · rw [dif_pos hk5]; simp only [hk5, decide_true, Bool.true_and]
      unfold cbit; rw [dif_pos (by omega)]
      all_goals (first | rfl | simp only [show 8 * (133 / 8) + k = 128 + k by omega])
    · rw [dif_neg hk5]; simp [hk5]
  have hu1D9 : u1.getMem (BitVec.ofNat 64 (0x1a00 + 8 * 9)) = BitVec.ofNat 64 ((smallDigitsOf p).getD 9 0) := by
    rw [hu1, SymState.toState_getMem]; dsimp only [psN7Sym.res]
    rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [h19]; decide)]
    dsimp only [E.eval, RegFile.get]
    exact mid7_word_eq p _ hbits
  have hu1m0 : MemEqOutside [(0x50, 0xb60), (0x1a00, 0x1fb0)] s0 u1 := by
    intro a ha
    have ha2 := ha _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    dsimp only at ha2
    rw [hu1m a (fun rng hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; dsimp only; omega), hm0 a ha]
  have hu1sig : SigRange u1 p 0 (2550 + 13 * 0) := (hsig.keepHigh (by decide) hu1m (by
    intro rng hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; decide))
  have hu1mid : SigRange u1 p 2626 2642 := hmid.keepHigh (by decide) hu1m (by
    intro rng hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; decide)
  have hd0 : DigSet s p (fun j => 11 ≤ j) := fun hp j hj hP => by
    have := hdig hp (j - 11) (by omega); rwa [show 11 + (j - 11) = j by omega] at this
  have hd1 : DigSet u1 p (fun j => 11 ≤ j ∨ j = 9) := hd0.write 9 hu1m (fun j hj hne rng hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; dsimp only; omega)
    (fun _ => hu1D9)
  -- 1. carries
  obtain ⟨st2, u2, hst2, hst2le, hu2pc, hu2m0, hu2_10, hu2_20, hu2pr, hu2sig, hu2mid, hd2⟩ :=
    ps2_carry_loop hc p s0 hpm 5 0 u1 rfl (by decide) hu1pc hu1m0
      ((hu1pr .x10 (by decide)).trans h10) hu1_20 hu1_18 hu1_9 hu1_8 hu1sig hu1mid _ hd1
  have hu2r : ∀ r, r ∉ ps2CarryClob → u2.getReg r = u1.getReg r := hu2pr
  -- 2. C2 (idx 45..46): s4 -= 128; s0 = 3
  have hst3 := symRun_reloc psC2Sym psIndepC2 (CodeAt.sub hc.ps 45 2 (by decide)) u2 hu2pc
    (by simp [Result.obligs, psC2Sym.res, Oblig.all])
  set u3 := psC2Sym.res.st.toState u2
    (psC2Sym.res.pc.eval u2 + ((SG_PC_pack_sig + BitVec.ofNat 64 (4 * 45)) - 0x1000#64)) with hu3
  have hu3pc : u3.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 47) := by
    rw [hu3, SymState.toState_pc]; dsimp only [psC2Sym.res, E.eval]; exact bv_reloc_off _ _ _ _ (by decide)
  have hu3pr : RegsPreserved [.x8, .x20] u2 u3 := regsPreserved_of_sym psPresC2 u2 _
  have hu3m : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil psMemC2 u2 _
  have hu3_20 : u3.getReg .x20 = BitVec.ofNat 64 0x1060 := by
    rw [hu3, SymState.toState_getReg]; dsimp only [psC2Sym.res, RegFile.get, E.eval, BinOp.eval]
    rw [hu2_20]; first | rfl | decide
  have hu3_8 : u3.getReg .x8 = BitVec.ofNat 64 3 := by
    rw [hu3, SymState.toState_getReg]; dsimp only [psC2Sym.res, RegFile.get, E.eval, BinOp.eval]
    all_goals (first | rfl | decide)
  have hu3_10 : u3.getReg .x10 = BitVec.ofNat 64 (0x50 + 2615) := (hu3pr .x10 (by decide)).trans hu2_10
  have hu3m0 : MemEqOutside [(0x50, 0xb60), (0x1a00, 0x1fb0)] s0 u3 := fun a ha => (hu3m a).trans (hu2m0 a ha)
  have hR97 : (BitVec.ofNat 64 0x1060 : Word) = ADDR_R97 := rfl
  have hu3_rlo : u3.getMem (BitVec.ofNat 64 0x1060) = BitVec.ofNat 64 (p.r.toNat % 2 ^ 64) := by
    rw [hu3m0 _ (ps2_out3 (by decide) (by decide)), hR97]; exact hpm.1
  have hu3_rhi : u3.getMem (BitVec.ofNat 64 0x1060 + 8#64) = BitVec.ofNat 64 (p.r.toNat / 2 ^ 64) := by
    rw [hu3m0 _ (ps2_out3 (by decide) (by decide)), hR97]; exact hpm.2.1
  -- 3. r97 record (8 + 3 bytes)
  obtain ⟨u4, hst4, hu4pc, _, hu4_13, hu4pr, hu4m, hu4b0, hu4b1, hu4bo⟩ :=
    ps2_rec hc 47 0x0ac00fef#32 0xac#21 rfl rfl (by decide) u3 hu3pc (0x50 + 2615) 3 (by decide) (by decide)
      (by omega) (by omega) (BitVec.ofNat 64 0x1060) (by decide) (by decide) (by decide) hu3_10 hu3_8 hu3_20
  have hu4r : ∀ r, r ∉ [.x1, .x5, .x10, .x11, .x12, .x13, .x31] → u4.getReg r = u3.getReg r := hu4pr
  have hu4_19 : u4.getReg .x19 = BitVec.ofNat 64 0x1a00 := by
    rw [hu4r .x19 (by decide), hu3pr .x19 (by decide), hu2r .x19 (by decide), hu1pr .x19 (by decide), h19]
  have hu4_20 : u4.getReg .x20 = BitVec.ofNat 64 0x1060 := (hu4r .x20 (by decide)).trans hu3_20
  -- 4. C3 (idx 48..50): `D[10] = (r_hi >> 24) & 511`
  have hst5 := symRun_reloc psC3Sym psIndepC3 (CodeAt.sub hc.ps 48 3 (by decide)) u4 hu4pc
    (by dsimp only [Result.obligs, Oblig.all, psC3Sym.res, Oblig.holds, Addr.eval, E.eval]; rw [hu4_19]; decide)
  set u5 := psC3Sym.res.st.toState u4
    (psC3Sym.res.pc.eval u4 + ((SG_PC_pack_sig + BitVec.ofNat 64 (4 * 48)) - 0x1000#64)) with hu5
  have hu5pc : u5.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 51) := by
    rw [hu5, SymState.toState_pc]; dsimp only [psC3Sym.res, E.eval]; exact bv_reloc_off _ _ _ _ (by decide)
  have hu5pr : RegsPreserved [.x5] u4 u5 := regsPreserved_of_sym psPresC3 u4 _
  have hu5m : MemEqOutside [(0x1a50, 0x1a58)] u4 u5 := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [psC3Sym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
    dsimp only [Addr.eval, E.eval]
    rw [hu4_19]
    intro heq; subst heq
    rcases ha _ (List.mem_cons_self ..) with h | h <;> (dsimp only at h; revert h; decide)
  have hu5D10 : u5.getMem (BitVec.ofNat 64 (0x1a00 + 8 * 10)) = BitVec.ofNat 64 ((smallDigitsOf p).getD 10 0) := by
    rw [hu5, SymState.toState_getMem]; dsimp only [psC3Sym.res]
    rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hu4_19]; decide)]
    dsimp only [E.eval, BinOp.eval, RegFile.get]
    rw [hu4_13, hu3_rhi, show (24#64 : Word).toNat % 64 = 24 from rfl]
    exact rHi_word_eq p
  -- 5. K0..K3 (idx 51..58): `D[l] = ctr[l]`
  have hu5_19 : u5.getReg .x19 = BitVec.ofNat 64 0x1a00 := (hu5pr .x19 (by decide)).trans hu4_19
  have hu5_20 : u5.getReg .x20 = BitVec.ofNat 64 0x1060 := (hu5pr .x20 (by decide)).trans hu4_20
  have hm05 : MemEqOutside [(0x50, 0xb60), (0x1a00, 0x1fb0)] s0 u5 := by
    intro a ha
    have ha1 := ha _ (List.mem_cons_self ..)
    have ha2 := ha _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    dsimp only at ha1 ha2
    rw [hu5m a (fun rng hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; dsimp only; omega),
      hu4m a (fun rng hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; dsimp only; omega),
      hu3m0 a ha]
  have hctr : ∀ l : Fin 4, u5.getMem (BitVec.ofNat 64 (0x1070 + 8 * l.val)) = BitVec.ofNat 64 (p.rHt l) := by
    intro l
    have hN : (BitVec.ofNat 64 (0x1070 + 8 * l.val)).toNat = 0x1070 + 8 * l.val :=
      bv_ofNat_toNat_of_lt (by have := l.isLt; omega)
    rw [hm05 _ (ps2_out3 (by rw [hN]; omega) (by rw [hN]; have := l.isLt; omega))]
    have h := hpm.2.2.1 l
    rwa [show ADDR_CTRS + BitVec.ofNat 64 (8 * l.val) = BitVec.ofNat 64 (0x1070 + 8 * l.val) by
      rw [show ADDR_CTRS = BitVec.ofNat 64 0x1070 from rfl, bv_ofNat_add]] at h
  -- K0
  have hst6 := symRun_reloc psK0Sym psIndepK0 (CodeAt.sub hc.ps 51 2 (by decide)) u5 hu5pc
    (by dsimp only [Result.obligs, Oblig.all, psK0Sym.res, Oblig.holds, Addr.eval, E.eval]
        rw [hu5_19, hu5_20]; decide)
  set u6 := psK0Sym.res.st.toState u5
    (psK0Sym.res.pc.eval u5 + ((SG_PC_pack_sig + BitVec.ofNat 64 (4 * 51)) - 0x1000#64)) with hu6
  have hu6pc : u6.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 53) := by
    rw [hu6, SymState.toState_pc]; dsimp only [psK0Sym.res, E.eval]; exact bv_reloc_off _ _ _ _ (by decide)
  have hu6pr : RegsPreserved [.x5] u5 u6 := regsPreserved_of_sym psPresK0 u5 _
  have hu6m : MemEqOutside [(0x1a00, 0x1a08)] u5 u6 := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [psK0Sym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
    dsimp only [Addr.eval, E.eval]
    rw [hu5_19]
    intro heq; subst heq
    rcases ha _ (List.mem_cons_self ..) with h | h <;> (dsimp only at h; revert h; decide)
  have hu6D : u6.getMem (BitVec.ofNat 64 (0x1a00 + 8 * 0)) = BitVec.ofNat 64 ((smallDigitsOf p).getD 0 0) := by
    rw [hu6, SymState.toState_getMem]; dsimp only [psK0Sym.res]
    rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hu5_19]; decide)]
    dsimp only [E.eval, BinOp.eval, RegFile.get, Addr.eval]
    rw [hu5_20, show (BitVec.ofNat 64 0x1060 + 16#64 : Word) = BitVec.ofNat 64 (0x1070 + 8 * (0 : Fin 4).val) by decide,
      hctr 0, (smallDigitsOf_getD_eq p).1 0 (by decide)] <;> rfl
  have hu6_19 : u6.getReg .x19 = BitVec.ofNat 64 0x1a00 := (hu6pr .x19 (by decide)).trans hu5_19
  have hu6_20 : u6.getReg .x20 = BitVec.ofNat 64 0x1060 := (hu6pr .x20 (by decide)).trans hu5_20
  have hctr6 : ∀ l : Fin 4, u6.getMem (BitVec.ofNat 64 (0x1070 + 8 * l.val)) = BitVec.ofNat 64 (p.rHt l) := by
    intro l
    have hN : (BitVec.ofNat 64 (0x1070 + 8 * l.val)).toNat = 0x1070 + 8 * l.val :=
      bv_ofNat_toNat_of_lt (by have := l.isLt; omega)
    rw [hu6m _ (fun rng hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; left; dsimp only; rw [hN]; omega)]
    exact hctr l
  -- K1
  have hst7 := symRun_reloc psK1Sym psIndepK1 (CodeAt.sub hc.ps 53 2 (by decide)) u6 hu6pc
    (by dsimp only [Result.obligs, Oblig.all, psK1Sym.res, Oblig.holds, Addr.eval, E.eval]
        rw [hu6_19, hu6_20]; decide)
  set u7 := psK1Sym.res.st.toState u6
    (psK1Sym.res.pc.eval u6 + ((SG_PC_pack_sig + BitVec.ofNat 64 (4 * 53)) - 0x1000#64)) with hu7
  have hu7pc : u7.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 55) := by
    rw [hu7, SymState.toState_pc]; dsimp only [psK1Sym.res, E.eval]; exact bv_reloc_off _ _ _ _ (by decide)
  have hu7pr : RegsPreserved [.x5] u6 u7 := regsPreserved_of_sym psPresK1 u6 _
  have hu7m : MemEqOutside [(0x1a08, 0x1a10)] u6 u7 := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [psK1Sym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
    dsimp only [Addr.eval, E.eval]
    rw [hu6_19]
    intro heq; subst heq
    rcases ha _ (List.mem_cons_self ..) with h | h <;> (dsimp only at h; revert h; decide)
  have hu7D : u7.getMem (BitVec.ofNat 64 (0x1a00 + 8 * 1)) = BitVec.ofNat 64 ((smallDigitsOf p).getD 1 0) := by
    rw [hu7, SymState.toState_getMem]; dsimp only [psK1Sym.res]
    rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hu6_19]; decide)]
    dsimp only [E.eval, BinOp.eval, RegFile.get, Addr.eval]
    rw [hu6_20, show (BitVec.ofNat 64 0x1060 + 24#64 : Word) = BitVec.ofNat 64 (0x1070 + 8 * (1 : Fin 4).val) by decide,
      hctr6 1, (smallDigitsOf_getD_eq p).1 1 (by decide)] <;> rfl
  have hu7_19 : u7.getReg .x19 = BitVec.ofNat 64 0x1a00 := (hu7pr .x19 (by decide)).trans hu6_19
  have hu7_20 : u7.getReg .x20 = BitVec.ofNat 64 0x1060 := (hu7pr .x20 (by decide)).trans hu6_20
  have hctr7 : ∀ l : Fin 4, u7.getMem (BitVec.ofNat 64 (0x1070 + 8 * l.val)) = BitVec.ofNat 64 (p.rHt l) := by
    intro l
    have hN : (BitVec.ofNat 64 (0x1070 + 8 * l.val)).toNat = 0x1070 + 8 * l.val :=
      bv_ofNat_toNat_of_lt (by have := l.isLt; omega)
    rw [hu7m _ (fun rng hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; left; dsimp only; rw [hN]; omega)]
    exact hctr6 l
  -- K2
  have hst8 := symRun_reloc psK2Sym psIndepK2 (CodeAt.sub hc.ps 55 2 (by decide)) u7 hu7pc
    (by dsimp only [Result.obligs, Oblig.all, psK2Sym.res, Oblig.holds, Addr.eval, E.eval]
        rw [hu7_19, hu7_20]; decide)
  set u8 := psK2Sym.res.st.toState u7
    (psK2Sym.res.pc.eval u7 + ((SG_PC_pack_sig + BitVec.ofNat 64 (4 * 55)) - 0x1000#64)) with hu8
  have hu8pc : u8.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 57) := by
    rw [hu8, SymState.toState_pc]; dsimp only [psK2Sym.res, E.eval]; exact bv_reloc_off _ _ _ _ (by decide)
  have hu8pr : RegsPreserved [.x5] u7 u8 := regsPreserved_of_sym psPresK2 u7 _
  have hu8m : MemEqOutside [(0x1a10, 0x1a18)] u7 u8 := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [psK2Sym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
    dsimp only [Addr.eval, E.eval]
    rw [hu7_19]
    intro heq; subst heq
    rcases ha _ (List.mem_cons_self ..) with h | h <;> (dsimp only at h; revert h; decide)
  have hu8D : u8.getMem (BitVec.ofNat 64 (0x1a00 + 8 * 2)) = BitVec.ofNat 64 ((smallDigitsOf p).getD 2 0) := by
    rw [hu8, SymState.toState_getMem]; dsimp only [psK2Sym.res]
    rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hu7_19]; decide)]
    dsimp only [E.eval, BinOp.eval, RegFile.get, Addr.eval]
    rw [hu7_20, show (BitVec.ofNat 64 0x1060 + 32#64 : Word) = BitVec.ofNat 64 (0x1070 + 8 * (2 : Fin 4).val) by decide,
      hctr7 2, (smallDigitsOf_getD_eq p).1 2 (by decide)] <;> rfl
  have hu8_19 : u8.getReg .x19 = BitVec.ofNat 64 0x1a00 := (hu8pr .x19 (by decide)).trans hu7_19
  have hu8_20 : u8.getReg .x20 = BitVec.ofNat 64 0x1060 := (hu8pr .x20 (by decide)).trans hu7_20
  have hctr8 : ∀ l : Fin 4, u8.getMem (BitVec.ofNat 64 (0x1070 + 8 * l.val)) = BitVec.ofNat 64 (p.rHt l) := by
    intro l
    have hN : (BitVec.ofNat 64 (0x1070 + 8 * l.val)).toNat = 0x1070 + 8 * l.val :=
      bv_ofNat_toNat_of_lt (by have := l.isLt; omega)
    rw [hu8m _ (fun rng hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; left; dsimp only; rw [hN]; omega)]
    exact hctr7 l
  -- K3
  have hst9 := symRun_reloc psK3Sym psIndepK3 (CodeAt.sub hc.ps 57 2 (by decide)) u8 hu8pc
    (by dsimp only [Result.obligs, Oblig.all, psK3Sym.res, Oblig.holds, Addr.eval, E.eval]
        rw [hu8_19, hu8_20]; decide)
  set u9 := psK3Sym.res.st.toState u8
    (psK3Sym.res.pc.eval u8 + ((SG_PC_pack_sig + BitVec.ofNat 64 (4 * 57)) - 0x1000#64)) with hu9
  have hu9pc : u9.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 59) := by
    rw [hu9, SymState.toState_pc]; dsimp only [psK3Sym.res, E.eval]; exact bv_reloc_off _ _ _ _ (by decide)
  have hu9pr : RegsPreserved [.x5] u8 u9 := regsPreserved_of_sym psPresK3 u8 _
  have hu9m : MemEqOutside [(0x1a18, 0x1a20)] u8 u9 := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [psK3Sym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
    dsimp only [Addr.eval, E.eval]
    rw [hu8_19]
    intro heq; subst heq
    rcases ha _ (List.mem_cons_self ..) with h | h <;> (dsimp only at h; revert h; decide)
  have hu9D : u9.getMem (BitVec.ofNat 64 (0x1a00 + 8 * 3)) = BitVec.ofNat 64 ((smallDigitsOf p).getD 3 0) := by
    rw [hu9, SymState.toState_getMem]; dsimp only [psK3Sym.res]
    rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hu8_19]; decide)]
    dsimp only [E.eval, BinOp.eval, RegFile.get, Addr.eval]
    rw [hu8_20, show (BitVec.ofNat 64 0x1060 + 40#64 : Word) = BitVec.ofNat 64 (0x1070 + 8 * (3 : Fin 4).val) by decide,
      hctr8 3, (smallDigitsOf_getD_eq p).1 3 (by decide)] <;> rfl
  -- 6. assemble
  have hsg : ∀ (a b : Nat), 0xb60 ≤ a → ∀ rng ∈ [(a, b)], 0xb60 ≤ rng.1 := by
    intro a b h rng hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; exact h
  have hd3 : DigSet u3 p (fun j => (11 ≤ j ∨ j = 9) ∨ (4 + 0 ≤ j ∧ j < 9)) :=
    hd2.keep (rs := []) (fun a _ => hu3m a) (by simp)
  have hd4 := hd3.keep hu4m (fun j hj rng hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; right; dsimp only; omega)
  have hd5 := hd4.write 10 hu5m (fun j hj hne rng hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; dsimp only; omega) (fun _ => hu5D10)
  have hd6 := hd5.write 0 hu6m (fun j hj hne rng hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; dsimp only; omega) (fun _ => hu6D)
  have hd7 := hd6.write 1 hu7m (fun j hj hne rng hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; dsimp only; omega) (fun _ => hu7D)
  have hd8 := hd7.write 2 hu8m (fun j hj hne rng hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; dsimp only; omega) (fun _ => hu8D)
  have hd9 := hd8.write 3 hu9m (fun j hj hne rng hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; dsimp only; omega) (fun _ => hu9D)
  -- signature bytes `2615..2626`
  have hsig4 : SigRange u4 p 0 2626 := by
    intro k hk1 hk2
    by_cases hk : k < 2615
    · have hkN : (BitVec.ofNat 64 (0x50 + k)).toNat = 0x50 + k := bv_ofNat_toNat_of_lt (by omega)
      rw [hu4bo _ (fun j hj => bv_ofNat_ne_of_lt (by omega) (by omega) (by omega))]
      unfold MachineState.getByte
      rw [hu3m]
      exact hu2sig k hk1 hk
    · by_cases hk8 : k < 2623
      · rw [show 0x50 + k = 0x50 + 2615 + (k - 2615) by omega, hu4b0 (k - 2615) (by omega), hu3_rlo]
        have e := encodeSig_byte_r2_rlo p (k - 2615) (by omega)
        rw [show 2615 + (k - 2615) = k by omega] at e
        exact e.symm
      · rw [show 0x50 + k = 0x50 + 2615 + 8 + (k - 2623) by omega, hu4b1 (k - 2623) (by omega), hu3_rhi]
        have e := encodeSig_byte_r2_rhi p (k - 2623) (by omega)
        rw [show 2623 + (k - 2623) = k by omega] at e
        exact e.symm
  have hmid4 : SigRange u4 p 2626 2642 := by
    intro k hk1 hk2
    rw [hu4bo _ (fun j hj => bv_ofNat_ne_of_lt (by omega) (by omega) (by omega))]
    unfold MachineState.getByte
    rw [hu3m]
    exact hu2mid k hk1 hk2
  have hsig4' : SigRange u4 p 0 2642 := fun k hk1 hk2 =>
    if h : k < 2626 then hsig4 k hk1 h else hmid4 k (by omega) hk2
  have hsig9 : SigRange u9 p 0 2642 :=
    ((((hsig4'.keepHigh (by decide) hu5m (hsg _ _ (by decide))).keepHigh (by decide) hu6m (hsg _ _ (by decide))).keepHigh (by decide) hu7m (hsg _ _ (by decide))).keepHigh (by decide) hu8m (hsg _ _ (by decide))).keepHigh (by decide) hu9m (hsg _ _ (by decide))
  have hm09 : MemEqOutside [(0x50, 0xb60), (0x1a00, 0x1fb0)] s0 u9 := by
    intro a ha
    have ha2 := ha _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    dsimp only at ha2
    rw [hu9m a (fun rng hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; dsimp only; omega),
      hu8m a (fun rng hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; dsimp only; omega),
      hu7m a (fun rng hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; dsimp only; omega),
      hu6m a (fun rng hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; dsimp only; omega),
      hm05 a ha]
  refine ⟨_, u9, Steps.of_eq (hst1.trans (hst2.trans (hst3.trans (hst4.trans (hst5.trans
      (hst6.trans (hst7.trans (hst8.trans hst9)))))))) rfl
      (by simp [psN7Sym.res, psC2Sym.res, psC3Sym.res, psK0Sym.res, psK1Sym.res, psK2Sym.res, psK3Sym.res]),
    by first | omega | (simp [psN7Sym.res, psC2Sym.res, psC3Sym.res, psK0Sym.res, psK1Sym.res, psK2Sym.res, psK3Sym.res] <;> omega),
    hu9pc, hm09, ?_, hsig9, fun hp j hj => hd9 hp j hj (by first | omega | (dsimp only; omega))⟩
  exact (hu1pr.sgWeaken (by decide)).sgComp ((hu2pr.sgWeaken (by decide)).sgComp
    ((hu3pr.sgWeaken (by decide)).sgComp ((hu4pr.sgWeaken (by decide)).sgComp
      ((hu5pr.sgWeaken (by decide)).sgComp ((hu6pr.sgWeaken (by decide)).sgComp
        ((hu7pr.sgWeaken (by decide)).sgComp ((hu8pr.sgWeaken (by decide)).sgComp
          (hu9pr.sgWeaken (by decide)))))))))

end ShrincsGolfCandidate.M167_2832.Machine.SgPackSig2
