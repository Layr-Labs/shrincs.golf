import ShrincsGolfCandidate.Match.Machine.FtsSignTop
import ShrincsGolfCandidate.Match.Machine.TreeAllAt
import ShrincsGolfCandidate.Match.Machine.TreeLeaf
import ShrincsGolfCandidate.Match.Machine.Rod
import ShrincsGolfCandidate.S2795.Machine.LeafMathSpecs

/-! # `l0_prep` and `bgs_ms_hook`

`l0_prep` (`0x4200`, 74 words): builds layer 0's sibling leaf `s0`, copies its coefficients to `ADDR_COEF_B`, stores `auth0Rem[0]` to `ADDR_CARRY + 16`, zeroes `ctr[0]` at `ADDR_CTRS`, and populates `ADDR_UB` (`0x4900`) for the joint FTS + L0 WOTS search.
`bgs_ms_hook` (`0x4328`, 12 words): saves `ra, a0, a1, a2`, calls `l0_prep`, restores `ra, a0, a1, a2`, and tail-jumps to `SG_PC_ms_search`.
-/

namespace ShrincsGolfCandidate.S2769.Machine.FtsSignP

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

abbrev lpP (i : Nat) : Word := SG_PC_l0_prep + BitVec.ofNat 64 (4 * i)
abbrev lpC (i n : Nat) : List (BitVec 32) := (CODE_l0_prep.drop i).take n
abbrev hkP (i : Nat) : Word := SG_PC_bgs_ms_hook + BitVec.ofNat 64 (4 * i)
abbrev hkC (i n : Nat) : List (BitVec 32) := (CODE_bgs_ms_hook.drop i).take n

theorem lpAt (i n : Nat) (h : i + n ≤ CODE_l0_prep.length) :
    CodeAt signImage (lpP i) (lpC i n) := CodeAt.sub codeAt_SG_l0_prep i n h

theorem hkAt (i n : Nat) (h : i + n ≤ CODE_bgs_ms_hook.length) :
    CodeAt signImage (hkP i) (hkC i n) := CodeAt.sub codeAt_SG_bgs_ms_hook i n h

shrincs_block lp0a := symRun {} (lpC 0 2) (lpP 0) 40
shrincs_block lp0b := symRun {} (lpC 2 11) (lpP 2) 40
shrincs_block lp1 := symRun {} (lpC 13 9) (lpP 13) 40
shrincs_block lp2 := symRun {} (lpC 22 5) (lpP 22) 40
shrincs_block lp3 := symRun {} (lpC 27 4) (lpP 27) 40
shrincs_block lp4a := symRun {} (lpC 31 3) (lpP 31) 40
shrincs_block lp4b := symRun {} (lpC 34 4) (lpP 34) 40
shrincs_block lp5a := symRun {} (lpC 38 13) (lpP 38) 40
shrincs_block lp5b := symRun {} (lpC 51 5) (lpP 51) 40
shrincs_block lp5c := symRun {} (lpC 56 2) (lpP 56) 40
shrincs_block hk0 := symRun {} (hkC 0 6) (hkP 0) 40
shrincs_block hk1 := symRun {} (hkC 6 6) (hkP 6) 40

/-! ### Small helpers -/

theorem lf0_lt (p : HTPos) : p.leafAt 0 < htN 0 := p.lf0.isLt

theorem lf0_xor_lt (p : HTPos) : p.leafAt 0 ^^^ 1 < htN 0 := by
  have h : p.leafAt 0 < 2 ^ 9 := p.lf0.isLt
  exact Nat.xor_lt_two_pow h (by decide)

theorem lf0_xor_bv {n : Nat} (h : n < 512) : BitVec.ofNat 64 n ^^^ 1#64 = BitVec.ofNat 64 (n ^^^ 1) := by
  revert h; generalize n = m
  exact (by decide : ∀ m < 512, BitVec.ofNat 64 m ^^^ 1#64 = BitVec.ofNat 64 (m ^^^ 1)) m

theorem lf0_hdr_bv {n : Nat} (h : n < 512) : (BitVec.ofNat 64 n <<< 12) ||| 4#64 = BitVec.ofNat 64 (4 + n * 2 ^ 12) := by
  revert h; generalize n = m
  exact (by decide : ∀ m < 512, (BitVec.ofNat 64 m <<< 12) ||| 4#64 = BitVec.ofNat 64 (4 + m * 2 ^ 12)) m

theorem pos_nat_lt64 (p : HTPos) : p.nat < 2 ^ 64 := by
  have h0 : p.lf0.val < 512 := p.lf0.isLt
  have h1 : p.lf1.val < 960 := p.lf1.isLt
  have h2 : p.lf2.val < 512 := p.lf2.isLt
  have h3 : p.lf3.val < 416 := p.lf3.isLt
  unfold HTPos.nat; omega

theorem node_val_l0 {nd : Node} (h : InMerkle nd) : (nodeLo0 nd).toNat + (nodeLo1 nd).toNat * 2 ^ 64 = nd.toNat := by
  simp only [nodeLo0, nodeLo1, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  simp only [InMerkle, MERKLE_RADIX, HI_A] at h
  omega

theorem coef_frame_l0 {rs : List (Nat × Nat)} {s t : MachineState} {a : Nat} {cs : List Nat} (hm : MemEqOutside rs s t)
    (h : CoefAt s (BitVec.ofNat 64 a) cs) (ha : a + 296 < 2 ^ 64) (hr : ∀ r ∈ rs, a + 296 ≤ r.1 ∨ r.2 ≤ a) : CoefAt t (BitVec.ofNat 64 a) cs := by
  have h9 := h.len
  have rd : ∀ off < 296, t.getMem (BitVec.ofNat 64 (a + off)) = s.getMem (BitVec.ofNat 64 (a + off)) := fun off ho =>
    getMem_frame hm (by omega) fun r hrm => by have := hr r hrm; omega
  refine ⟨h.pos, h.len, h.lt, fun i hi => ?_, ?_⟩
  · obtain ⟨c0, c1, c2⟩ := h.mem i hi
    rw [bv_ofNat_add] at c0 c1 c2 ⊢
    refine ⟨(rd (32 * i) (by omega)).trans c0, ?_, ?_⟩
    · rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add] at c1 ⊢
      exact (rd (32 * i + 8) (by omega)).trans c1
    · rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add] at c2 ⊢
      exact (rd (32 * i + 16) (by omega)).trans c2
  · have hl := h.last
    rw [show (288#64 : Word) = BitVec.ofNat 64 288 from rfl, bv_ofNat_add] at hl ⊢
    exact (rd 288 (by decide)).trans hl

theorem coef_copy_l0 {s t : MachineState} {cs : List Nat} (h : CoefAt s 0x4700#64 cs)
    (hm : ∀ j < 36, t.getMem (BitVec.ofNat 64 (0x4300 + 8 * j)) = s.getMem (BitVec.ofNat 64 (0x4700 + 8 * j)))
    (hl : t.getMem (BitVec.ofNat 64 0x4420) = s.getMem (BitVec.ofNat 64 0x4820) + 18446744073709550592#64) : CoefAt t ADDR_COEF_B cs := by
  have h9 := h.len
  refine ⟨h.pos, h.len, h.lt, fun i hi => ?_, ?_⟩
  · obtain ⟨a, b, c⟩ := h.mem i hi
    have e : (0x4700#64 : Word) = BitVec.ofNat 64 0x4700 := rfl
    have e' : (ADDR_COEF_B : Word) = BitVec.ofNat 64 0x4300 := rfl
    have e8 : (8#64 : Word) = BitVec.ofNat 64 8 := rfl
    have e16 : (16#64 : Word) = BitVec.ofNat 64 16 := rfl
    rw [e, bv_ofNat_add] at a b c
    rw [e8, bv_ofNat_add] at b
    rw [e16, bv_ofNat_add] at c
    have k0 := hm (4 * i) (by omega); have k1 := hm (4 * i + 1) (by omega); have k2 := hm (4 * i + 2) (by omega)
    rw [show 0x4300 + 8 * (4 * i) = 0x4300 + 32 * i by omega, show 0x4700 + 8 * (4 * i) = 0x4700 + 32 * i by omega] at k0
    rw [show 0x4300 + 8 * (4 * i + 1) = 0x4300 + 32 * i + 8 by omega, show 0x4700 + 8 * (4 * i + 1) = 0x4700 + 32 * i + 8 by omega] at k1
    rw [show 0x4300 + 8 * (4 * i + 2) = 0x4300 + 32 * i + 16 by omega, show 0x4700 + 8 * (4 * i + 2) = 0x4700 + 32 * i + 16 by omega] at k2
    rw [e', bv_ofNat_add]
    exact ⟨k0.trans a, by rw [e8, bv_ofNat_add]; exact k1.trans b, by rw [e16, bv_ofNat_add]; exact k2.trans c⟩
  · have := h.last
    change s.getMem (BitVec.ofNat 64 0x4820) = _ at this
    change t.getMem (BitVec.ofNat 64 0x4420) = _
    rw [hl, this, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 _), BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 (32 * (cs.length - 1)))]; rfl

theorem memOne_l0 {s t : MachineState} {lo hi : Nat} (hhi : hi < 2 ^ 64)
    (h : ∀ a : Word, (∀ n : Nat, lo ≤ n → n < hi → a ≠ BitVec.ofNat 64 n) → t.getMem a = s.getMem a) :
    MemEqOutside [(lo, hi)] s t :=
  fun a ha => h a (by rintro n h1 h2 rfl; have := ha _ List.mem_cons_self; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp only at this; omega)

/-! ### Saved registers for `l0_prep` and `bgs_ms_hook` -/

def l0Saves (q : Nat) (s : MachineState) : List (Nat × Word) :=
  [(q + 32, s.getReg .x19), (q + 24, s.getReg .x18), (q + 16, s.getReg .x9), (q + 8, s.getReg .x8), (q, s.getReg .x1)]

def hkSaves (q : Nat) (s : MachineState) : List (Nat × Word) :=
  [(q + 24, s.getReg .x12), (q + 16, s.getReg .x11), (q + 8, s.getReg .x10), (q, s.getReg .x1)]

def l0Clob : List Reg := [.x1, .x2, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x18, .x19, .x28, .x29, .x30, .x31]
def hookClob : List Reg := [.x5, .x6, .x7, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

def l0R (s : MachineState) : List (Nat × Nat) :=
  [(0x1000, 0x1060), (0x1070, 0x1078), (0x10a0, 0x10b0), (0x1360, 0x1378), (0x1600, 0x19c0), (0x3900, 0x3bd0),
    (0x4000, 0x40a0), (0x4300, 0x4428), (0x4700, 0x4828), (ADDR_UB, ADDR_UB + 0xb8), stk s 208]

def hookR (s : MachineState) : List (Nat × Nat) :=
  [(0x1000, 0x1060), (0x1070, 0x1078), (0x10a0, 0x10b0), (0x1360, 0x1378), (0x1600, 0x19c0), (0x3900, 0x3bd0),
    (0x4000, 0x40a0), (0x4300, 0x4428), (0x4700, 0x4828), (ADDR_UB, ADDR_UB + 0xb8), stk s 240]

/-! ### Straight-line block lemmas for `l0_prep` -/

theorem run_lp0a (s : MachineState) (hpc : s.pc = lpP 0) (hsp : StackOK s 208) :
    ∃ t, Steps signImage s 8 8 t ∧ t.pc = lpP 2 ∧ t.getReg .x2 = BitVec.ofNat 64 ((s.getReg .x2).toNat - 48) ∧
      RegsPreserved [.x2, .x5] s t ∧ MemEqOutside [((s.getReg .x2).toNat - 48, (s.getReg .x2).toNat)] s t ∧
      ∀ x ∈ l0Saves ((s.getReg .x2).toNat - 48) s, t.getMem (BitVec.ofNat 64 x.1) = x.2 := by
  obtain ⟨h1, h2, h3⟩ := hsp
  have hM : MEMORY_BYTES < 2 ^ 64 := by decide
  obtain ⟨q, hq⟩ : ∃ q, q + 48 = (s.getReg .x2).toNat := ⟨_, Nat.sub_add_cancel (by omega)⟩
  have eq : (s.getReg .x2).toNat - 48 = q := by omega
  have hq2 : s.getReg .x2 + BitVec.ofNat 64 (2 ^ 64 - 48) = BitVec.ofNat 64 q := by
    rw [sub_imm _ 48 (by decide) (by omega), eq]
  have s0 := symRun_sound lp0a (lpAt 0 2 (by decide)) s hpc trivial
  have r0 : RegsPreserved [.x2, .x5] s (lp0a.res.toState s) := SymState.regsPreserved rfl s _
  have m0 : ∀ a, (lp0a.res.toState s).getMem a = s.getMem a := fun _ => rfl
  have x2_0 : (lp0a.res.toState s).getReg .x2 = BitVec.ofNat 64 q := hq2
  have x5_0 : (lp0a.res.toState s).getReg .x5 = lpP 2 := rfl
  have p0 : (lp0a.res.toState s).pc = SG_PC_save + 32#64 := rfl
  generalize lp0a.res.toState s = t0 at *
  have x2n : (t0.getReg .x2).toNat = q := by rw [x2_0, bv_ofNat_toNat_of_lt (by omega)]
  obtain ⟨t1, s1, p1, r1, m1⟩ := SaveRestore.save8_spec codeAt_SG_save t0 p0 (by rw [x2n]; omega) (by rw [x2n]; omega)
  have hm : ∀ b, t1.getMem b = chain (s.getMem b) b (l0Saves q s) := fun b => by
    rw [m1, x2_0, m0]
    simp only [l0Saves, chain, bv_ofNat_add,
      r0 .x1 (by decide), r0 .x8 (by decide), r0 .x9 (by decide), r0 .x18 (by decide), r0 .x19 (by decide)]
    have neq : ∀ i j : Nat, i < 48 → j < 48 → i ≠ j → BitVec.ofNat 64 (q + i) ≠ BitVec.ofNat 64 (q + j) := fun i j hi hj hn c => hn (by
      have := congrArg BitVec.toNat c; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega)
    have neq0 : ∀ i : Nat, i < 48 → i ≠ 0 → BitVec.ofNat 64 (q + i) ≠ BitVec.ofNat 64 q := fun i hi hn c => neq i 0 hi (by decide) hn (by simpa using c)
    have neq0' : ∀ i : Nat, i < 48 → i ≠ 0 → BitVec.ofNat 64 q ≠ BitVec.ofNat 64 (q + i) := fun i hi hn c => (neq0 i hi hn) c.symm
    by_cases c0 : b = BitVec.ofNat 64 q
    · subst c0; repeat (first | rw [if_pos rfl] | rw [if_neg (neq0 _ (by decide) (by decide))] | rw [if_neg (neq0' _ (by decide) (by decide))] | rw [if_neg (neq _ _ (by decide) (by decide) (by decide))])
    by_cases c1 : b = BitVec.ofNat 64 (q + 8)
    · subst c1; repeat (first | rw [if_pos rfl] | rw [if_neg (neq0 _ (by decide) (by decide))] | rw [if_neg (neq0' _ (by decide) (by decide))] | rw [if_neg (neq _ _ (by decide) (by decide) (by decide))])
    by_cases c2 : b = BitVec.ofNat 64 (q + 16)
    · subst c2; repeat (first | rw [if_pos rfl] | rw [if_neg (neq0 _ (by decide) (by decide))] | rw [if_neg (neq0' _ (by decide) (by decide))] | rw [if_neg (neq _ _ (by decide) (by decide) (by decide))])
    by_cases c3 : b = BitVec.ofNat 64 (q + 24)
    · subst c3; repeat (first | rw [if_pos rfl] | rw [if_neg (neq0 _ (by decide) (by decide))] | rw [if_neg (neq0' _ (by decide) (by decide))] | rw [if_neg (neq _ _ (by decide) (by decide) (by decide))])
    by_cases c4 : b = BitVec.ofNat 64 (q + 32)
    · subst c4; repeat (first | rw [if_pos rfl] | rw [if_neg (neq0 _ (by decide) (by decide))] | rw [if_neg (neq0' _ (by decide) (by decide))] | rw [if_neg (neq _ _ (by decide) (by decide) (by decide))])
    simp only [if_neg c0, if_neg c1, if_neg c2, if_neg c3, if_neg c4]
  refine ⟨t1, (s0.trans s1).of_eq rfl rfl, by rw [p1, x5_0]; decide, (r1 _ (by decide)).trans (eq ▸ x2_0),
    r0.trans r1 (fun _ h => h) (by decide), fun b hb => ?_, fun x hx => ?_⟩
  · rw [hm]
    have hb := hb _ List.mem_cons_self
    simp only [eq] at hb
    refine chain_out fun x hx c => ?_
    have hx' : q ≤ x.1 ∧ x.1 < q + 48 := by
      simp only [l0Saves, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega
    rw [c, bv_ofNat_toNat_of_lt (by omega)] at hb; omega
  · rw [eq] at hx
    rw [hm]
    have hr : ∀ y ∈ l0Saves q s, q ≤ y.1 ∧ y.1 < q + 48 := fun y hy => by
      simp only [l0Saves, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega
    refine chain_get (by have := hr x hx; omega) (fun y hy => ⟨by have := hr y hy; omega, fun c => ?_⟩) hx
    simp only [l0Saves, List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl | rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl | rfl | rfl <;> first | rfl | (simp only at c; omega)

theorem run_lp0b (s : MachineState) (gd : GoodDigest) (hpc : s.pc = lpP 2) (hgp : s.getReg .x3 = 0x1000#64) (htp : s.getReg .x4 = 0x4000#64)
    (hro : RodataAt s) (hgd : DigestInMem s gd) :
    ∃ t, Steps signImage s 11 11 t ∧ t.pc = SG_PC_mulmod + FIELD_coefs69 ∧ t.getReg .x1 = lpP 13 ∧
      t.getReg .x8 = BitVec.ofNat 64 (htTree 0 gd.pos.nat) ∧ t.getReg .x9 = BitVec.ofNat 64 (gd.pos.leafAt 0) ∧
      t.getReg .x18 = BitVec.ofNat 64 RODATA_LO ∧ t.getReg .x10 = 0#64 ∧
      t.getReg .x11 = BitVec.ofNat 64 (htTree 0 gd.pos.nat) ∧ t.getReg .x12 = BitVec.ofNat 64 (gd.pos.leafAt 0 / 4) ∧
      t.getReg .x13 = BitVec.ofNat 64 (htN 0) ∧ t.getReg .x14 = 0x4700#64 ∧
      RegsPreserved [.x1, .x5, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x18] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hb : lp0b.res.obligs s := by
    simp only [Result.obligs, lp0b.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hgp]; decide
  have hpos : s.getMem (s.getReg .x3 + 224#64) = BitVec.ofNat 64 gd.pos.nat := by
    rw [hgp, show (0x1000#64 : Word) + 224#64 = 0x10e0#64 by decide]; exact hgd.pos
  have hlf : s.getMem (s.getReg .x3 + 232#64) = BitVec.ofNat 64 (gd.pos.leafAt 0) := by
    rw [hgp, show (0x1000#64 : Word) + 232#64 = 0x10e8#64 by decide]; exact hgd.leaf 0 (by decide)
  have hr1 : s.getMem 0xfffa78#64 = BitVec.ofNat 64 (htN 0) :=
    (hro 1 (by decide)).trans (roWords_meta 0 (by decide) 1 (by decide))
  have htr : BitVec.ofNat 64 gd.pos.nat >>> 9 = BitVec.ofNat 64 (htTree 0 gd.pos.nat) :=
    bv_shr_ofNat_eq gd.pos.nat 9 (pos_nat_lt64 gd.pos)
  have hgp' : BitVec.ofNat 64 (gd.pos.leafAt 0) >>> 2 = BitVec.ofNat 64 (gd.pos.leafAt 0 / 4) :=
    bv_shr_ofNat_eq (gd.pos.leafAt 0) 2 (lt_trans (lf0_lt gd.pos) (by decide))
  refine ⟨_, symRun_sound lp0b (lpAt 2 11 (by decide)) s hpc hb, rfl, rfl, ?_, hlf, rfl, rfl, ?_, ?_, hr1,
    by simp only [Result.toState_getReg, lp0b.res, RegFile.get, E.eval, BinOp.eval, htp]; decide,
    SymState.regsPreserved rfl s _, fun _ => rfl⟩
  · change s.getMem (s.getReg .x3 + 224#64) >>> 9 = _; rw [hpos]; exact htr
  · change s.getMem (s.getReg .x3 + 224#64) >>> 9 = _; rw [hpos]; exact htr
  · change s.getMem (s.getReg .x3 + 232#64) >>> 2 = _; rw [hlf]; exact hgp'

theorem run_lp1 (s : MachineState) (gd : GoodDigest) (hpc : s.pc = lpP 13) (htp : s.getReg .x4 = 0x4000#64) (hro : RodataAt s)
    (h8 : s.getReg .x8 = BitVec.ofNat 64 (htTree 0 gd.pos.nat)) (h9 : s.getReg .x9 = BitVec.ofNat 64 (gd.pos.leafAt 0))
    (h18 : s.getReg .x18 = BitVec.ofNat 64 RODATA_LO) :
    ∃ t, Steps signImage s 9 9 t ∧ t.pc = entSG.ht_leaf ∧ t.getReg .x1 = lpP 22 ∧
      t.getReg .x10 = 0#64 ∧ t.getReg .x11 = BitVec.ofNat 64 (htTree 0 gd.pos.nat) ∧
      t.getReg .x12 = BitVec.ofNat 64 (gd.pos.leafAt 0 ^^^ 1) ∧ t.getReg .x13 = 0#64 ∧
      t.getReg .x14 = BitVec.ofNat 64 (htL 0) ∧ t.getReg .x15 = BitVec.ofNat 64 (htW 0 - 1) ∧ t.getReg .x16 = 0x4700#64 ∧
      RegsPreserved callerClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hb : lp1.res.obligs s := by
    simp only [Result.obligs, lp1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h18]
    decide
  have hr3 : s.getMem (s.getReg .x18 + 24#64) = BitVec.ofNat 64 (htL 0) := by
    rw [h18]; exact (hro 3 (by decide)).trans (roWords_meta 0 (by decide) 3 (by decide))
  have hr4 : s.getMem (s.getReg .x18 + 32#64) = BitVec.ofNat 64 (htW 0) := by
    rw [h18]; exact (hro 4 (by decide)).trans (roWords_meta 0 (by decide) 4 (by decide))
  refine ⟨_, symRun_sound lp1 (lpAt 13 9 (by decide)) s hpc hb, rfl, rfl, rfl, h8, ?_, rfl, hr3, ?_,
    by simp only [Result.toState_getReg, lp1.res, RegFile.get, E.eval, BinOp.eval, htp]; decide,
    SymState.regsPreserved rfl s _, fun _ => rfl⟩
  · change s.getReg .x9 ^^^ 1#64 = _; rw [h9]; exact lf0_xor_bv (lf0_lt gd.pos)
  · change s.getMem (s.getReg .x18 + 32#64) + 18446744073709551615#64 = _; rw [hr4]; decide

theorem run_lp2 (s : MachineState) (nd : Node) (hpc : s.pc = lpP 22) (hgp : s.getReg .x3 = 0x1000#64) (htp : s.getReg .x4 = 0x4000#64)
    (hn : NodeRegs s .x10 .x11 .x12 nd) :
    ∃ t, Steps signImage s 5 5 t ∧ t.pc = lpP 27 ∧ NodeAt t ADDR_AUTH0 nd ∧
      t.getReg .x5 = BitVec.ofNat 64 (0x4300 + 8 * 0) ∧ t.getReg .x6 = BitVec.ofNat 64 0x4420 ∧
      RegsPreserved [.x5, .x6] s t ∧ MemEqOutside [(0x1360, 0x1378)] s t := by
  have hb : lp2.res.obligs s := by
    simp only [Result.obligs, lp2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hgp]; decide
  have hm : ∀ b, (lp2.res.toState s).getMem b = chain (s.getMem b) b [(0x1370, s.getReg .x12), (0x1368, s.getReg .x11), (0x1360, s.getReg .x10)] := fun b => by
    simp only [Result.toState_getMem, lp2.res, memEval, Addr.eval, E.eval, hgp, chain]; rfl
  refine ⟨_, symRun_sound lp2 (lpAt 22 5 (by decide)) s hpc hb, rfl, ⟨?_, ?_, ?_⟩,
    by simp only [Result.toState_getReg, lp2.res, RegFile.get, E.eval, BinOp.eval, htp]; decide,
    by simp only [Result.toState_getReg, lp2.res, RegFile.get, E.eval, BinOp.eval, htp]; decide,
    SymState.regsPreserved rfl s _, memOne_l0 (by decide) fun a ha => ?_⟩
  · rw [hm]; simp only [chain, ADDR_AUTH0]; rw [if_neg (by decide), if_neg (by decide)]; simp only [↓reduceIte]; exact hn.1
  · rw [hm]; simp only [chain, ADDR_AUTH0]; rw [if_neg (by decide), if_pos (by decide)]; exact hn.2.1
  · rw [hm]; simp only [chain, ADDR_AUTH0]; rw [if_pos (by decide)]; exact hn.2.2
  · rw [hm]; simp only [chain]
    rw [if_neg (ha 0x1370 (by decide) (by decide)), if_neg (ha 0x1368 (by decide) (by decide)), if_neg (ha 0x1360 (by decide) (by decide))]

theorem run_lp3_step {s : MachineState} {i : Nat} (hpc : s.pc = lpP 27) (hi : i < 36)
    (h5 : s.getReg .x5 = BitVec.ofNat 64 (0x4300 + 8 * i)) (h6 : s.getReg .x6 = BitVec.ofNat 64 0x4420) :
    ∃ t, Steps signImage s 4 4 t ∧ t.pc = (if i + 1 < 36 then lpP 27 else lpP 31) ∧
      t.getReg .x5 = BitVec.ofNat 64 (0x4300 + 8 * (i + 1)) ∧
      t.getMem (BitVec.ofNat 64 (0x4300 + 8 * i)) = s.getMem (BitVec.ofNat 64 (0x4700 + 8 * i)) ∧
      RegsPreserved [.x5, .x7] s t ∧ MemEqOutside [(0x4300 + 8 * i, 0x4300 + 8 * i + 8)] s t := by
  have hM : MEMORY_BYTES = 16777216 := rfl
  have e1 : s.getReg .x5 + 1024#64 = BitVec.ofNat 64 (0x4700 + 8 * i) := by
    rw [h5, show (1024#64 : Word) = BitVec.ofNat 64 1024 from rfl, bv_ofNat_add]; congr 1; omega
  have e2 : s.getReg .x5 + 8#64 = BitVec.ofNat 64 (0x4300 + 8 * (i + 1)) := by
    rw [h5, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]; congr 1
  have hb : lp3.res.obligs s := by
    simp only [Result.obligs, lp3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    refine ⟨?_, ?_⟩
    · rw [h5, BitVec.add_zero]; exact valid8 (by omega) (by omega)
    · rw [e1]; exact valid8 (by omega) (by omega)
  refine ⟨_, symRun_sound lp3 (lpAt 27 4 (by decide)) s hpc hb, ?_, e2, ?_,
    SymState.regsPreserved rfl s _, memOne_l0 (by omega) fun a ha => ?_⟩
  · change (if (s.getReg .x5 + 8#64).ult (s.getReg .x6) then lpP 27 else lpP 31) = _
    rw [e2, h6, bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by decide)]
    simp only [decide_eq_true_eq]
    by_cases h : i + 1 < 36
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  · simp only [Result.toState_getMem, lp3.res, memEval, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero, h5, ↓reduceIte]
    rw [← h5, e1]
  · simp only [Result.toState_getMem, lp3.res, memEval, Addr.eval, E.eval, BitVec.add_zero, h5, if_neg (ha (0x4300 + 8 * i) (by omega) (by omega))]

theorem run_lp3_loop : ∀ (r i : Nat) (s : MachineState), i + (r + 1) = 36 → s.pc = lpP 27 →
    s.getReg .x5 = BitVec.ofNat 64 (0x4300 + 8 * i) → s.getReg .x6 = BitVec.ofNat 64 0x4420 →
    ∃ t, Steps signImage s (4 * (r + 1)) (4 * (r + 1)) t ∧ t.pc = lpP 31 ∧ t.getReg .x5 = BitVec.ofNat 64 0x4420 ∧
      (∀ j, i ≤ j → j < 36 → t.getMem (BitVec.ofNat 64 (0x4300 + 8 * j)) = s.getMem (BitVec.ofNat 64 (0x4700 + 8 * j))) ∧
      RegsPreserved [.x5, .x7] s t ∧ MemEqOutside [(0x4300 + 8 * i, 0x4420)] s t := by
  intro r
  induction r with
  | zero =>
    intro i s hi hpc h5 h6
    obtain rfl : i = 35 := by omega
    obtain ⟨t, st, p, v5, w, r1, m1⟩ := run_lp3_step hpc (by decide) h5 h6
    exact ⟨t, st, p, v5, fun j h1 h2 => by obtain rfl : j = 35 := (by omega); exact w, r1, m1⟩
  | succ r ih =>
    intro i s hi hpc h5 h6
    obtain ⟨t, st, p, v5, w, r1, m1⟩ := run_lp3_step hpc (by omega) h5 h6
    rw [if_pos (by omega)] at p
    obtain ⟨u, su, pu, v5', w', r2, m2⟩ := ih (i + 1) t (by omega) p v5 ((r1 _ (by decide)).trans h6)
    refine ⟨u, (st.trans su).of_eq (by ring) (by ring), pu, v5', fun j h1 h2 => ?_,
      r1.trans r2 (fun _ h => h) (fun _ h => h), fun a ha => ?_⟩
    · rcases Nat.eq_or_lt_of_le h1 with rfl | h
      · rw [getMem_frame m2 (by omega) (by simp only [List.forall_mem_singleton]; omega), w]
      · rw [w' j h h2, getMem_frame m1 (by omega) (by simp only [List.forall_mem_singleton]; omega)]
    · simp only [List.forall_mem_singleton] at ha
      rw [m2 a (by simp only [List.forall_mem_singleton]; omega), m1 a (by simp only [List.forall_mem_singleton]; omega)]

theorem run_lp4a (s : MachineState) (hpc : s.pc = lpP 31) (h5 : s.getReg .x5 = BitVec.ofNat 64 0x4420) :
    ∃ t, Steps signImage s 3 3 t ∧ t.pc = lpP 34 ∧
      t.getMem (BitVec.ofNat 64 0x4420) = s.getMem (BitVec.ofNat 64 0x4820) + 18446744073709550592#64 ∧
      RegsPreserved [.x7] s t ∧ MemEqOutside [(0x4420, 0x4428)] s t := by
  have hb : lp4a.res.obligs s := by
    simp only [Result.obligs, lp4a.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h5]
    decide
  refine ⟨_, symRun_sound lp4a (lpAt 31 3 (by decide)) s hpc hb, rfl, ?_,
    SymState.regsPreserved rfl s _, memOne_l0 (by decide) fun a ha => ?_⟩
  · simp only [Result.toState_getMem, lp4a.res, memEval, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero, h5, ↓reduceIte]; rfl
  · simp only [Result.toState_getMem, lp4a.res, memEval, Addr.eval, E.eval, BitVec.add_zero, h5, if_neg (ha 0x4420 (by decide) (by decide))]

theorem run_lp4b (s : MachineState) (nd : Node) (hpc : s.pc = lpP 34) (hgp : s.getReg .x3 = 0x1000#64) (hro : RodataAt s) (hnd : NodeAt s ADDR_AUTH0 nd)
    (h18 : s.getReg .x18 = BitVec.ofNat 64 RODATA_LO) :
    ∃ t, Steps signImage s 4 4 t ∧ t.pc = SG_PC_divmod_128_64 ∧ t.getReg .x1 = lpP 38 ∧
      t.getReg .x10 = nodeLo0 nd ∧ t.getReg .x11 = nodeLo1 nd ∧ t.getReg .x12 = BitVec.ofNat 64 (htCarryT 0) ∧
      RegsPreserved [.x1, .x10, .x11, .x12] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hb : lp4b.res.obligs s := by
    simp only [Result.obligs, lp4b.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hgp, h18]
    decide
  have hr6 : s.getMem (s.getReg .x18 + 48#64) = BitVec.ofNat 64 (htCarryT 0) := by
    rw [h18]; exact (hro 6 (by decide)).trans (roWords_meta 0 (by decide) 6 (by decide))
  refine ⟨_, symRun_sound lp4b (lpAt 34 4 (by decide)) s hpc hb, rfl, rfl,
    by simp only [Result.toState_getReg, lp4b.res, RegFile.get, E.eval, BinOp.eval, hgp, show (0x1000#64 : Word) + 864#64 = ADDR_AUTH0 by decide]; exact hnd.1,
    by simp only [Result.toState_getReg, lp4b.res, RegFile.get, E.eval, BinOp.eval, hgp, show (0x1000#64 : Word) + 872#64 = ADDR_AUTH0 + 8#64 by decide]; exact hnd.2.1, hr6,
    SymState.regsPreserved rfl s _, fun _ => rfl⟩

theorem run_lp5a (s : MachineState) (gd : GoodDigest) (nd : Node) (hpc : s.pc = lpP 38) (hgp : s.getReg .x3 = 0x1000#64)
    (h8 : s.getReg .x8 = BitVec.ofNat 64 (htTree 0 gd.pos.nat)) (h9 : s.getReg .x9 = BitVec.ofNat 64 (gd.pos.leafAt 0))
    (h18 : s.getReg .x18 = BitVec.ofNat 64 RODATA_LO)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 ((nd.toNat / htCarryT 0) % 2 ^ 64))
    (h11 : s.getReg .x11 = BitVec.ofNat 64 ((nd.toNat / htCarryT 0) / 2 ^ 64))
    (h12 : s.getReg .x12 = BitVec.ofNat 64 (nd.toNat % htCarryT 0)) :
    ∃ t, Steps signImage s 13 13 t ∧ t.pc = lpP 51 ∧ t.getReg .x5 = BitVec.ofNat 64 ADDR_UB ∧
      W2At t (ADDR_CARRY + 16#64) (auth0Strip 0 nd).1 ∧ t.getMem ADDR_CTRS = 0#64 ∧
      t.getMem (ubA 0) = BitVec.ofNat 64 (4 + gd.pos.leafAt 0 * 2 ^ 12) ∧
      t.getMem (ubA 8) = BitVec.ofNat 64 (htTree 0 gd.pos.nat) ∧
      t.getMem (ubA 48) = 0#64 ∧ t.getMem (ubA 56) = 0#64 ∧
      t.getMem (ubA 96) = BitVec.ofNat 64 (auth0Strip 0 nd).2 ∧
      t.getMem (ubA 104) = BitVec.ofNat 64 RODATA_LO ∧
      RegsPreserved [.x5, .x6] s t ∧ MemEqOutside [(0x1070, 0x1078), (0x10a0, 0x10b0), (ADDR_UB, ADDR_UB + 0xb8)] s t := by
  have hb : lp5a.res.obligs s := by
    simp only [Result.obligs, lp5a.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hgp]; decide
  have hhdr : (s.getReg .x9 <<< 12) ||| 4#64 = BitVec.ofNat 64 (4 + gd.pos.leafAt 0 * 2 ^ 12) := by
    rw [h9]; exact lf0_hdr_bv (lf0_lt gd.pos)
  have hm : ∀ b, (lp5a.res.toState s).getMem b = chain (s.getMem b) b
      [(0x4968, s.getReg .x18), (0x4960, s.getReg .x12), (0x4938, 0#64), (0x4930, 0#64),
       (0x4908, s.getReg .x8), (0x4900, (s.getReg .x9 <<< 12) ||| 4#64),
       (0x1070, 0#64), (0x10a8, s.getReg .x11), (0x10a0, s.getReg .x10)] := fun b => by
    simp only [Result.toState_getMem, lp5a.res, memEval, Addr.eval, E.eval, hgp, chain]; rfl
  refine ⟨_, symRun_sound lp5a (lpAt 38 13 (by decide)) s hpc hb, rfl, rfl, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    SymState.regsPreserved rfl s _, fun a ha => ?_⟩
  · rw [hm]; simp only [chain, ADDR_CARRY]
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
      if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide), h10]
    apply BitVec.eq_of_toNat_eq; simp [auth0Strip]
  · rw [hm]; simp only [chain, ADDR_CARRY]
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
      if_neg (by decide), if_neg (by decide), if_pos (by decide), h11]; rfl
  · rw [hm]; simp only [chain, ADDR_CTRS]
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
      if_neg (by decide)]; simp only [↓reduceIte]
  · rw [hm]; simp only [chain, ubA, ADDR_UB]
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]; simp only [↓reduceIte]
    exact hhdr
  · rw [hm]; simp only [chain, ubA, ADDR_UB]
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]; simp only [↓reduceIte]; exact h8
  · rw [hm]; simp only [chain, ubA, ADDR_UB]
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide)]; simp only [↓reduceIte]
  · rw [hm]; simp only [chain, ubA, ADDR_UB]
    rw [if_neg (by decide), if_neg (by decide)]; simp only [↓reduceIte]
  · rw [hm]; simp only [chain, ubA, ADDR_UB]
    rw [if_neg (by decide)]; simp only [↓reduceIte]; exact h12
  · rw [hm]; simp only [chain, ubA, ADDR_UB]
    simp only [↓reduceIte]; exact h18
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, ADDR_UB] at ha
    obtain ⟨b1, b2, b3⟩ := ha
    have ne : ∀ n : Nat, (0x1070 ≤ n ∧ n < 0x1078 ∨ 0x10a0 ≤ n ∧ n < 0x10b0 ∨ 0x4900 ≤ n ∧ n < 0x49b8) → a ≠ BitVec.ofNat 64 n := by
      rintro n hn rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at b1 b2 b3; omega
    rw [hm]; simp only [chain]
    rw [if_neg (ne 0x4968 (by decide)), if_neg (ne 0x4960 (by decide)), if_neg (ne 0x4938 (by decide)), if_neg (ne 0x4930 (by decide)),
      if_neg (ne 0x4908 (by decide)), if_neg (ne 0x4900 (by decide)), if_neg (ne 0x1070 (by decide)), if_neg (ne 0x10a8 (by decide)),
      if_neg (ne 0x10a0 (by decide))]

theorem run_lp5b (s : MachineState) (hpc : s.pc = lpP 51) (hro : RodataAt s)
    (h5 : s.getReg .x5 = BitVec.ofNat 64 ADDR_UB) (h18 : s.getReg .x18 = BitVec.ofNat 64 RODATA_LO) :
    ∃ t, Steps signImage s 5 5 t ∧ t.pc = lpP 56 ∧
      t.getMem (ubA 112) = BitVec.ofNat 64 (mTop 4) ∧ t.getMem (ubA 120) = BitVec.ofNat 64 SKIP_K ∧ t.getMem (ubA 144) = 0#64 ∧
      RegsPreserved [.x6] s t ∧ MemEqOutside [(ADDR_UB + 112, ADDR_UB + 152)] s t := by
  have hb : lp5b.res.obligs s := by
    simp only [Result.obligs, lp5b.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h5, h18]
    decide
  have hr7 : s.getMem (s.getReg .x18 + 56#64) = BitVec.ofNat 64 (mTop 4) := by
    rw [h18]; exact (hro 7 (by decide)).trans offers_fts_tab
  have hm : ∀ b, (lp5b.res.toState s).getMem b = chain (s.getMem b) b
      [(0x4990, 0#64), (0x4978, 13#64), (0x4970, s.getMem (s.getReg .x18 + 56#64))] := fun b => by
    simp only [Result.toState_getMem, lp5b.res, memEval, Addr.eval, E.eval, BinOp.eval, h5, chain, ADDR_UB]; rfl
  refine ⟨_, symRun_sound lp5b (lpAt 51 5 (by decide)) s hpc hb, rfl, ?_, ?_, ?_,
    SymState.regsPreserved rfl s _, memOne_l0 (by decide) fun a ha => ?_⟩
  · rw [hm]; simp only [chain, ubA, ADDR_UB]; rw [if_neg (by decide), if_neg (by decide)]; simp only [↓reduceIte]; exact hr7
  · rw [hm]; simp only [chain, ubA, ADDR_UB]; rw [if_neg (by decide)]; simp only [↓reduceIte]
  · rw [hm]; simp only [chain, ubA, ADDR_UB]; simp only [↓reduceIte]
  · rw [hm]; simp only [chain]
    rw [if_neg (ha (ADDR_UB + 144) (by decide) (by decide)), if_neg (ha (ADDR_UB + 120) (by decide) (by decide)),
      if_neg (ha (ADDR_UB + 112) (by decide) (by decide))]

theorem run_lp5c (u : MachineState) (hpc : u.pc = lpP 56) (q : Nat) (s : MachineState) (hq : q + 48 = (s.getReg .x2).toNat)
    (hq8 : q % 8 = 0) (hqM : q + 48 ≤ MEMORY_BYTES) (u2 : u.getReg .x2 = BitVec.ofNat 64 q)
    (hs : ∀ x ∈ l0Saves q s, u.getMem (BitVec.ofNat 64 x.1) = x.2) (hk : RegsPreserved l0Clob s u) :
    ∃ v, Steps signImage u 9 9 v ∧ v.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved callerClob s v ∧ ∀ x, v.getMem x = u.getMem x := by
  have hM : MEMORY_BYTES < 2 ^ 64 := by decide
  have s0 := symRun_sound lp5c (lpAt 56 2 (by decide)) u hpc trivial
  have r0 : RegsPreserved [.x5] u (lp5c.res.toState u) := SymState.regsPreserved rfl u _
  have m0 : ∀ x, (lp5c.res.toState u).getMem x = u.getMem x := fun _ => rfl
  have x2_0 : (lp5c.res.toState u).getReg .x2 = BitVec.ofNat 64 q := u2
  have x5_0 : (lp5c.res.toState u).getReg .x5 = BitVec.ofNat 64 (q + 48) := by
    change u.getReg .x2 + 48#64 = _; rw [u2, show (48#64 : Word) = BitVec.ofNat 64 48 from rfl, bv_ofNat_add]
  have p0 : (lp5c.res.toState u).pc = SG_PC_restore + 32#64 := rfl
  generalize lp5c.res.toState u = t0 at *
  have x2n : (t0.getReg .x2).toNat = q := by rw [x2_0, bv_ofNat_toNat_of_lt (by omega)]
  obtain ⟨v, s1, pv, _, v8, v9, v18, v19, v2, rv, mv⟩ := SaveRestore.restore8_spec codeAt_SG_restore t0 p0 (by rw [x2n]; omega) (by rw [x2n]; omega)
  have ld : ∀ j w, (q + j, w) ∈ l0Saves q s → t0.getMem (t0.getReg .x2 + BitVec.ofNat 64 j) = w := fun j w h => by
    rw [m0, x2_0, bv_ofNat_add]; exact hs _ h
  have ra : t0.getMem (t0.getReg .x2) = s.getReg .x1 := by rw [m0, x2_0]; exact hs (q, s.getReg .x1) (by simp [l0Saves])
  refine ⟨v, (s0.trans s1).of_eq rfl rfl, by rw [pv, ra], fun r hr => ?_, fun x => (mv x).trans (m0 x)⟩
  by_cases c : r ∈ ([.x2, .x8, .x9, .x18, .x19] : List Reg)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at c
    rcases c with rfl | rfl | rfl | rfl | rfl
    · rw [v2, x5_0, hq]; exact BitVec.eq_of_toNat_eq (bv_ofNat_toNat_of_lt (s.getReg .x2).isLt)
    · exact v8.trans (ld 8 _ (by simp [l0Saves]))
    · exact v9.trans (ld 16 _ (by simp [l0Saves]))
    · exact v18.trans (ld 24 _ (by simp [l0Saves]))
    · exact v19.trans (ld 32 _ (by simp [l0Saves]))
  · rw [rv r (fun h => (List.mem_cons.1 h).elim (fun h => hr (by rw [h]; decide)) c), r0 r (fun h => hr (by simp at h; subst h; decide)), hk r]
    intro h
    have key : ∀ x ∈ l0Clob, x ∈ callerClob ∨ x ∈ ([.x2, .x8, .x9, .x18, .x19] : List Reg) := by decide
    exact (key r h).elim hr c

/-! ### Full `l0_prep` specification -/

theorem l0Prep_spec (s : MachineState) (seed : BitVec 128) (gd : GoodDigest) (hpc : s.pc = SG_PC_l0_prep)
    (hgp : s.getReg .x3 = 0x1000#64) (htp : s.getReg .x4 = 0x4000#64)
    (hro : RodataAt s) (hgd : DigestInMem s gd) (hseed : SkSeedInMem s seed) (hsp : StackMS s 208) (hhi : (s.getReg .x2).toNat ≤ RO_MS) :
    SimRun signImage s (sib0M seed gd.pos) 78000 (fun t s0 c =>
      Ret s t callerClob (l0R s) ∧ Cost c 80000 1120 ∧
      s0.lf = gd.pos.leafAt 0 ^^^ 1 ∧ InMerkle s0.nd ∧ NodeAt t ADDR_AUTH0 s0.nd ∧ CoefAt t ADDR_COEF_B s0.coefs ∧
      W2At t (ADDR_CARRY + 16#64) (auth0Strip 0 s0.nd).1 ∧ t.getMem ADDR_CTRS = 0#64 ∧
      UBFtsAt t (htTree 0 gd.pos.nat) (gd.pos.leafAt 0) (auth0Strip 0 s0.nd).2 (BitVec.ofNat 64 RODATA_LO)) := by
  have hM64 : MEMORY_BYTES < 2 ^ 64 := by decide
  have hRO : RO_MS = 0xffe8f0 ∧ RODATA_LO = 0xfffa70 ∧ MS_TAB_END = 14245888 ∧ MEMORY_BYTES = 16777216 := by decide
  obtain ⟨sp8, splo, sphi⟩ := hsp
  obtain ⟨q, hq⟩ : ∃ q, q + 48 = (s.getReg .x2).toNat := ⟨_, Nat.sub_add_cancel (by omega)⟩
  have eqq : (s.getReg .x2).toNat - 48 = q := by omega
  obtain ⟨t0, s0a, p0a, x2_0, r0a, m0a, sv0⟩ := run_lp0a s hpc ⟨sp8, by omega, by omega⟩
  rw [eqq] at x2_0 m0a sv0
  rw [← hq] at m0a
  have x2n : (t0.getReg .x2).toNat = q := by rw [x2_0]; exact bv_ofNat_toNat_of_lt (by omega)
  have m0a_out : ∀ n w, n + w < q ∨ q + 48 ≤ n → ∀ r ∈ [(q, q + 48)], n + w < r.1 ∨ r.2 ≤ n := fun n w h => by simpa using h
  have ro0 : RodataAt t0 := ro_frame m0a (fun n hn => m0a_out n 0 (by omega)) hro
  have gd0 : DigestInMem t0 gd := dig_frame m0a (fun n _ _ _ => m0a_out n 0 (by omega)) hgd
  have sd0 : SkSeedInMem t0 seed := seed_frame m0a (m0a_out 0x10 8 (by omega)) hseed
  have x3_0 : t0.getReg .x3 = 0x1000#64 := (r0a _ (by decide)).trans hgp
  have x4_0 : t0.getReg .x4 = 0x4000#64 := (r0a _ (by decide)).trans htp
  obtain ⟨t1, s0b, p0b, x1_1, x8_1, x9_1, x18_1, a0_1, a1_1, a2_1, a3_1, a4_1, r0b, m0b⟩ := run_lp0b t0 gd p0a x3_0 x4_0 ro0 gd0
  have x2_1 : t1.getReg .x2 = BitVec.ofNat 64 q := (r0b _ (by decide)).trans x2_0
  have x3_1 : t1.getReg .x3 = 0x1000#64 := (r0b _ (by decide)).trans x3_0
  have x4_1 : t1.getReg .x4 = 0x4000#64 := (r0b _ (by decide)).trans x4_0
  have x2n1 : (t1.getReg .x2).toNat = q := by rw [x2_1]; exact bv_ofNat_toNat_of_lt (by omega)
  have hlf0 := lf0_lt gd.pos
  have hco := coefs_spec treeAt_SG.field t1 p0b seed 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0 / 4) 0x4700#64
    (by decide) (by unfold nGrps htN at *; omega) (Or.inr (Or.inr rfl))
    ⟨by rw [x2n1]; omega, by rw [x2n1]; omega, by rw [x2n1]; omega⟩
    (seed_frame (frame_of_eq m0b) (by simp) sd0) a0_1 a1_1 a2_1 a3_1 a4_1
  have esib : sib0M seed gd.pos = coefsM seed 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0 / 4) >>= fun co =>
      (fun x => (⟨gd.pos.leafAt 0 ^^^ 1, co, x.1⟩ : Pre)) <$> htLeafM 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0 ^^^ 1) co [] := by
    unfold sib0M; refine bind_congr fun co => ?_; rw [map_eq_bind_pure_comp]; rfl
  rw [esib]
  refine (SimRun.steps_then (s0a.trans s0b) (SimRun.bind_flat (m₂ := 39910)
    (Q := fun t s0 c => Ret s t callerClob (l0R s) ∧ Cost c 79981 1120 ∧
      s0.lf = gd.pos.leafAt 0 ^^^ 1 ∧ InMerkle s0.nd ∧ NodeAt t ADDR_AUTH0 s0.nd ∧ CoefAt t ADDR_COEF_B s0.coefs ∧
      W2At t (ADDR_CARRY + 16#64) (auth0Strip 0 s0.nd).1 ∧ t.getMem ADDR_CTRS = 0#64 ∧
      UBFtsAt t (htTree 0 gd.pos.nat) (gd.pos.leafAt 0) (auth0Strip 0 s0.nd).2 (BitVec.ofNat 64 RODATA_LO))
    hco fun t2 co c1 ⟨⟨p2, r2, m2⟩, hcs2, _, hc1⟩ _ => ?_)).conseq (by decide) ?_
  · rw [x1_1, show lpP 13 &&& ~~~1#64 = lpP 13 by decide] at p2
    rw [stk, x2n1, show (0x4700#64 : Word).toNat = 0x4700 from rfl] at m2
    have m2_out : ∀ n w, n + w < 0x1000 ∨ 0x1040 ≤ n → n + w < 0x4000 ∨ 0x40a0 ≤ n → n + w < 0x4700 ∨ 0x4828 ≤ n → n + w < q - 80 ∨ q ≤ n →
        ∀ r ∈ [((0x1000 : Nat), 0x1040), (0x4000, 0x40a0), (0x4700, 0x4828), (q - 80, q)], n + w < r.1 ∨ r.2 ≤ n := fun n w a b c d => by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; exact ⟨a, b, c, d⟩
    have ro2 : RodataAt t2 := ro_frame m2 (fun n hn => m2_out n 0 (by omega) (by omega) (by omega) (by omega)) (ro_frame (frame_of_eq m0b) (by simp) ro0)
    have x2_2 : t2.getReg .x2 = BitVec.ofNat 64 q := (r2 _ (by decide)).trans x2_1
    have x3_2 : t2.getReg .x3 = 0x1000#64 := (r2 _ (by decide)).trans x3_1
    have x4_2 : t2.getReg .x4 = 0x4000#64 := (r2 _ (by decide)).trans x4_1
    have x8_2 : t2.getReg .x8 = BitVec.ofNat 64 (htTree 0 gd.pos.nat) := (r2 _ (by decide)).trans x8_1
    have x9_2 : t2.getReg .x9 = BitVec.ofNat 64 (gd.pos.leafAt 0) := (r2 _ (by decide)).trans x9_1
    have x18_2 : t2.getReg .x18 = BitVec.ofNat 64 RODATA_LO := (r2 _ (by decide)).trans x18_1
    obtain ⟨t3, s1, p3, x1_3, b0, b1, b2, b3, b4, b5, b6, r1, m1⟩ := run_lp1 t2 gd p2 x4_2 ro2 x8_2 x9_2 x18_2
    have x2_3 : t3.getReg .x2 = BitVec.ofNat 64 q := (r1 _ (by decide)).trans x2_2
    have x2n3 : (t3.getReg .x2).toNat = q := by rw [x2_3]; exact bv_ofNat_toNat_of_lt (by omega)
    have hlf := htLeaf_spec treeAt_SG t3 p3 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0 ^^^ 1) co [] 0x4700#64 0
      (by decide) (lf0_xor_lt gd.pos) (Or.inr (Or.inr rfl))
      (coef_frame_l0 (frame_of_eq m1) hcs2 (by decide) (by simp))
      (fun _ => by simp; decide) (Or.inl rfl)
      ⟨by rw [x2n3]; omega, by rw [x2n3]; omega, by rw [x2n3]; omega⟩ ((r1 _ (by decide)).trans x3_2)
      b0 b1 b2 b3 b4 b5 b6
    generalize htLeafM 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0 ^^^ 1) co [] = leafComp at hlf ⊢
    refine SimRun.then_steps_var (M := 901)
      (Q := fun t s0 c2 => Ret s t callerClob (l0R s) ∧ Cost (c1.add c2) 79981 1120 ∧
        s0.lf = gd.pos.leafAt 0 ^^^ 1 ∧ InMerkle s0.nd ∧ NodeAt t ADDR_AUTH0 s0.nd ∧ CoefAt t ADDR_COEF_B s0.coefs ∧
        W2At t (ADDR_CARRY + 16#64) (auth0Strip 0 s0.nd).1 ∧ t.getMem ADDR_CTRS = 0#64 ∧
        UBFtsAt t (htTree 0 gd.pos.nat) (gd.pos.leafAt 0) (auth0Strip 0 s0.nd).2 (BitVec.ofNat 64 RODATA_LO))
      ((SimRun.steps_then s1 hlf).map fun x => (⟨gd.pos.leafAt 0 ^^^ 1, co, x.1⟩ : Pre)) ?_
    rintro t4 s0 c2 ⟨⟨nd, mid⟩, ⟨c2', ⟨⟨p4, r4, m4⟩, hn4, hmer4, _, hc2⟩, _, rfl⟩, rfl⟩ _
    rw [x1_3, show lpP 22 &&& ~~~1#64 = lpP 22 by decide] at p4
    have m4' : MemEqOutside [(0x1000, 0x1060), (0x1600, 0x19c0), (0x3900, 0x3bd0), (q - 160, q)] t3 t4 :=
      frame_sub m4 fun n hn => by
        simp only [if_true, stk, x2n3, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hn ⊢
        obtain ⟨k1, k2, k3, k4⟩ := hn
        exact ⟨by omega, by omega, by omega, by omega, by omega⟩
    have m4_out : ∀ n w, n + w < 0x1000 ∨ 0x1060 ≤ n → n + w < 0x1600 ∨ 0x19c0 ≤ n → n + w < 0x3900 ∨ 0x3bd0 ≤ n → n + w < q - 160 ∨ q ≤ n →
        ∀ r ∈ [((0x1000 : Nat), 0x1060), (0x1600, 0x19c0), (0x3900, 0x3bd0), (q - 160, q)], n + w < r.1 ∨ r.2 ≤ n := fun n w a b c d => by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; exact ⟨a, b, c, d⟩
    have ro4 : RodataAt t4 := ro_frame m4' (fun n hn => m4_out n 0 (by omega) (by omega) (by omega) (by omega)) (ro_frame (frame_of_eq m1) (by simp) ro2)
    have hcs4 : CoefAt t4 0x4700#64 co := coef_frame_l0 m4' (coef_frame_l0 (frame_of_eq m1) hcs2 (by decide) (by simp)) (by decide) (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)
    have R14 : RegsPreserved callerClob t2 t4 := r1.trans r4 (fun _ h => h) (fun _ h => h)
    have x3_4 : t4.getReg .x3 = 0x1000#64 := (R14 _ (by decide)).trans x3_2
    have x4_4 : t4.getReg .x4 = 0x4000#64 := (R14 _ (by decide)).trans x4_2
    obtain ⟨t5, s2, p5, hnd5, v5_5, v6_5, r5, m5⟩ := run_lp2 t4 nd p4 x3_4 x4_4 hn4
    obtain ⟨t6, s3, p6, v5_6, cpy6, r6, m6⟩ := run_lp3_loop 35 0 t5 (by decide) p5 v5_5 v6_5
    obtain ⟨t7, s4a, p7, cl7, r7, m7⟩ := run_lp4a t6 p6 v5_6
    have R47 : RegsPreserved [.x5, .x6, .x7] t4 t7 := (r5.trans r6 (c := [.x5, .x6, .x7]) (by decide) (by decide)).trans r7 (fun _ h => h) (by decide)
    have m57 : MemEqOutside [(0x4300, 0x4428)] t5 t7 := fun a ha => by
      simp only [List.forall_mem_singleton] at ha
      rw [m7 a (by simp only [List.forall_mem_singleton]; omega), m6 a (by simp only [List.forall_mem_singleton]; omega)]
    have hcs7 : CoefAt t7 ADDR_COEF_B co :=
      coef_copy_l0 (coef_frame_l0 m5 hcs4 (by decide) (by simp only [List.forall_mem_singleton]; omega))
        (fun j hj => (getMem_frame m7 (by omega) (by simp only [List.forall_mem_singleton]; omega)).trans (cpy6 j (Nat.zero_le _) hj))
        (cl7.trans (congrArg (· + 18446744073709550592#64) (getMem_frame m6 (by decide) (by simp only [List.forall_mem_singleton]; omega))))
    have hnd7 : NodeAt t7 ADDR_AUTH0 nd :=
      node_frame m57 (by decide) (by simp only [List.forall_mem_singleton]; omega) hnd5
    have ro7 : RodataAt t7 := ro_frame m57 (fun n hn => by simp only [List.forall_mem_singleton]; omega)
      (ro_frame m5 (fun n hn => by simp only [List.forall_mem_singleton]; omega) ro4)
    have x18_7 : t7.getReg .x18 = BitVec.ofNat 64 RODATA_LO := (R47 _ (by decide)).trans ((R14 _ (by decide)).trans x18_2)
    have x3_7 : t7.getReg .x3 = 0x1000#64 := (R47 _ (by decide)).trans x3_4
    obtain ⟨t8, s4b, p8, x1_8, x10_8, x11_8, x12_8, r8, m8⟩ := run_lp4b t7 nd p7 x3_7 ro7 hnd7 x18_7
    obtain ⟨t9, k9, cyc9, hk9, hcyc9, s9, p9, x10_9, x11_9, x12_9, r9, m9⟩ :=
      S2795.Machine.LeafMathSpecs.divmod128_64_spec codeAt_SG_divmod_128_64 t8 p8 (nodeLo0 nd) (nodeLo1 nd) (htCarryT 0) (by decide) (by decide) x10_8 x11_8 x12_8
    rw [x1_8, show lpP 38 &&& ~~~1#64 = lpP 38 by decide] at p9
    rw [node_val_l0 hmer4] at x10_9 x11_9 x12_9
    have R79 : RegsPreserved callerClob t7 t9 := (r8.mono (by decide)).trans (r9.mono (by decide)) (fun _ h => h) (fun _ h => h)
    have R19 : RegsPreserved callerClob t1 t9 := ((r2.trans R14 (fun _ h => h) (fun _ h => h)).trans (R47.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans R79 (fun _ h => h) (fun _ h => h)
    obtain ⟨t10, s5a, p10, x5_10, hw2_10, hctr_10, ub0, ub8, ub48, ub56, ub96, ub104, r10, m10⟩ :=
      run_lp5a t9 gd nd p9 ((R79 _ (by decide)).trans x3_7) ((R19 _ (by decide)).trans x8_1) ((R19 _ (by decide)).trans x9_1) ((R19 _ (by decide)).trans x18_1) x10_9 x11_9 x12_9
    have ro10 : RodataAt t10 := ro_frame m10 (fun n hn => by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, ADDR_UB]; omega)
      (ro_frame (frame_of_eq fun a => (m9 a).trans (m8 a)) (by simp) ro7)
    obtain ⟨t11, s5b, p11, ub112, ub120, ub144, r11, m11⟩ :=
      run_lp5b t10 p10 ro10 x5_10 ((r10 _ (by decide)).trans ((R19 _ (by decide)).trans x18_1))
    have R1_11 : RegsPreserved callerClob t1 t11 := (R19.trans (r10.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans (r11.mono (by decide)) (fun _ h => h) (fun _ h => h)
    have Rs11 : RegsPreserved l0Clob s t11 :=
      ((r0a.mono (by decide)).trans (r0b.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans (R1_11.mono (by decide)) (fun _ h => h) (fun _ h => h)
    have m_t0_t11 : MemEqOutside [(0x1000, 0x1060), (0x1070, 0x1078), (0x10a0, 0x10b0), (0x1360, 0x1378), (0x1600, 0x19c0), (0x3900, 0x3bd0),
        (0x4000, 0x40a0), (0x4300, 0x4428), (0x4700, 0x4828), (ADDR_UB, ADDR_UB + 0xb8), (q - 160, q)] t0 t11 := fun a ha => by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, ADDR_UB] at ha
      obtain ⟨z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11⟩ := ha
      rw [m11 a (by simp only [List.forall_mem_singleton, ADDR_UB]; omega),
        m10 a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, ADDR_UB]; omega),
        m9 a, m8 a,
        m57 a (by simp only [List.forall_mem_singleton]; omega),
        m5 a (by simp only [List.forall_mem_singleton]; omega),
        m4' a (m4_out a.toNat 0 z1 z5 z6 z11), m1 a,
        m2 a (m2_out a.toNat 0 (by omega) z7 z9 (by omega)), m0b a]
    have keep : ∀ x ∈ l0Saves q s, t11.getMem (BitVec.ofNat 64 x.1) = x.2 := fun x hx => by
      have hx' : q ≤ x.1 ∧ x.1 < q + 48 := by
        simp only [l0Saves, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega
      exact (getMem_frame m_t0_t11 (by omega) (by
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, ADDR_UB]; omega)).trans (sv0 x hx)
    obtain ⟨t12, s5c, p12, r12, m12⟩ := run_lp5c t11 p11 q s hq (by omega) (by omega) ((R1_11 _ (by decide)).trans x2_1) keep Rs11
    have m7_12 : MemEqOutside [(0x1070, 0x1078), (0x10a0, 0x10b0), (ADDR_UB, ADDR_UB + 0xb8)] t7 t12 := fun a ha => by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, ADDR_UB] at ha
      rw [m12 a, m11 a (by simp only [List.forall_mem_singleton, ADDR_UB]; omega),
        m10 a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, ADDR_UB]; omega), m9 a, m8 a]
    have m10_12 : MemEqOutside [(ADDR_UB + 112, ADDR_UB + 152)] t10 t12 := fun a ha => by
      rw [m12 a, m11 a ha]
    have m_s_12 : MemEqOutside (l0R s) s t12 := fun a ha => by
      simp only [l0R, stk, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, ADDR_UB] at ha
      obtain ⟨z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11⟩ := ha
      rw [m12 a, m_t0_t11 a (by
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, ADDR_UB]; omega),
        m0a a (m0a_out a.toNat 0 (by omega))]
    refine ⟨5 + 144 + 3 + 4 + k9 + 13 + 5 + 9, 5 + 144 + 3 + 4 + cyc9 + 13 + 5 + 9, t12, by omega,
      (((((((s2.trans s3).trans s4a).trans s4b).trans s9).trans s5a).trans s5b).trans s5c).of_eq (by omega) (by omega),
      ⟨p12, r12, m_s_12⟩, ?_, rfl, hmer4,
      node_frame m7_12 (by decide) (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, ADDR_UB]; omega) hnd7,
      coef_frame_l0 m7_12 hcs7 (by decide) (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, ADDR_UB]; omega),
      ⟨(getMem_frame m10_12 (by decide) (by simp only [List.forall_mem_singleton, ADDR_UB, ADDR_CARRY]; decide)).trans hw2_10.1,
       (getMem_frame m10_12 (by decide) (by simp only [List.forall_mem_singleton, ADDR_UB, ADDR_CARRY]; decide)).trans hw2_10.2⟩,
      (getMem_frame m10_12 (by decide) (by simp only [List.forall_mem_singleton, ADDR_UB]; omega)).trans hctr_10,
      ⟨(getMem_frame m10_12 (by decide) (by simp only [List.forall_mem_singleton, ADDR_UB]; omega)).trans ub0,
       (getMem_frame m10_12 (by decide) (by simp only [List.forall_mem_singleton, ADDR_UB]; omega)).trans ub8,
       (getMem_frame m10_12 (by decide) (by simp only [List.forall_mem_singleton, ADDR_UB]; omega)).trans ub48,
       (getMem_frame m10_12 (by decide) (by simp only [List.forall_mem_singleton, ADDR_UB]; omega)).trans ub56,
       (getMem_frame m10_12 (by decide) (by simp only [List.forall_mem_singleton, ADDR_UB]; omega)).trans ub96,
       (getMem_frame m10_12 (by decide) (by simp only [List.forall_mem_singleton, ADDR_UB]; omega)).trans ub104,
       (m12 _).trans ub112, (m12 _).trans ub120, (m12 _).trans ub144⟩⟩
    have hbl : 5 + (htL 0 * (htW 0 - 1) + 2) ≤ 1120 := by decide
    exact cost_mono (cost_add hc1 (cost_add (cost_add (cost_steps (K := 9) le_rfl) hc2) (cost_steps (K := 901) (by omega)))) (by omega) (by omega)
  · rintro t s0 c ⟨c', ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, _, rfl⟩ _
    exact ⟨h1, cost_mono (cost_add (cost_steps (K := 19) le_rfl) h2) (by omega) (by omega), h3, h4, h5, h6, h7, h8, h9⟩

/-! ### `bgs_ms_hook` (`0x4328`, 12 words) -/

theorem run_hk0 (s : MachineState) (hpc : s.pc = hkP 0) (hsp : StackOK s 240) :
    ∃ t, Steps signImage s 6 6 t ∧ t.pc = SG_PC_l0_prep ∧ t.getReg .x1 = hkP 6 ∧
      t.getReg .x2 = BitVec.ofNat 64 ((s.getReg .x2).toNat - 32) ∧
      RegsPreserved [.x1, .x2] s t ∧ MemEqOutside [((s.getReg .x2).toNat - 32, (s.getReg .x2).toNat)] s t ∧
      ∀ x ∈ hkSaves ((s.getReg .x2).toNat - 32) s, t.getMem (BitVec.ofNat 64 x.1) = x.2 := by
  obtain ⟨h1, h2, h3⟩ := hsp
  have hM : MEMORY_BYTES < 2 ^ 64 := by decide
  obtain ⟨q, hq⟩ : ∃ q, q + 32 = (s.getReg .x2).toNat := ⟨_, Nat.sub_add_cancel (by omega)⟩
  have eq : (s.getReg .x2).toNat - 32 = q := by omega
  have e : ∀ j, 0 < j → j ≤ 32 → s.getReg .x2 + BitVec.ofNat 64 (2 ^ 64 - j) = BitVec.ofNat 64 (q + (32 - j)) := fun j h0 hj => by
    rw [sub_imm _ j h0 (by omega)]; congr 1; omega
  have hb : hk0.res.obligs s := by
    simp only [Result.obligs, hk0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    have v : ∀ j, 0 < j → j ≤ 32 → j % 8 = 0 → accessValid (s.getReg .x2 + BitVec.ofNat 64 (2 ^ 64 - j)) 8 = true := fun j h0 hj h8 => by
      rw [e j h0 hj]; exact valid8 (by omega) (by omega)
    exact ⟨v 8 (by decide) (by decide) rfl, v 16 (by decide) (by decide) rfl, v 24 (by decide) (by decide) rfl, v 32 (by decide) (by decide) rfl⟩
  have hm : ∀ b, (hk0.res.toState s).getMem b = chain (s.getMem b) b (hkSaves q s) := fun b => by
    simp only [hkSaves, chain]
    rw [← e 8 (by decide) (by decide), ← e 16 (by decide) (by decide), ← e 24 (by decide) (by decide),
      show BitVec.ofNat 64 q = _ from (e 32 (by decide) (by decide)).symm]
    rfl
  refine ⟨_, symRun_sound hk0 (hkAt 0 6 (by decide)) s hpc hb, rfl, rfl, ?_, SymState.regsPreserved rfl s _, fun b hb => ?_, fun x hx => ?_⟩
  · rw [eq]; exact e 32 (by decide) (by decide)
  · rw [hm]
    have hb := hb _ List.mem_cons_self
    simp only [eq] at hb
    refine chain_out fun x hx c => ?_
    have hx' : q ≤ x.1 ∧ x.1 < q + 32 := by
      simp only [hkSaves, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> simp only <;> omega
    rw [c, bv_ofNat_toNat_of_lt (by omega)] at hb; omega
  · rw [eq] at hx
    rw [hm]
    have hr : ∀ y ∈ hkSaves q s, q ≤ y.1 ∧ y.1 < q + 32 := fun y hy => by
      simp only [hkSaves, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> simp only <;> omega
    refine chain_get (by have := hr x hx; omega) (fun y hy => ⟨by have := hr y hy; omega, fun c => ?_⟩) hx
    simp only [hkSaves, List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl | rfl <;> first | rfl | (simp only at c; omega)

theorem run_hk1 (u : MachineState) (hpc : u.pc = hkP 6) (q : Nat) (s : MachineState) (hq : q + 32 = (s.getReg .x2).toNat)
    (hq8 : q % 8 = 0) (hqM : q + 32 ≤ MEMORY_BYTES) (u2 : u.getReg .x2 = BitVec.ofNat 64 q)
    (hs : ∀ x ∈ hkSaves q s, u.getMem (BitVec.ofNat 64 x.1) = x.2) (hk : RegsPreserved (.x2 :: callerClob) s u) :
    ∃ v, Steps signImage u 6 6 v ∧ v.pc = SG_PC_ms_search ∧ RegsPreserved hookClob s v ∧ ∀ x, v.getMem x = u.getMem x := by
  have hM : MEMORY_BYTES < 2 ^ 64 := by decide
  have o2 : hk1.res.obligs u := by
    have v : ∀ j, j % 8 = 0 → j ≤ 24 → accessValid (u.getReg .x2 + BitVec.ofNat 64 j) 8 = true := fun j h8 hj => by
      rw [u2, bv_ofNat_add]; exact valid8 (by omega) (by omega)
    simp only [Result.obligs, hk1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    exact ⟨v 24 rfl (by decide), v 16 rfl (by decide), v 8 rfl (by decide), v 0 rfl (by decide)⟩
  have s2 := symRun_sound hk1 (hkAt 6 6 (by decide)) u hpc o2
  have r2 : RegsPreserved [.x1, .x2, .x10, .x11, .x12] u (hk1.res.toState u) := SymState.regsPreserved rfl u _
  have ld : ∀ j w, (q + j, w) ∈ hkSaves q s → u.getMem (u.getReg .x2 + BitVec.ofNat 64 j) = w := fun j w h => by
    rw [u2, bv_ofNat_add]; exact hs _ h
  have ra : u.getMem (u.getReg .x2) = s.getReg .x1 := by rw [u2]; exact hs (q, s.getReg .x1) (by simp [hkSaves])
  refine ⟨_, s2, rfl, fun r hr => ?_, fun _ => rfl⟩
  · by_cases c : r ∈ ([.x1, .x2, .x10, .x11, .x12] : List Reg)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at c
      rcases c with rfl | rfl | rfl | rfl | rfl
      · exact ra
      · change u.getReg .x2 + 32#64 = _
        rw [u2, show (32#64 : Word) = BitVec.ofNat 64 32 from rfl, bv_ofNat_add, hq]
        exact BitVec.eq_of_toNat_eq (bv_ofNat_toNat_of_lt (s.getReg .x2).isLt)
      · exact ld 8 _ (by simp [hkSaves])
      · exact ld 16 _ (by simp [hkSaves])
      · exact ld 24 _ (by simp [hkSaves])
    · rw [r2 r c, hk r]
      intro h
      have key : ∀ x ∈ Reg.x2 :: callerClob, x ∈ hookClob ∨ x ∈ ([.x1, .x2, .x10, .x11, .x12] : List Reg) := by decide
      exact (key r h).elim hr c

theorem bgsMsHook_spec (s : MachineState) (seed : BitVec 128) (gd : GoodDigest) (hpc : s.pc = SG_PC_bgs_ms_hook)
    (hgp : s.getReg .x3 = 0x1000#64) (htp : s.getReg .x4 = 0x4000#64)
    (hro : RodataAt s) (hgd : DigestInMem s gd) (hseed : SkSeedInMem s seed) (hsp : StackMS s 240) (hhi : (s.getReg .x2).toNat ≤ RO_MS) :
    SimRun signImage s (sib0M seed gd.pos) 78020 (fun t s0 c =>
      t.pc = SG_PC_ms_search ∧ RegsPreserved hookClob s t ∧ MemEqOutside (hookR s) s t ∧ Cost c 80020 1120 ∧
      s0.lf = gd.pos.leafAt 0 ^^^ 1 ∧ InMerkle s0.nd ∧ NodeAt t ADDR_AUTH0 s0.nd ∧ CoefAt t ADDR_COEF_B s0.coefs ∧
      W2At t (ADDR_CARRY + 16#64) (auth0Strip 0 s0.nd).1 ∧ t.getMem ADDR_CTRS = 0#64 ∧
      UBFtsAt t (htTree 0 gd.pos.nat) (gd.pos.leafAt 0) (auth0Strip 0 s0.nd).2 (BitVec.ofNat 64 RODATA_LO)) := by
  have hM64 : MEMORY_BYTES < 2 ^ 64 := by decide
  have hRO : RO_MS = 0xffe8f0 ∧ RODATA_LO = 0xfffa70 ∧ MS_TAB_END = 14245888 ∧ MEMORY_BYTES = 16777216 := by decide
  obtain ⟨sp8, splo, sphi⟩ := hsp
  obtain ⟨q, hq⟩ : ∃ q, q + 32 = (s.getReg .x2).toNat := ⟨_, Nat.sub_add_cancel (by omega)⟩
  have eqq : (s.getReg .x2).toNat - 32 = q := by omega
  obtain ⟨t1, s1, p1, x1_1, x2_1, r1, m1, sv1⟩ := run_hk0 s hpc ⟨sp8, by omega, by omega⟩
  rw [eqq] at x2_1 m1 sv1
  rw [← hq] at m1
  have x2n : (t1.getReg .x2).toNat = q := by rw [x2_1]; exact bv_ofNat_toNat_of_lt (by omega)
  have m1_out : ∀ n w, n + w < q ∨ q + 32 ≤ n → ∀ r ∈ [(q, q + 32)], n + w < r.1 ∨ r.2 ≤ n := fun n w h => by simpa using h
  have hlp := l0Prep_spec t1 seed gd p1 ((r1 _ (by decide)).trans hgp) ((r1 _ (by decide)).trans htp)
    (ro_frame m1 (fun n hn => m1_out n 0 (by omega)) hro)
    (dig_frame m1 (fun n _ _ _ => m1_out n 0 (by omega)) hgd)
    (seed_frame m1 (m1_out 0x10 8 (by omega)) hseed)
    ⟨by rw [x2n]; omega, by rw [x2n]; omega, by rw [x2n]; omega⟩
    (by rw [x2n]; omega)
  refine (SimRun.then_steps_var (M := 6) (SimRun.steps_then s1 hlp) ?_).conseq (by decide) fun _ _ _ h _ => h
  rintro t2 s0 c ⟨c', ⟨⟨p2, r2, m2⟩, hc, hlf, hmer, hnd, hco, hrem, hctr, hub⟩, _, rfl⟩ _
  rw [x1_1, show hkP 6 &&& ~~~1#64 = hkP 6 by decide] at p2
  simp only [l0R, stk, x2n] at m2
  have keep : ∀ x ∈ hkSaves q s, t2.getMem (BitVec.ofNat 64 x.1) = x.2 := fun x hx => by
    have hx' : q ≤ x.1 ∧ x.1 < q + 32 := by
      simp only [hkSaves, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> simp only <;> omega
    exact (getMem_frame m2 (by omega) (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, ADDR_UB]; omega)).trans (sv1 x hx)
  obtain ⟨t3, s3, p3, r3, m3⟩ := run_hk1 t2 p2 q s hq (by omega) (by omega) ((r2 _ (by decide)).trans x2_1) keep
    ((r1.mono (by decide)).trans (r2.mono (by decide)) (fun _ h => h) (fun _ h => h))
  refine ⟨6, 6, t3, le_rfl, s3, p3, r3, fun a ha => ?_,
    cost_mono (cost_add (cost_add (cost_steps (K := 6) le_rfl) hc) (cost_steps (K := 6) le_rfl)) (by omega) (by omega),
    hlf, hmer, NodeAt.same m3 hnd, coef_frame_l0 (frame_of_eq m3) hco (by decide) (by simp),
    ⟨(m3 _).trans hrem.1, (m3 _).trans hrem.2⟩, (m3 _).trans hctr,
    ⟨(m3 _).trans hub.hdr, (m3 _).trans hub.tree, (m3 _).trans hub.z0, (m3 _).trans hub.z1,
     (m3 _).trans hub.carry, (m3 _).trans hub.row, (m3 _).trans hub.offers, (m3 _).trans hub.refused, (m3 _).trans hub.state⟩⟩
  simp only [hookR, stk, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, ADDR_UB] at ha
  obtain ⟨z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11⟩ := ha
  rw [m3 a, m2 a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, ADDR_UB]; omega),
    m1 a (m1_out a.toNat 0 (by omega))]

end ShrincsGolfCandidate.S2769.Machine.FtsSignP
