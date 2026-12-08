import ShrincsGolfCandidate.S2795.Machine.FtsOwnerClimb

/-! # `bgs_build_owner`: the levels together -/

namespace ShrincsGolfCandidate.S2795.Machine.FtsOwn

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

variable {s t : MachineState}

/-! ### Start of a level -/

bbo_block kA 144 4
bbo_block kC 149 2
bbo_block kD 151 3
bbo_block kE 153 1

theorem getByte_nat {A d : Nat} (hA : A % 8 = 0) (hd : d < 8) (h : A + d < 2 ^ 64) : s.getByte (BitVec.ofNat 64 (A + d)) = extractByte (s.getMem (BitVec.ofNat 64 A)) d := by
  have h1 : alignToDword (BitVec.ofNat 64 (A + d)) = BitVec.ofNat 64 A := by
    apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat, bv_ofNat_toNat_of_lt h, bv_ofNat_toNat_of_lt (by omega)]; omega
  have h2 : byteOffset (BitVec.ofNat 64 (A + d)) = d := by rw [byteOffset_eq, bv_ofNat_toNat_of_lt h]; omega
  rw [MachineState.getByte, h1, h2]

theorem xor1_nat {a : Nat} (ha : a < 2 ^ 63) : BitVec.ofNat 64 a ^^^ 1#64 = BitVec.ofNat 64 (a ^^^ 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_xor, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (lt_trans (Nat.xor_lt_two_pow ha (by decide)) (by decide))]; rfl

theorem level_start {o : Own} (ok : o.Ok) {d : Nat} (hpc : s.pc = pcO 144) (c : Ctx o s) (hd : d < roundL o.r)
    (h23 : s.getReg .x23 = BitVec.ofNat 64 (roundL o.r - 1 - d)) :
    ∃ t k c, k ≤ c ∧ c ≤ 10 ∧ Steps signImage s k c t ∧ t.pc = pcO 154 ∧ t.getReg .x24 = BitVec.ofNat 64 d ∧ t.getReg .x25 = BitVec.ofNat 64 (cap o.r d) ∧
      t.getReg .x26 = (if o.act then BitVec.ofNat 64 (o.sib d) else -1) ∧ t.getReg .x27 = BitVec.ofNat 64 0 ∧ Fr [.x5, .x24, .x25, .x26, .x27] [] s t := by
  have h1 := ok.r; have h2 := (shape o.r ok.r).1; have h3 := ok.F0; have h4 := ok.F1; have h5 := ok.F8; have h6 := ok.lf
  have h16 : 2 ^ roundL o.r ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) h2
  have hx24 : BitVec.ofNat 64 (roundL o.r) - BitVec.ofNat 64 (roundL o.r - 1 - d) + 18446744073709551615#64 = BitVec.ofNat 64 d := by
    rw [bv_ofNat_sub (by omega) (by omega), show roundL o.r - (roundL o.r - 1 - d) = d + 1 by omega]; exact bv_add_neg_one (by omega)
  -- row address
  have s1 := blk kA (by decide) hpc (by ev [kA.res, c.x2, bv_ofNat_add]; exact av8 (by omega) (by omega))
  have f1 : Fr [.x5, .x24, .x25, .x26, .x27] [] s (kA.res.toState s) := frR rfl rfl _
  have a5 : (kA.res.toState s).getReg .x5 = BitVec.ofNat 64 (0xfffdc0 + 8 * o.r + d) := by
    ev [kA.res, c.x2, c.x21, h23, bv_ofNat_add, c.rowP]
    rw [BitVec.add_assoc, hx24, bv_ofNat_add]
  have a24 : (kA.res.toState s).getReg .x24 = BitVec.ofNat 64 d := by ev [kA.res, c.x21, h23, hx24]
  have p1 : (kA.res.toState s).pc = pcO 148 := rfl
  generalize kA.res.toState s = t1 at *
  -- the cap
  have ha5 : t1.getReg .x5 + signExtend12 0#12 = BitVec.ofNat 64 (0xfffdc0 + 8 * o.r + d) := by rw [a5]; exact BitVec.add_zero _
  have s2 := Steps.of_lbu (image := signImage) (s := t1) (rd := .x25) (rs1 := .x5) (off := 0#12)
    (by rw [CodeAt.fetch_at codeAt_SG_bgs_build_owner 148 0x0002cc83#32 rfl t1 p1]; rfl) (by rw [ha5]; exact av1 (by omega))
  have hcap : (t1.getByte (t1.getReg .x5 + signExtend12 0#12)).zeroExtend 64 = BitVec.ofNat 64 (cap o.r d) := by
    rw [ha5, getByte_nat (by omega) (by omega) (by omega), f1.2 _ (by simp), c.row]; exact (row_facts o.r ok.r).1 d hd
  rw [hcap] at s2
  have f2 : Fr [.x5, .x24, .x25, .x26, .x27] [] t1 ((t1.setReg .x25 (BitVec.ofNat 64 (cap o.r d))).setPC (t1.pc + 4#64)) :=
    ⟨fun r hr => MachineState.getReg_setPC.trans (setReg_regsPreserved (by decide) _ _ r hr), fun _ _ => rfl⟩
  have b24 : ((t1.setReg .x25 (BitVec.ofNat 64 (cap o.r d))).setPC (t1.pc + 4#64)).getReg .x24 = BitVec.ofNat 64 d := a24
  have b25 : ((t1.setReg .x25 (BitVec.ofNat 64 (cap o.r d))).setPC (t1.pc + 4#64)).getReg .x25 = BitVec.ofNat 64 (cap o.r d) := rfl
  have p2 : ((t1.setReg .x25 (BitVec.ofNat 64 (cap o.r d))).setPC (t1.pc + 4#64)).pc = pcO 149 := by change t1.pc + 4#64 = _; rw [p1]; rfl
  generalize ((t1.setReg .x25 (BitVec.ofNat 64 (cap o.r d))).setPC (t1.pc + 4#64)) = t2 at *
  -- the sibling
  have f12 := f1.trans f2
  have s3 := blk kC (by decide) p2 trivial
  have f3 : Fr [.x5, .x24, .x25, .x26, .x27] [] t2 (kC.res.toState t2) := frR rfl rfl _
  have h19 : t2.getReg .x19 = if o.act then BitVec.ofNat 64 o.lf else -1 := (f12.1 _ (by decide)).trans c.x19
  have p3 : (kC.res.toState t2).pc = if o.act then pcO 151 else pcO 153 := by
    ev [kC.res, h19]
    cases o.act
    · rfl
    · have : ∀ n < 16, (BitVec.ofNat 64 n).slt 0#64 = false := by decide
      simp only [if_true]; rw [this _ (by omega)]; rfl
  cases hact : o.act
  · simp only [hact, Bool.false_eq_true, if_false] at p3 ⊢
    have s4 := blk kE (by decide) p3 trivial
    exact ⟨kE.res.toState (kC.res.toState t2), 8, 8, le_rfl, by decide, (((s1.trans s2).trans s3).trans s4).of_eq rfl rfl, rfl, b24, b25, rfl, rfl,
      (f12.trans f3).trans (frR rfl rfl _)⟩
  · simp only [hact, if_true] at p3 h19 ⊢
    have s4 := blk kD (by decide) p3 trivial
    have b23 : t2.getReg .x23 = BitVec.ofNat 64 (roundL o.r - 1 - d) := (f12.1 _ (by decide)).trans h23
    refine ⟨kD.res.toState (kC.res.toState t2), 10, 10, le_rfl, le_rfl, (((s1.trans s2).trans s3).trans s4).of_eq rfl rfl, rfl, b24, b25, ?_, rfl,
      (f12.trans f3).trans (frR rfl rfl _)⟩
    have e1 : (kC.res.toState t2).getReg .x19 = BitVec.ofNat 64 o.lf := h19
    have e2 : (kC.res.toState t2).getReg .x23 = BitVec.ofNat 64 (roundL o.r - 1 - d) := b23
    rw [Result.toState_getReg]
    simp only [kD.res, RegFile.get, E.eval, BinOp.eval, e1, e2]
    have hdv : o.lf / 2 ^ (roundL o.r - 1 - d) ≤ o.lf := Nat.div_le_self _ _
    rw [bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega), shr_nat _ (by omega), xor1_nat (by omega)]; rfl

/-! ### End of a level -/

bbo_block mA 212 3
bbo_block mB 215 1
bbo_block mC 216 10
bbo_block qA 260 2
bbo_block oA 262 3

theorem mid_run {o : Own} (ok : o.Ok) {d : Nat} (hpc : s.pc = pcO 212) (c : Ctx o s) (hd : d < roundL o.r) (h22 : s.getReg .x22 = BitVec.ofNat 64 (2 ^ (d + 1)))
    (h24 : s.getReg .x24 = BitVec.ofNat 64 d) :
    ∃ t k c, k ≤ c ∧ c ≤ 4 ∧ Steps signImage s k c t ∧ t.pc = (if o.r ≠ 0 ∧ d = 0 then pcO 216 else pcO 226) ∧ t.getReg .x22 = BitVec.ofNat 64 (2 ^ d) ∧
      t.getReg .x27 = BitVec.ofNat 64 0 ∧ Fr [.x22, .x27] [] s t := by
  have h1 := ok.r; have h2 := (shape o.r ok.r).1
  have hs16 : 2 ^ (d + 1) ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) (by omega)
  have s1 := blk mA (by decide) hpc trivial
  have f1 : Fr [.x22, .x27] [] s (mA.res.toState s) := frR rfl rfl _
  have a22 : (mA.res.toState s).getReg .x22 = BitVec.ofNat 64 (2 ^ d) := by
    ev [mA.res, h22]; rw [shr_nat _ (by omega), pow_succ]; simp
  have p1 : (mA.res.toState s).pc = if d = 0 then pcO 215 else pcO 226 := by
    ev [mA.res, h24]
    by_cases h : d = 0
    · subst h; rfl
    · rw [if_neg h, if_pos (by simpa using fun e => h ((ofNat_inj (a := d) (b := 0) (by omega) (by omega)).mp e))]; rfl
  by_cases h : d = 0
  · rw [if_pos h] at p1
    have s2 := blk mB (by decide) p1 trivial
    refine ⟨mB.res.toState (mA.res.toState s), 4, 4, le_rfl, le_rfl, (s1.trans s2).of_eq rfl rfl, ?_, a22, rfl, f1.trans (frR rfl rfl _)⟩
    have h8 : (mA.res.toState s).getReg .x8 = BitVec.ofNat 64 o.r := c.x8
    rw [Result.toState_pc]
    simp only [mB.res, E.eval, CmpOp.eval, h8]
    by_cases h' : o.r = 0
    · rw [h']; simp; rfl
    · have : (BitVec.ofNat 64 o.r == 0#64) = false := by simpa using fun e => h' ((ofNat_inj (a := o.r) (b := 0) (by omega) (by omega)).mp e)
      rw [this, if_pos (show o.r ≠ 0 ∧ d = 0 from ⟨h', h⟩)]; rfl
  · rw [if_neg h] at p1
    exact ⟨mA.res.toState s, 3, 3, le_rfl, by decide, s1, by rw [p1, if_neg (by tauto)], a22, rfl, f1⟩

/-- The right half of the top pair goes out. -/
theorem mC_run {o : Own} (ok : o.Ok) (hr : o.r ≠ 0) {nd : Node} (hpc : s.pc = pcO 216) (c : Ctx o s) (hn : Nd s 0x5c420 nd) :
    ∃ t, Steps signImage s 10 10 t ∧ t.pc = pcO 265 ∧ t.getReg .x5 = BitVec.ofNat 64 0x5c400 ∧ t.getReg .x29 = BitVec.ofNat 64 o.dst ∧
      Nd t (o.dst + 32) nd ∧ Fr cClob [(o.dst + 32, o.dst + 56)] s t := by
  have h0 := ok.d0; have h1 := ok.d1; have h2 := ok.d8; have h3 := ok.F0; have h4 := ok.F1; have h5 := ok.F8
  rw [if_neg hr] at h1
  have hm := store3 (s := s) (t := mC.res.toState s) (a := o.dst + 32) (nd := nd) (fun _ => rfl) (by omega)
    (by ev [c.x2, c.out, bv_ofNat_add]) (by ev [c.x2, c.out, bv_ofNat_add]) (by ev [c.x2, c.out, bv_ofNat_add]) hn.1 hn.2.1 hn.2.2
  refine ⟨mC.res.toState s, blk mC (by decide) hpc ?_, rfl, rfl, ?_, hm.1, SymState.regsPreserved rfl s _, hm.2⟩
  · ev [mC.res, c.x2, c.out, bv_ofNat_add]
    repeat' apply And.intro
    all_goals exact av8 (by omega) (by omega)
  · ev [mC.res, c.x2, c.out, bv_ofNat_add]

theorem qA_run {o : Own} (ok : o.Ok) {d : Nat} (hpc : s.pc = pcO 260) (c : Ctx o s) (hd : d < roundL o.r) (h23 : s.getReg .x23 = BitVec.ofNat 64 (roundL o.r - 1 - d)) :
    ∃ t, Steps signImage s 2 2 t ∧ t.pc = (if d = 0 then pcO 262 else pcO 144) ∧ t.getReg .x23 = BitVec.ofNat 64 (roundL o.r - d) ∧ Fr [.x23] [] s t := by
  have h2 := (shape o.r ok.r).1
  have e : roundL o.r - 1 - d + 1 = roundL o.r - d := by omega
  refine ⟨qA.res.toState s, blk qA (by decide) hpc trivial, ?_, by ev [qA.res, h23, bv_ofNat_add, e], frR rfl rfl _⟩
  ev [qA.res, h23, c.x21, bv_ofNat_add, e, ult_nat (show roundL o.r - d < 2 ^ 64 by omega) (show roundL o.r < 2 ^ 64 by omega), decide_eq_true_eq]
  by_cases h : d = 0
  · rw [if_pos h, if_neg (by omega)]
  · rw [if_neg h, if_pos (by omega)]

theorem oA_run {o : Own} (ok : o.Ok) (hpc : s.pc = pcO 262) (c : Ctx o s) :
    ∃ t, Steps signImage s 3 3 t ∧ t.pc = pcO 265 ∧ t.getReg .x5 = BitVec.ofNat 64 0x5c200 ∧ t.getReg .x29 = BitVec.ofNat 64 o.dst ∧ Fr cClob [] s t := by
  have h3 := ok.F0; have h4 := ok.F1; have h5 := ok.F8
  refine ⟨oA.res.toState s, blk oA (by decide) hpc ?_, rfl, rfl, ?_, frR rfl rfl _⟩
  · ev [oA.res, c.x2, bv_ofNat_add]; exact av8 (by omega) (by omega)
  · ev [oA.res, c.x2, bv_ofNat_add, c.out]

/-! ### The climb -/

/-- Cost of `d` levels. -/
def climbK (r : Nat) : Nat → Nat
  | 0 => 0
  | d + 1 => 10 + (2 ^ (d + 1) * (105 + 21 * cap r d) + (4 + (2 ^ d * (68 + if r = 0 ∧ d = 0 then 25 else 0) + (12 + climbK r d))))
def climbB (r : Nat) : Nat → Nat
  | 0 => 0
  | d + 1 => 2 ^ (d + 1) * cap r d + (2 ^ d * (1 + if r = 0 ∧ d = 0 then 1 else 0) + climbB r d)

/-- What `d` levels may write. -/
def climbW (o : Own) (d : Nat) : List (Nat × Nat) :=
  [hbR, (0x5c200, 0x5c600), (o.F + 120, o.F + 144), if o.act then (o.slot 0, o.slot 0 + 32 * d) else hbR, if o.r = 0 then hbR else (o.dst + 32, o.dst + 56)]

/-- State before the last copy. -/
structure TopAt (o : Own) (s t : MachineState) (d : Nat) (x : List Node × List Node) : Prop where
  pc : t.pc = pcO 265
  fr : Fr cClob (climbW o d) s t
  x29 : t.getReg .x29 = BitVec.ofNat 64 o.dst
  left : ∃ p, (p = 0x5c200 ∨ p = 0x5c400) ∧ t.getReg .x5 = BitVec.ofNat 64 p ∧ Nd t p (x.1.getD 0 0)
  right : o.r ≠ 0 → Nd t (o.dst + 32) (x.1.getD 1 0)
  len : x.2.length = d
  eds : o.act → ∀ e < d, Nd t (o.slot e) (x.2.getD e 0)

theorem slot_eq (o : Own) (d : Nat) : o.slot d = o.slot 0 + 32 * d := by unfold Own.slot slotA; omega

/-- The list of chain ends is the list of first components. -/
theorem getD_fst (ch : List (Node × Node)) (j : Nat) : (ch.map Prod.fst).getD j 0 = (ch.getD j 0).1 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases ch[j]? <;> rfl

theorem subW1 (o : Own) (d : Nat) : Sub (endR :: edR o d) (climbW o (d + 1)) := by
  intro r hr
  simp only [edR, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact ⟨(0x5c200, 0x5c600), by simp [climbW], by simp, by simp⟩
  · exact ⟨hbR, by simp [climbW], le_rfl, le_rfl⟩
  · exact ⟨(o.F + 120, o.F + 144), by simp [climbW], le_rfl, le_rfl⟩
  · have := slot_eq o d
    cases h : o.act
    · exact ⟨hbR, by simp [climbW], le_rfl, le_rfl⟩
    · exact ⟨(o.slot 0, o.slot 0 + 32 * (d + 1)), by simp [climbW, h], by simp only [if_true]; omega, by simp only [if_true]; omega⟩

theorem subW2 (o : Own) (d : Nat) : Sub (climbW o d) (climbW o (d + 1)) := by
  intro r hr
  simp only [climbW, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact ⟨hbR, by simp [climbW], le_rfl, le_rfl⟩
  · exact ⟨_, by simp [climbW], le_rfl, le_rfl⟩
  · exact ⟨(o.F + 120, o.F + 144), by simp [climbW], le_rfl, le_rfl⟩
  · cases h : o.act
    · exact ⟨hbR, by simp [climbW], le_rfl, le_rfl⟩
    · exact ⟨(o.slot 0, o.slot 0 + 32 * (d + 1)), by simp [climbW, h], by simp, by simp only [if_true]; omega⟩
  · exact ⟨_, by simp only [climbW, List.mem_cons]; simp, le_rfl, le_rfl⟩

/-- The edge of level `d` stays while the levels below run. -/
theorem slot_out {o : Own} (ok : o.Ok) {d : Nat} (hd : d < roundL o.r) : ∀ r ∈ climbW o d, o.slot d + 24 ≤ r.1 ∨ r.2 ≤ o.slot d := by
  have h1 := ok.slot_le hd; have h2 := slot_eq o d; have h3 := ok.F0; have h4 := ok.d0
  intro r hr
  simp only [climbW, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · right; simp only; omega
  · left; simp only; omega
  · left; simp only; omega
  · right; split <;> simp only <;> omega
  · split
    · right; simp only; omega
    · left; simp only; omega

theorem climb_step {o : Own} (ok : o.Ok) (d : Nat)
    (ih : ∀ e, d = e + 1 → ∀ (cur : List Node) (s : MachineState), s.pc = pcO 144 → Ctx o s →
      s.getReg .x22 = BitVec.ofNat 64 (2 ^ d) → s.getReg .x23 = BitVec.ofNat 64 (roundL o.r - d) → (Arr s 0x5c200 (2 ^ d) fun j => cur.getD j 0) →
      Run s (ftsClimbM o.pos o.r o.ow o.lf o.ds d cur) (climbK o.r d) (climbB o.r d) fun t x => TopAt o s t d x)
    (cur : List Node) (hd : d < roundL o.r) (hpc : s.pc = pcO 144) (c : Ctx o s)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 (2 ^ (d + 1))) (h23 : s.getReg .x23 = BitVec.ofNat 64 (roundL o.r - 1 - d)) (hcur : Arr s 0x5c200 (2 ^ (d + 1)) fun j => cur.getD j 0) :
    Run s (ftsClimbM o.pos o.r o.ow o.lf o.ds (d + 1) cur) (climbK o.r (d + 1)) (climbB o.r (d + 1)) fun t x => TopAt o s t (d + 1) x := by
  have hsm := ok.slot_le hd; have hF0 := ok.F0; have hF1 := ok.F1; have hd0 := ok.d0; have hd1 := ok.d1
  have hL := (shape o.r ok.r).1
  have hs16 : 2 ^ (d + 1) ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) (by omega)
  have h2d : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ]; omega
  have hW1 := subW1 o d
  have hW0 : Sub [] (climbW o (d + 1)) := by simp [Sub]
  have hW3 : Sub [hbR, (0x5c200, 0x5c400)] (climbW o (d + 1)) := by simp [Sub, climbW]
  have hcw : Sub (endR :: edR o d) (cWr o) := by
    intro r hr
    simp only [edR, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨(0x5c200, 0x5c600), by simp [cWr], by simp, by simp⟩
    · exact ⟨hbR, by simp [cWr], le_rfl, le_rfl⟩
    · exact ⟨(o.F + 120, o.F + 144), by simp [cWr], le_rfl, le_rfl⟩
    · split
      · exact ⟨(0x2000, 0x2600), by simp [cWr], by simp only; omega, by simp only; omega⟩
      · exact ⟨hbR, by simp [cWr], le_rfl, le_rfl⟩
  obtain ⟨t1, k1, c1, hk1, hc1, s1, p1, a24, a25, a26, a27, f1⟩ := level_start ok hpc c hd h23
  have C1 : Ctx o t1 := c.frame ok f1 (by decide) (by simp [Sub])
  rw [ftsClimbM]
  refine (Run.steps s1 hk1 (Run.bind (chains_run ok p1 C1 hd ((f1.1 _ (by decide)).trans h22) a24 a25 a26 a27 (hcur.frame f1.2 (by omega) (by simp)))
    (K' := 4 + (2 ^ d * (68 + if o.r = 0 ∧ d = 0 then 25 else 0) + (12 + climbK o.r d))) (B' := 2 ^ d * (1 + if o.r = 0 ∧ d = 0 then 1 else 0) + climbB o.r d) fun t2 ch h2 => ?_)).mono (by rw [climbK]; omega) le_rfl fun _ _ h => h
  obtain ⟨_, p2, f2, e2, ed2⟩ := h2
  have C2 : Ctx o t2 := C1.frame ok f2 (by decide) hcw
  obtain ⟨t3, k3, c3, hk3, hc3, s3, p3, b22, b27, f3⟩ := mid_run ok p2 C2 hd (by rw [f2.1 _ (by decide), f1.1 _ (by decide)]; exact h22) ((f2.1 _ (by decide)).trans a24)
  have C3 : Ctx o t3 := C2.frame ok f3 (by decide) (by simp [Sub])
  have F3 : Fr cClob (climbW o (d + 1)) s t3 := ((f1.weaken (by decide) hW0).trans (f2.weaken (by decide) hW1)).trans (f3.weaken (by decide) hW0)
  have ed3 : o.act → Nd t3 (o.slot d) (ch.getD (o.sib d) 0).2 := fun h => (ed2 h).frame f3.2 (by omega) (by simp)
  have e3 : Arr t3 0x5c400 (2 ^ (d + 1)) fun j => (ch.map Prod.fst).getD j 0 := fun j hj => by
    simp only [getD_fst]; exact (e2.frame f3.2 (by omega) (by simp)) j hj
  refine (Run.steps s3 hk3 ?_).mono (K := c3 + (2 ^ d * (68 + if o.r = 0 ∧ d = 0 then 25 else 0) + (12 + climbK o.r d))) (by omega) le_rfl fun _ _ h => h
  by_cases htop : o.r ≠ 0 ∧ d = 0
  · -- two chain ends
    rw [if_pos htop] at p3
    obtain ⟨hr, rfl⟩ := htop
    rw [if_neg hr] at hd1
    obtain ⟨t4, s4, p4, a5, a29, n4, f4⟩ := mC_run ok hr p3 C3 (e3 1 (by decide))
    rw [if_pos ⟨hr, rfl⟩]
    simp only [pure_bind, ftsClimbM, List.nil_append]
    refine (Run.steps s4 le_rfl (Run.ret ⟨p4, F3.trans (f4.weaken (fun _ h => h) ?_), a29, ⟨0x5c400, Or.inr rfl, a5, ?_⟩, fun _ => n4, rfl, fun ha e he => ?_⟩)).mono
      (by omega) (Nat.zero_le _) fun _ _ h => h
    · simp only [Sub, List.mem_singleton, forall_eq]; exact ⟨(o.dst + 32, o.dst + 56), by simp [climbW, hr], le_rfl, le_rfl⟩
    · exact (e3 0 (by decide)).frame f4.2 (by omega) (by simp; omega)
    · obtain rfl : e = 0 := by omega
      exact (ed3 ha).frame f4.2 (by omega) (by simp; omega)
  · -- parents
    rw [if_neg htop] at p3
    rw [if_neg htop]
    refine Run.bind (nodes_run ok p3 C3 hd b22 (by rw [f3.1 _ (by decide), f2.1 _ (by decide)]; exact a24) b27 e3) fun t4 nxt h4 => ?_
    obtain ⟨_, p4, f4, e4⟩ := h4
    have C4 : Ctx o t4 := C3.frame ok f4 (by decide) (by simp [Sub, cWr])
    obtain ⟨t5, s5, p5, a23, f5⟩ := qA_run ok p4 C4 hd (by rw [f4.1 _ (by decide), f3.1 _ (by decide), f2.1 _ (by decide), f1.1 _ (by decide)]; exact h23)
    have C5 : Ctx o t5 := C4.frame ok f5 (by decide) (by simp [Sub])
    have F5 : Fr cClob (climbW o (d + 1)) s t5 := (F3.trans (f4.weaken (by decide) hW3)).trans (f5.weaken (by decide) hW0)
    have ed5 : o.act → Nd t5 (o.slot d) (ch.getD (o.sib d) 0).2 := fun h => ((ed3 h).frame f4.2 (by omega) (by simp; omega)).frame f5.2 (by omega) (by simp)
    have e5 := e4.frame f5.2 (by omega) (by simp)
    rcases Nat.eq_zero_or_pos d with rfl | hpos
    · -- root of round 0
      rw [if_pos rfl] at p5
      have hr : o.r = 0 := by by_contra h; exact htop ⟨h, rfl⟩
      obtain ⟨t6, s6, p6, a5, a29, f6⟩ := oA_run ok p5 C5
      simp only [pure_bind, ftsClimbM, List.nil_append]
      refine (Run.steps s5 le_rfl (Run.steps s6 le_rfl (Run.ret ⟨p6, F5.trans (f6.weaken (fun _ h => h) hW0), a29, ⟨0x5c200, Or.inl rfl, a5, ?_⟩, fun h => absurd hr h, rfl,
        fun ha e he => ?_⟩))).mono (by omega) (Nat.zero_le _) fun _ _ h => h
      · exact (e5 0 (by decide)).frame f6.2 (by omega) (by simp)
      · obtain rfl : e = 0 := by omega
        exact (ed5 ha).frame f6.2 (by omega) (by simp)
    · rw [if_neg (by omega)] at p5
      refine (Run.steps s5 le_rfl (Run.bind (ih (d - 1) (by omega) nxt t5 p5 C5 (by rw [f5.1 _ (by decide), f4.1 _ (by decide)]; exact b22) a23 e5) (K' := 0) (B' := 0)
        fun t6 x h6 => Run.ret ?_)).mono (by omega) le_rfl fun _ _ h => h
      refine ⟨h6.pc, F5.trans (h6.fr.weaken (fun _ h => h) (subW2 o d)), h6.x29, h6.left, h6.right, by simp [h6.len], fun ha e he => ?_⟩
      simp only [getD_push, h6.len]
      rcases (show e < d ∨ e = d by omega) with h | rfl
      · rw [if_pos h]; exact h6.eds ha e h
      · rw [if_neg (by omega), if_pos rfl]
        exact (ed5 ha).frame h6.fr.2 (by omega) (slot_out ok hd)

theorem climb_run {o : Own} (ok : o.Ok) : ∀ (d : Nat) (cur : List Node) (s : MachineState), d < roundL o.r → s.pc = pcO 144 → Ctx o s →
    s.getReg .x22 = BitVec.ofNat 64 (2 ^ (d + 1)) → s.getReg .x23 = BitVec.ofNat 64 (roundL o.r - 1 - d) → (Arr s 0x5c200 (2 ^ (d + 1)) fun j => cur.getD j 0) →
    Run s (ftsClimbM o.pos o.r o.ow o.lf o.ds (d + 1) cur) (climbK o.r (d + 1)) (climbB o.r (d + 1)) fun t x => TopAt o s t (d + 1) x
  | 0, cur, _, hd, hpc, c, h22, h23, hcur => climb_step ok 0 (fun e he => by omega) cur hd hpc c h22 h23 hcur
  | d + 1, cur, _, hd, hpc, c, h22, h23, hcur => climb_step ok (d + 1) (fun e he cur s hpc c h22 h23 hcur => by
      refine climb_run ok d cur s (by omega) hpc c h22 ?_ hcur
      rw [h23]; congr 1; omega) cur hd hpc c h22 h23 hcur

end ShrincsGolfCandidate.S2795.Machine.FtsOwn
