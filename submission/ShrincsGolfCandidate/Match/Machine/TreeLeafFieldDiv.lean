-- Modified 2026-12-18 by Kasimir for the paired HT0 signer.
-- Modified 2026-12-16 by ty-perbole. Share the signer's coefficient loop.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
-- Prove the new table cursor, frame and exact live record bounds. Use the shortened NTT section size.
import ShrincsGolfCandidate.Match.Machine.TreeLeafFieldPoly
set_option debug.skipKernelTC true

/-! # Lane F, part 2: the long division loops of `coefs` -/

namespace ShrincsGolfCandidate.S2769.Machine.FieldRun

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

/-! ### Arithmetic -/

/-- One limb as two half limbs. -/
theorem half_math (r w : Nat) : (r * 2 ^ 64 + w) % legacyFieldModulus = ((r * 2 ^ 32 + w / 2 ^ 32) % legacyFieldModulus * 2 ^ 32 + w % 2 ^ 32) % legacyFieldModulus ∧
    (r * 2 ^ 64 + w) / legacyFieldModulus = (r * 2 ^ 32 + w / 2 ^ 32) / legacyFieldModulus * 2 ^ 32 + ((r * 2 ^ 32 + w / 2 ^ 32) % legacyFieldModulus * 2 ^ 32 + w % 2 ^ 32) / legacyFieldModulus := by
  have hP : 0 < legacyFieldModulus := by norm_num [legacyFieldModulus]
  have e : r * 2 ^ 64 + w = (r * 2 ^ 32 + w / 2 ^ 32) % legacyFieldModulus * 2 ^ 32 + w % 2 ^ 32 + legacyFieldModulus * ((r * 2 ^ 32 + w / 2 ^ 32) / legacyFieldModulus * 2 ^ 32) := by
    have h1 := Nat.div_add_mod (r * 2 ^ 32 + w / 2 ^ 32) legacyFieldModulus
    have h2 := Nat.div_add_mod w (2 ^ 32)
    generalize (r * 2 ^ 32 + w / 2 ^ 32) / legacyFieldModulus = a at *
    generalize (r * 2 ^ 32 + w / 2 ^ 32) % legacyFieldModulus = c at *
    rw [← Nat.mul_assoc]
    generalize legacyFieldModulus * a = d at *
    omega
  constructor
  · conv_lhs => rw [e, Nat.add_mul_mod_self_left]
  · conv_lhs => rw [e, Nat.add_mul_div_left _ _ hP, Nat.add_comm]

theorem half_lt {r c : Nat} (hr : r < legacyFieldModulus) (hc : c < 2 ^ 32) : (r * 2 ^ 32 + c) / legacyFieldModulus < 2 ^ 32 :=
  Nat.div_lt_of_lt_mul (by simp only [legacyFieldModulus] at *; omega)

/-- One limb of a long division of `Y` by `legacyFieldModulus`. -/
theorem limb_math (Y : Nat) : (Y / 2 ^ 64 % legacyFieldModulus * 2 ^ 64 + Y % 2 ^ 64) % legacyFieldModulus = Y % legacyFieldModulus ∧
    BitVec.ofNat 64 ((Y / 2 ^ 64 % legacyFieldModulus * 2 ^ 64 + Y % 2 ^ 64) / legacyFieldModulus) = BitVec.ofNat 64 (Y / legacyFieldModulus) := by
  have hP : 0 < legacyFieldModulus := by norm_num [legacyFieldModulus]
  have e : Y = Y / 2 ^ 64 % legacyFieldModulus * 2 ^ 64 + Y % 2 ^ 64 + legacyFieldModulus * (Y / 2 ^ 64 / legacyFieldModulus * 2 ^ 64) := by
    have h1 := Nat.div_add_mod (Y / 2 ^ 64) legacyFieldModulus
    generalize Y / 2 ^ 64 / legacyFieldModulus = a at *
    generalize Y / 2 ^ 64 % legacyFieldModulus = c at *
    rw [← Nat.mul_assoc]
    generalize legacyFieldModulus * a = d at *
    omega
  constructor
  · conv_rhs => rw [e, Nat.add_mul_mod_self_left]
  · conv_rhs => rw [e, Nat.add_mul_div_left _ _ hP]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.add_mul_mod_self_right]

/-! ### One limb -/

private def cfL1 : List (BitVec 32) := (CODE_coefs.drop 54).take 2
private def cfL2 : List (BitVec 32) := (CODE_coefs.drop 57).take 3
private def cfL3 : List (BitVec 32) := (CODE_coefs.drop 61).take 4
shrincs_block cfSymL1 := symRun {} cfL1 0x1000#64 30
shrincs_block cfSymL2 := symRun {} cfL2 0x1000#64 30
shrincs_block cfSymL3 := symRun {} cfL3 0x1000#64 30
private theorem cfInd1 : allPcIndep cfL1 = true := rfl
private theorem cfInd2 : allPcIndep cfL2 = true := rfl
private theorem cfInd3 : allPcIndep cfL3 = true := rfl

/-- Registers changed by one limb. -/
def limbClob : List Reg := [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x14, .x17, .x21, .x22, .x23, .x28, .x29, .x30, .x31]

theorem or32 (A B : Nat) (a1 : A < 2 ^ 32) (a2 : B < 2 ^ 32) : BitVec.ofNat 64 A <<< 32 ||| BitVec.ofNat 64 B = BitVec.ofNat 64 (A * 2 ^ 32 + B) := by
  have h1 := nat_lor_eq_add_of_shift (b := A) a2
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, bv_shl_ofNat_toNat A 32 (by decide) (by omega), wof, wof, Nat.mod_eq_of_lt (by omega : B < _), Nat.mod_eq_of_lt (by omega), Nat.add_comm, ← h1,
    Nat.shiftLeft_eq, Nat.or_comm]

theorem small_regs {s : MachineState} {a b c : Reg} {x : Nat} (hx : x < 2 ^ 32) (ha : s.getReg a = BitVec.ofNat 64 x) (hb : s.getReg b = 0#64)
    (hc : s.getReg c = 0#64) : NatRegs s a b c x := by
  refine ⟨ha, ?_, ?_⟩
  · rw [hb, Nat.div_eq_of_lt (by omega)]
  · rw [hc, Nat.div_eq_of_lt (by omega)]

theorem small_lt {c : Nat} (h : c < 2 ^ 32) : c < legacyFieldModulus := lt_trans h (by norm_num [legacyFieldModulus])

theorem cf_limb {image : Image} {b p : Word} (hm : CodeAt image b mulmodC) (hc : CodeAt image p CODE_coefs) (hp : p = b + FIELD_coefs)
    (r w j : Nat) (hr : r < legacyFieldModulus) (hw : w < 2 ^ 64) (hj : j < 52) (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 54))
    (h21 : s.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * j)) (h18 : s.getReg .x18 = 0x4000#64) (h13 : s.getReg .x13 = BitVec.ofNat 64 (2 ^ 32))
    (h15 : s.getReg .x15 = 0#64) (h16 : s.getReg .x16 = 0#64) (hA : NatRegs s .x10 .x11 .x12 r)
    (hn : s.getMem (BitVec.ofNat 64 (0x4000 + 8 * j)) = BitVec.ofNat 64 w) :
    ∃ t, Steps image s 111 159 t ∧ t.pc = p + BitVec.ofNat 64 (4 * if j = 0 then 65 else 54) ∧ RegsPreserved limbClob s t ∧
      t.getMem (BitVec.ofNat 64 (0x4000 + 8 * j)) = BitVec.ofNat 64 ((r * 2 ^ 64 + w) / legacyFieldModulus) ∧
      (∀ m, m ≠ BitVec.ofNat 64 (0x4000 + 8 * j) → t.getMem m = s.getMem m) ∧ (∀ i, j = i + 1 → t.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * i)) ∧
      NatRegs t .x10 .x11 .x12 ((r * 2 ^ 64 + w) % legacyFieldModulus) := by
  have hAd : accessValid (BitVec.ofNat 64 (0x4000 + 8 * j)) 8 = true := accessValid_of_align8 (by omega) (by simp only [MEMORY_BYTES]; omega)
  have hhi : w / 2 ^ 32 < 2 ^ 32 := by omega
  have hlo : w % 2 ^ 32 < 2 ^ 32 := by omega
  have hP : 0 < legacyFieldModulus := by norm_num [legacyFieldModulus]
  -- high half
  have s1 := symRun_reloc cfSymL1 cfInd1 (CodeAt.sub hc 54 2 (by decide)) s hpc (by
    simp only [Result.obligs, cfSymL1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h21, BitVec.add_zero]; exact hAd)
  generalize hq1 : cfSymL1.res.pc.eval s + (p + BitVec.ofNat 64 (4 * 54) - 0x1000#64) = q1 at *
  have r1 : RegsPreserved [.x14, .x22] s (cfSymL1.res.st.toState s q1) := SymState.regsPreserved rfl s _
  have m1 := SymState.memEq_of_nil (st := cfSymL1.res.st) rfl s q1
  have v1 : (cfSymL1.res.st.toState s q1).getReg .x22 = BitVec.ofNat 64 w ∧ (cfSymL1.res.st.toState s q1).getReg .x14 = BitVec.ofNat 64 (w / 2 ^ 32) := by
    simp only [SymState.toState_getReg, cfSymL1.res, RegFile.get, E.eval, BinOp.eval, h21, hn, true_and]
    exact bv_shr_ofNat_eq w 32 hw
  have p1 : (cfSymL1.res.st.toState s q1).pc = p + BitVec.ofNat 64 (4 * 56) := hq1.symm.trans (bv_reloc_off p _ _ _ (by simp [cfSymL1.res, E.eval]))
  generalize cfSymL1.res.st.toState s q1 = t1 at *
  have hf := (CodeAt.fetch_at hc 56 _ rfl t1 p1).trans (show _ = some (.base (.JAL .x1 _)) from rfl)
  obtain ⟨t2, s2, p2, r2, m2, v2, u2⟩ := mmCall hm hf (by rw [p1, hp, BitVec.add_assoc, BitVec.add_assoc]; exact (BitVec.add_zero b))
    (by rw [p1, BitVec.add_assoc]; exact ret_align hc.2.1 57) r (2 ^ 32) (w / 2 ^ 32) hr le_rfl (small_lt hhi) (fun _ => hhi)
    ⟨(r1 _ (by decide)).trans hA.1, (r1 _ (by decide)).trans hA.2.1, (r1 _ (by decide)).trans hA.2.2⟩ ((r1 _ (by decide)).trans h13)
    (small_regs hhi v1.2 ((r1 _ (by decide)).trans h15) ((r1 _ (by decide)).trans h16))
  rw [p1, BitVec.add_assoc] at p2
  -- low half
  have s3 := symRun_reloc cfSymL2 cfInd2 (CodeAt.sub hc 57 3 (by decide)) t2 p2 (by simp [Result.obligs, cfSymL2.res, Oblig.all])
  generalize hq3 : cfSymL2.res.pc.eval t2 + (p + BitVec.ofNat 64 (4 * 57) - 0x1000#64) = q3 at *
  have r3 : RegsPreserved [.x14, .x23] t2 (cfSymL2.res.st.toState t2 q3) := SymState.regsPreserved rfl t2 _
  have m3 := SymState.memEq_of_nil (st := cfSymL2.res.st) rfl t2 q3
  have v3 : (cfSymL2.res.st.toState t2 q3).getReg .x23 = BitVec.ofNat 64 ((r * 2 ^ 32 + w / 2 ^ 32) / legacyFieldModulus) <<< 32 ∧
      (cfSymL2.res.st.toState t2 q3).getReg .x14 = BitVec.ofNat 64 (w % 2 ^ 32) := by
    simp only [SymState.toState_getReg, cfSymL2.res, RegFile.get, E.eval, BinOp.eval, u2, (r2 .x22 (by decide)).trans v1.1]
    refine ⟨rfl, BitVec.eq_of_toNat_eq ((bv_shl_shr_toNat _ 32 (by decide)).trans ?_)⟩
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have p3 : (cfSymL2.res.st.toState t2 q3).pc = p + BitVec.ofNat 64 (4 * 60) := hq3.symm.trans (bv_reloc_off p _ _ _ (by simp [cfSymL2.res, E.eval]))
  generalize cfSymL2.res.st.toState t2 q3 = t3 at *
  have hf := (CodeAt.fetch_at hc 60 _ rfl t3 p3).trans (show _ = some (.base (.JAL .x1 _)) from rfl)
  have r13 : RegsPreserved limbClob s t3 := (r1.trans r2 (c := limbClob) (by decide) (by decide)).trans r3 (fun _ h => h) (by decide)
  obtain ⟨t4, s4, p4, r4, m4, v4, u4⟩ := mmCall hm hf (by rw [p3, hp, BitVec.add_assoc, BitVec.add_assoc]; exact (BitVec.add_zero b))
    (by rw [p3, BitVec.add_assoc]; exact ret_align hc.2.1 61) _ (2 ^ 32) (w % 2 ^ 32) (Nat.mod_lt _ hP) le_rfl (small_lt hlo) (fun _ => hlo)
    ⟨(r3 _ (by decide)).trans v2.1, (r3 _ (by decide)).trans v2.2.1, (r3 _ (by decide)).trans v2.2.2⟩ ((r13 _ (by decide)).trans h13)
    (small_regs hlo v3.2 ((r13 _ (by decide)).trans h15) ((r13 _ (by decide)).trans h16))
  rw [p3, BitVec.add_assoc] at p4
  have r14 : RegsPreserved limbClob s t4 := r13.trans r4 (fun _ h => h) (by decide)
  have e21 : t4.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * j) := by rw [r4 _ (by decide), r3 _ (by decide), r2 _ (by decide), r1 _ (by decide), h21]
  have e18 := (r14 .x18 (by decide)).trans h18
  have e23 := (r4 .x23 (by decide)).trans v3.1
  rw [← (half_math r w).1] at v4
  have hq : BitVec.ofNat 64 ((r * 2 ^ 32 + w / 2 ^ 32) / legacyFieldModulus) <<< 32 ||| BitVec.ofNat 64 (((r * 2 ^ 32 + w / 2 ^ 32) % legacyFieldModulus * 2 ^ 32 + w % 2 ^ 32) / legacyFieldModulus) =
      BitVec.ofNat 64 ((r * 2 ^ 64 + w) / legacyFieldModulus) := by
    rw [(half_math r w).2]; exact or32 _ _ (half_lt hr hhi) (half_lt (Nat.mod_lt _ hP) hlo)
  -- store and branch
  have s5 := symRun_reloc cfSymL3 cfInd3 (CodeAt.sub hc 61 4 (by decide)) t4 p4 (by
    simp only [Result.obligs, cfSymL3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, e21, BitVec.add_zero]; exact hAd)
  have eg : (BitVec.ofNat 64 (0x4000 + 8 * j) + 18446744073709551608#64).toNat = 0x4000 + 8 * j - 8 := by
    simp only [wadd, wof]; omega
  refine ⟨_, ((((s1.trans s2).trans s3).trans s4).trans s5).of_eq rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [SymState.toState_pc, cfSymL3.res, E.eval, BinOp.eval, CmpOp.eval, e21, e18, bv_uge_eq, eg, decide_eq_true_eq]
    rw [show (0x4000#64 : Word).toNat = 0x4000 from rfl]
    by_cases h0 : j = 0
    · rw [if_pos h0, if_neg (by omega)]
      exact bv_reloc_off p _ _ _ (by decide)
    · rw [if_neg h0, if_pos (by omega)]
      exact bv_reloc_off p _ _ _ (by decide)
  · exact r14.trans (SymState.regsPreserved (clob := [.x21, .x23]) rfl t4 _) (fun _ h => h) (by decide)
  · rw [← hq, ← e23, ← u4, ← e21, SymState.toState_getMem]
    simp only [cfSymL3.res, memEval, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero, if_true]
  · intro m hm
    rw [SymState.toState_getMem, memEval_eq_of_ne, m4, m3, m2, m1]
    intro kv hkv
    simp only [cfSymL3.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    subst hkv
    simpa only [Addr.eval, E.eval, e21, BitVec.add_zero] using hm
  · rintro i rfl
    simp only [SymState.toState_getReg, cfSymL3.res, RegFile.get, E.eval, BinOp.eval, e21]
    apply BitVec.eq_of_toNat_eq
    rw [eg, wof]; omega
  · exact v4

/-! ### One digit -/

/-- The low `n` limbs of `X` at `0x4000`. -/
def Lims (s : MachineState) (n X : Nat) : Prop := ∀ j < n, s.getMem (BitVec.ofNat 64 (0x4000 + 8 * j)) = BitVec.ofNat 64 (X / 2 ^ (64 * j))

theorem adr_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun e => h (by
  have := congrArg BitVec.toNat e; rwa [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at this)

/-- The limbs `j, ..., 0` of one digit. -/
theorem cf_limbs {image : Image} {b p : Word} (hm : CodeAt image b mulmodC) (hc : CodeAt image p CODE_coefs) (hp : p = b + FIELD_coefs)
    (n X : Nat) (hn : n ≤ 52) : ∀ j < n, ∀ s : MachineState, s.pc = p + BitVec.ofNat 64 (4 * 54) →
      s.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * j) → s.getReg .x18 = 0x4000#64 → s.getReg .x13 = BitVec.ofNat 64 (2 ^ 32) →
      s.getReg .x15 = 0#64 → s.getReg .x16 = 0#64 → NatRegs s .x10 .x11 .x12 (X / 2 ^ (64 * (j + 1)) % legacyFieldModulus) → Lims s (j + 1) X →
      ∃ t, Steps image s (111 * (j + 1)) (159 * (j + 1)) t ∧ t.pc = p + BitVec.ofNat 64 (4 * 65) ∧ RegsPreserved limbClob s t ∧
        Lims t (j + 1) (X / legacyFieldModulus) ∧ MemEqOutside [(0x4000, 0x4000 + 8 * (j + 1))] s t ∧ NatRegs t .x10 .x11 .x12 (X % legacyFieldModulus) := by
  have hP : 0 < legacyFieldModulus := by norm_num [legacyFieldModulus]
  -- one turn, with its meaning for `X`
  have key : ∀ j < n, ∀ s : MachineState, s.pc = p + BitVec.ofNat 64 (4 * 54) →
      s.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * j) → s.getReg .x18 = 0x4000#64 → s.getReg .x13 = BitVec.ofNat 64 (2 ^ 32) →
      s.getReg .x15 = 0#64 → s.getReg .x16 = 0#64 → NatRegs s .x10 .x11 .x12 (X / 2 ^ (64 * (j + 1)) % legacyFieldModulus) → Lims s (j + 1) X →
      ∃ t, Steps image s 111 159 t ∧ t.pc = p + BitVec.ofNat 64 (4 * if j = 0 then 65 else 54) ∧ RegsPreserved limbClob s t ∧
        t.getMem (BitVec.ofNat 64 (0x4000 + 8 * j)) = BitVec.ofNat 64 (X / legacyFieldModulus / 2 ^ (64 * j)) ∧
        (∀ m, m ≠ BitVec.ofNat 64 (0x4000 + 8 * j) → t.getMem m = s.getMem m) ∧ (∀ i, j = i + 1 → t.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * i)) ∧
        NatRegs t .x10 .x11 .x12 (X / 2 ^ (64 * j) % legacyFieldModulus) := by
    intro j hj s hpc h21 h18 h13 h15 h16 hA hL
    have hY : X / 2 ^ (64 * (j + 1)) = X / 2 ^ (64 * j) / 2 ^ 64 := by rw [Nat.div_div_eq_div_mul, ← pow_add]; rfl
    have hY2 : X / legacyFieldModulus / 2 ^ (64 * j) = X / 2 ^ (64 * j) / legacyFieldModulus := by rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]
    have hl := hL j (by omega)
    rw [hY] at hA
    rw [hY2]
    generalize X / 2 ^ (64 * j) = Y at *
    have hw : BitVec.ofNat 64 Y = BitVec.ofNat 64 (Y % 2 ^ 64) := BitVec.eq_of_toNat_eq (by simp only [wof]; omega)
    obtain ⟨t, st, pt, rt, l1, l2, e, vt⟩ := cf_limb hm hc hp _ _ j (Nat.mod_lt _ hP) (Nat.mod_lt _ (by decide)) (by omega) s hpc h21 h18 h13 h15 h16 hA (hl.trans hw)
    rw [(limb_math Y).1] at vt
    rw [(limb_math Y).2] at l1
    exact ⟨t, st, pt, rt, l1, l2, e, vt⟩
  intro j
  induction j with
  | zero =>
    intro hj s hpc h21 h18 h13 h15 h16 hA hL
    obtain ⟨t, st, pt, rt, l1, l2, -, vt⟩ := key 0 hj s hpc h21 h18 h13 h15 h16 hA hL
    refine ⟨t, st, pt, rt, fun i hi => ?_, fun m hm => l2 m ?_, by simpa using vt⟩
    · obtain rfl : i = 0 := by omega
      exact l1
    · rintro rfl
      have := hm _ (List.mem_singleton_self _); rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega
  | succ j ih =>
    intro hj s hpc h21 h18 h13 h15 h16 hA hL
    obtain ⟨t, st, pt, rt, l1, l2, e, vt⟩ := key (j + 1) hj s hpc h21 h18 h13 h15 h16 hA hL
    obtain ⟨u, su, pu, ru, lu, mu, vu⟩ := ih (by omega) t pt (e j rfl) ((rt _ (by decide)).trans h18) ((rt _ (by decide)).trans h13)
      ((rt _ (by decide)).trans h15) ((rt _ (by decide)).trans h16) vt
      (fun i hi => by rw [l2 _ (adr_ne (by omega) (by omega) (by omega))]; exact hL i (by omega))
    refine ⟨u, (st.trans su).of_eq (by ring) (by ring), pu, rt.trans ru (fun _ h => h) (fun _ h => h), fun i hi => ?_, fun m hm => ?_, vu⟩
    · by_cases h : i = j + 1
      · subst h
        rw [mu, l1]
        intro r hr; rw [List.mem_singleton.1 hr, bv_ofNat_toNat_of_lt (by omega)]; right; simp only; omega
      · exact lu i (by omega)
    · have h0 := hm _ (List.mem_singleton_self _)
      rw [mu, l2]
      · rintro rfl
        rw [bv_ofNat_toNat_of_lt (by omega)] at h0; simp only at h0; omega
      · intro r hr; rw [List.mem_singleton.1 hr]; simp only at h0 ⊢; omega

private def cfD1 : List (BitVec 32) := (CODE_coefs.drop 46).take 8
private def cfD2 : List (BitVec 32) := (CODE_coefs.drop 65).take 5
shrincs_block cfSymD1 := symRun {} cfD1 0x1000#64 30
shrincs_block cfSymD2 := symRun {} cfD2 0x1000#64 30
private theorem cfIndD1 : allPcIndep cfD1 = true := rfl
private theorem cfIndD2 : allPcIndep cfD2 = true := rfl

/-- Registers changed by the digit loop. -/
def digClob : List Reg := .x19 :: .x13 :: .x15 :: .x16 :: limbClob

/-- One digit. -/
theorem cf_dig {image : Image} {b p : Word} (hm : CodeAt image b mulmodC) (hc : CodeAt image p CODE_coefs) (hp : p = b + FIELD_coefs)
    (n X A N k : Nat) (hn0 : 1 ≤ n) (hn : n ≤ 52) (hA8 : A % 8 = 0) (hA1 : 0x41a0 ≤ A) (hA2 : A + 808 ≤ 0x200000) (hN : N ≤ 25) (hk : k < N)
    (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 46)) (h9 : s.getReg .x9 = BitVec.ofNat 64 (0x4000 + 8 * (n - 1))) (h18 : s.getReg .x18 = 0x4000#64)
    (h19 : s.getReg .x19 = BitVec.ofNat 64 (A + 32 * k)) (h20 : s.getReg .x20 = BitVec.ofNat 64 (A + 32 * N)) (hX : X < 2 ^ (64 * n)) (hL : Lims s n X) :
    ∃ t, Steps image s (111 * n + 13) (159 * n + 13) t ∧ t.pc = p + BitVec.ofNat 64 (4 * if k + 1 = N then 70 else 46) ∧ RegsPreserved digClob s t ∧
      t.getReg .x19 = BitVec.ofNat 64 (A + 32 * (k + 1)) ∧ Lims t n (X / legacyFieldModulus) ∧ NodeAt t (BitVec.ofNat 64 (A + 32 * k)) (BitVec.ofNat 129 (X % legacyFieldModulus)) ∧
      MemEqOutside [(0x4000, 0x41a0), (A + 32 * k, A + 32 * (k + 1))] s t := by
  have hP : 0 < legacyFieldModulus := by norm_num [legacyFieldModulus]
  have s1 := symRun_reloc cfSymD1 cfIndD1 (CodeAt.sub hc 46 8 (by decide)) s hpc (by simp [Result.obligs, cfSymD1.res, Oblig.all])
  generalize hq1 : cfSymD1.res.pc.eval s + (p + BitVec.ofNat 64 (4 * 46) - 0x1000#64) = q1 at *
  have r1 : RegsPreserved digClob s (cfSymD1.res.st.toState s q1) := SymState.regsPreserved rfl s _
  have m1 := SymState.memEq_of_nil (st := cfSymD1.res.st) rfl s q1
  have v1 : (cfSymD1.res.st.toState s q1).getReg .x21 = s.getReg .x9 ∧ (cfSymD1.res.st.toState s q1).getReg .x13 = BitVec.ofNat 64 (2 ^ 32) ∧
      (cfSymD1.res.st.toState s q1).getReg .x15 = 0#64 ∧ (cfSymD1.res.st.toState s q1).getReg .x16 = 0#64 ∧
      NatRegs (cfSymD1.res.st.toState s q1) .x10 .x11 .x12 0 := by
    simp only [NatRegs, SymState.toState_getReg, cfSymD1.res, RegFile.get, E.eval, BinOp.eval, Nat.zero_div, and_self, true_and]
    try decide
  have p1 : (cfSymD1.res.st.toState s q1).pc = p + BitVec.ofNat 64 (4 * 54) := hq1.symm.trans (bv_reloc_off p _ _ _ (by simp [cfSymD1.res, E.eval]))
  have k1 : (cfSymD1.res.st.toState s q1).getReg .x19 = s.getReg .x19 := rfl
  generalize cfSymD1.res.st.toState s q1 = t1 at *
  obtain ⟨t2, s2, p2, r2, l2, m2, v2⟩ := cf_limbs hm hc hp n X hn (n - 1) (by omega) t1 p1 (v1.1.trans h9) ((r1 _ (by decide)).trans h18) v1.2.1 v1.2.2.1 v1.2.2.2.1
    (by rw [Nat.sub_add_cancel hn0, Nat.div_eq_of_lt hX]; exact v1.2.2.2.2) (by rw [Nat.sub_add_cancel hn0]; intro j hj; rw [m1]; exact hL j hj)
  rw [Nat.sub_add_cancel hn0] at s2 l2 m2
  have e19 : t2.getReg .x19 = BitVec.ofNat 64 (A + 32 * k) := by rw [r2 _ (by decide), k1, h19]
  have e20 : t2.getReg .x20 = BitVec.ofNat 64 (A + 32 * N) := by rw [r2 _ (by decide), r1 _ (by decide), h20]
  have s3 := symRun_reloc cfSymD2 cfIndD2 (CodeAt.sub hc 65 5 (by decide)) t2 p2 (by
    simp only [Result.obligs, cfSymD2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, e19]
    have hMB : 0x200000 ≤ MEMORY_BYTES := by decide
    refine ⟨?_, ?_, ?_⟩ <;> lane_acc)
  have eg : BitVec.ofNat 64 (A + 32 * k) + 32#64 = BitVec.ofNat 64 (A + 32 * (k + 1)) := bv_ofNat_add _ 32
  have hmem : ∀ q3 m, (∀ i < 3, m ≠ BitVec.ofNat 64 (A + 32 * k + 8 * i)) → (cfSymD2.res.st.toState t2 q3).getMem m = t2.getMem m := by
    intro q3 m hm
    rw [SymState.toState_getMem, memEval_eq_of_ne]
    intro kv hkv
    simp only [cfSymD2.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;> simp only [Addr.eval, E.eval, e19]
    · have := hm 2 (by omega); rwa [← bv_ofNat_add] at this
    · have := hm 1 (by omega); rwa [← bv_ofNat_add] at this
    · have := hm 0 (by omega); rwa [← bv_ofNat_add] at this
  refine ⟨_, ((s1.trans s2).trans s3).of_eq (by simp only [cfSymD1.res, cfSymD2.res]; omega) (by simp only [cfSymD1.res, cfSymD2.res]; omega), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [SymState.toState_pc, cfSymD2.res, E.eval, BinOp.eval, CmpOp.eval, e19, e20, eg, bv_ult_eq, decide_eq_true_eq]
    rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    by_cases h0 : k + 1 = N
    · rw [if_pos h0, if_neg (by omega)]
      exact bv_reloc_off p _ _ _ (by decide)
    · rw [if_neg h0, if_pos (by omega)]
      exact bv_reloc_off p _ _ _ (by decide)
  · exact (r1.trans r2 (fun _ h => h) (by decide)).trans (SymState.regsPreserved (clob := [.x19]) rfl t2 _) (fun _ h => h) (by decide)
  · simp only [SymState.toState_getReg, cfSymD2.res, RegFile.get, E.eval, BinOp.eval, e19, eg]
  · intro j hj
    rw [hmem _ _ fun i hi => adr_ne (by omega) (by omega) (by omega)]; exact l2 j hj
  · rw [nodeAt_nat (Nat.mod_lt _ hP), ← e19]
    have a0 := read_reg cfSymD2.res.st t2 (cfSymD2.res.pc.eval t2 + (p + BitVec.ofNat 64 (4 * 65) - 0x1000#64)) .x19 0#64 (v := .reg .x10) rfl
    rw [BitVec.add_zero] at a0
    exact ⟨a0.trans v2.1, (read_reg _ t2 _ .x19 _ (v := .reg .x11) rfl).trans v2.2.1, (read_reg _ t2 _ .x19 _ (v := .reg .x12) rfl).trans v2.2.2⟩
  · intro m hm
    have h1 := hm _ (List.mem_cons_self ..)
    have h2 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only at h1 h2
    rw [hmem, m2, m1]
    · intro r hr; rw [List.mem_singleton.1 hr]; simp only; omega
    · rintro i hi rfl
      rw [bv_ofNat_toNat_of_lt (by omega)] at h2; omega

/-! ### All digits -/

theorem coefsOf_length : ∀ n X, (legacyCoefsOf n X).length = n
  | 0, _ => rfl
  | n + 1, X => by rw [legacyCoefsOf, List.length_cons, coefsOf_length n]

theorem coefsOf_getD : ∀ n X i, i < n → (legacyCoefsOf n X).getD i 0 = X / legacyFieldModulus ^ i % legacyFieldModulus
  | n + 1, X, 0, _ => by simp [legacyCoefsOf]
  | n + 1, X, i + 1, h => by
    rw [legacyCoefsOf, List.getD_cons_succ, coefsOf_getD n _ i (by omega), Nat.div_div_eq_div_mul, ← pow_succ']

/-- The digits `k, ..., N - 1`. -/
theorem cf_digs {image : Image} {b p : Word} (hm : CodeAt image b mulmodC) (hc : CodeAt image p CODE_coefs) (hp : p = b + FIELD_coefs)
    (n A N : Nat) (hn0 : 1 ≤ n) (hn : n ≤ 52) (hA8 : A % 8 = 0) (hA1 : 0x41a0 ≤ A) (hA2 : A + 808 ≤ 0x200000) (hN : N ≤ 25) :
    ∀ d k X, k + d + 1 = N → ∀ s : MachineState, s.pc = p + BitVec.ofNat 64 (4 * 46) → s.getReg .x9 = BitVec.ofNat 64 (0x4000 + 8 * (n - 1)) →
      s.getReg .x18 = 0x4000#64 → s.getReg .x19 = BitVec.ofNat 64 (A + 32 * k) → s.getReg .x20 = BitVec.ofNat 64 (A + 32 * N) → X < 2 ^ (64 * n) → Lims s n X →
      ∃ t, Steps image s ((111 * n + 13) * (d + 1)) ((159 * n + 13) * (d + 1)) t ∧ t.pc = p + BitVec.ofNat 64 (4 * 70) ∧ RegsPreserved digClob s t ∧
        (∀ i < d + 1, NodeAt t (BitVec.ofNat 64 (A + 32 * (k + i))) (BitVec.ofNat 129 (X / legacyFieldModulus ^ i % legacyFieldModulus))) ∧
        MemEqOutside [(0x4000, 0x41a0), (A + 32 * k, A + 32 * N)] s t := by
  intro d
  induction d with
  | zero =>
    intro k X hk s hpc h9 h18 h19 h20 hX hL
    obtain ⟨t, st, pt, rt, -, -, nt, mt⟩ := cf_dig hm hc hp n X A N k hn0 hn hA8 hA1 hA2 hN (by omega) s hpc h9 h18 h19 h20 hX hL
    rw [if_pos (by omega)] at pt
    refine ⟨t, st.of_eq (by omega) (by omega), pt, rt, fun i hi => ?_, ?_⟩
    · obtain rfl : i = 0 := by omega
      simpa using nt
    · rw [show N = k + 1 by omega]; exact mt
  | succ d ih =>
    intro k X hk s hpc h9 h18 h19 h20 hX hL
    obtain ⟨t, st, pt, rt, et, lt, nt, mt⟩ := cf_dig hm hc hp n X A N k hn0 hn hA8 hA1 hA2 hN (by omega) s hpc h9 h18 h19 h20 hX hL
    rw [if_neg (by omega)] at pt
    obtain ⟨u, su, pu, ru, nu, mu⟩ := ih (k + 1) (X / legacyFieldModulus) (by omega) t pt ((rt _ (by decide)).trans h9) ((rt _ (by decide)).trans h18) et
      ((rt _ (by decide)).trans h20) (lt_of_le_of_lt (Nat.div_le_self _ _) hX) lt
    refine ⟨u, (st.trans su).of_eq (by ring) (by ring), pu, rt.trans ru (fun _ h => h) (fun _ h => h), fun i hi => ?_, fun m hm => ?_⟩
    · cases i with
      | zero =>
        have hf : ∀ j < 3, u.getMem (BitVec.ofNat 64 (A + 32 * k + 8 * j)) = t.getMem (BitVec.ofNat 64 (A + 32 * k + 8 * j)) := fun j hj => mu _ fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rw [bv_ofNat_toNat_of_lt (by omega)]
          rcases hr with rfl | rfl <;> simp only <;> omega
        obtain ⟨n0, n1, n2⟩ := nt
        rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add] at n1
        rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add] at n2
        rw [pow_zero, Nat.div_one]
        refine ⟨(hf 0 (by omega)).trans n0, ?_, ?_⟩
        · rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]; exact (hf 1 (by omega)).trans n1
        · rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add]; exact (hf 2 (by omega)).trans n2
      | succ i =>
        have h := nu i (by omega)
        rw [Nat.div_div_eq_div_mul, ← pow_succ', show k + 1 + i = k + (i + 1) by omega] at h
        exact h
    · have h1 := hm _ (List.mem_cons_self ..)
      have h2 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      simp only at h1 h2
      rw [mu, mt] <;> · intro r hr
                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                        rcases hr with rfl | rfl <;> simp only <;> omega

end ShrincsGolfCandidate.S2769.Machine.FieldRun

namespace ShrincsGolfCandidate.S2769.Machine.TreeField

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers (accessValid_of_align8 bv_and_mask_toNat)

/-- Value of the little-endian 32-bit words in the coefficient conversion scratch. -/
def wordValue : List Nat → Nat
  | [] => 0
  | w :: ws => w + 2 ^ 32 * wordValue ws

/-- A high-to-low schoolbook pass. The returned list is the quotient, in the same
little-endian layout and with the same width as the input. -/
def divWords : List Nat → List Nat × Nat
  | [] => ([], 0)
  | w :: ws =>
    let tail := divWords ws
    let next := divStep (tail.2 * 2 ^ 32 + w)
    (next.1 :: tail.1, next.2)

/-- The arithmetic invariant of the conversion limb loop. -/
theorem divWords_spec (ws : List Nat) (hw : ∀ w ∈ ws, w < 2 ^ 32) :
    (divWords ws).1.length = ws.length ∧
    (∀ q ∈ (divWords ws).1, q < 2 ^ 32) ∧
    wordValue (divWords ws).1 = wordValue ws / modulus ∧
    (divWords ws).2 = wordValue ws % modulus := by
  induction ws with
  | nil =>
    exact ⟨rfl, fun _ h => (List.not_mem_nil h).elim, (Nat.zero_div modulus).symm,
      (Nat.zero_mod modulus).symm⟩
  | cons w ws ih =>
    obtain ⟨hl, hqs, hq, hr⟩ := ih (fun q h => hw q (List.mem_cons_of_mem _ h))
    let v := (divWords ws).2 * 2 ^ 32 + w
    have hr' : (divWords ws).2 < modulus := hr ▸ Nat.mod_lt _ (by decide)
    have hw' := hw w (List.mem_cons_self ..)
    have hv : v < modulus * 2 ^ 32 := by dsimp [v]; omega
    have b := (divStep_word hr' hw').1
    change (divStep v).1 < 2 ^ 32 at b
    rw [divStep_eq hv] at b
    have htail : wordValue ws = (divWords ws).2 + modulus * wordValue (divWords ws).1 := by
      rw [hr, hq]
      exact (Nat.mod_add_div ..).symm
    have eq : wordValue (w :: ws) = (v % modulus) +
        modulus * wordValue (v / modulus :: (divWords ws).1) := by
      simp only [wordValue]
      rw [htail]
      have h := Nat.mod_add_div v modulus
      calc
        w + 2 ^ 32 * ((divWords ws).2 + modulus * wordValue (divWords ws).1) =
            v + modulus * (2 ^ 32 * wordValue (divWords ws).1) := by dsimp [v]; ring
        _ = v % modulus + modulus * (v / modulus + 2 ^ 32 * wordValue (divWords ws).1) := by
          conv_lhs => rw [← h]
          ring
    have uq : wordValue (w :: ws) / modulus = wordValue (v / modulus :: (divWords ws).1) ∧
        wordValue (w :: ws) % modulus = v % modulus :=
      (Nat.div_mod_unique (by decide : 0 < modulus)).2
      ⟨eq.symm,
        Nat.mod_lt _ (by decide : 0 < modulus)⟩
    rw [divWords, show (divWords ws).2 * 2 ^ 32 + w = v from rfl, divStep_eq hv]
    exact ⟨by simp only [List.length_cons, hl], fun q h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact b
      · exact hqs q h, uq.1.symm, uq.2.symm⟩

theorem wordValue_lt (ws : List Nat) (hw : ∀ w ∈ ws, w < 2 ^ 32) :
    wordValue ws < (2 ^ 32) ^ ws.length := by
  induction ws with
  | nil => decide
  | cons w ws ih =>
    have hh := hw w (List.mem_cons_self ..)
    have ht := ih (fun q h => hw q (List.mem_cons_of_mem _ h))
    rw [wordValue, List.length_cons, pow_succ' (2 ^ 32) ws.length]
    exact (show w + 2 ^ 32 * wordValue ws < 2 ^ 32 * (wordValue ws + 1) by omega).trans_le
      (Nat.mul_le_mul_left _ ht)

/-- The next pass may drop four high quotient words. This also covers a
four-word input, whose quotient is zero. -/
theorem divWords_shrink (ws : List Nat) (hw : ∀ w ∈ ws, w < 2 ^ 32) (hlen : 4 ≤ ws.length) :
    wordValue (divWords ws).1 < (2 ^ 32) ^ (ws.length - 4) := by
  rw [(divWords_spec ws hw).2.2.1]
  apply Nat.div_lt_of_lt_mul
  have hb : (2 ^ 32) ^ 4 ≤ modulus := by decide
  have h := wordValue_lt ws hw
  rw [← Nat.sub_add_cancel hlen, pow_add] at h
  exact h.trans_le ((Nat.mul_le_mul_left ((2 ^ 32) ^ (ws.length - 4)) hb).trans_eq (Nat.mul_comm ..))

theorem divWords_shrink_value (ws : List Nat) (hw : ∀ w ∈ ws, w < 2 ^ 32)
    (hlen : 4 ≤ ws.length) :
    wordValue ((divWords ws).1.take (ws.length - 4)) = wordValue ws / modulus := by
  have hq := (divWords_spec ws hw).2.2.1
  have append_words (a b : List Nat) : wordValue (a ++ b) =
      wordValue a + (2 ^ 32) ^ a.length * wordValue b := by
    induction a with
    | nil => simp [wordValue]
    | cons w a ih =>
      rw [List.cons_append, wordValue, ih, wordValue, List.length_cons, pow_succ]
      ring
  let qs := (divWords ws).1
  let k := ws.length - 4
  have eq := append_words (qs.take k) (qs.drop k)
  rw [List.take_append_drop, List.length_take,
    (divWords_spec ws hw).1, Nat.min_eq_left (show k ≤ ws.length from Nat.sub_le ..)] at eq
  have hsmall : wordValue qs < (2 ^ 32) ^ k := divWords_shrink ws hw hlen
  have hz : wordValue (qs.drop k) = 0 := by
    by_contra! h
    have bound := Nat.mul_le_mul_left ((2 ^ 32) ^ k) (show 1 ≤ wordValue (qs.drop k) by omega)
    rw [Nat.mul_one] at bound
    omega
  rw [hz, Nat.mul_zero, Nat.add_zero] at eq
  exact eq.symm.trans hq

/-- The ideal conversion uses repeated division by the same modulus. -/
theorem coefsOf_divWords (n : Nat) (ws : List Nat) (hw : ∀ w ∈ ws, w < 2 ^ 32) :
    ShrincsGolfCandidate.S2769.coefsOf (n + 1) (wordValue ws) =
      (divWords ws).2 :: ShrincsGolfCandidate.S2769.coefsOf n (wordValue (divWords ws).1) := by
  rw [ShrincsGolfCandidate.S2769.coefsOf, (divWords_spec ws hw).2.2.1, (divWords_spec ws hw).2.2.2]
  rfl

theorem conversion_width (l : Fin 4) {i : Nat} (hi : i < coefficients l) :
    4 ≤ 8 * prfCalls l - 4 * i := by
  have h : 4 * coefficients l ≤ 8 * prfCalls l := by fin_cases l <;> decide
  omega

/-- Each conversion pass emits the remainder and shortens the raw quotient by
four 32-bit words. -/
def conversionCoefficients : Nat → List Nat → List Nat
  | 0, _ => []
  | n + 1, ws =>
    let qr := divWords ws
    qr.2 :: conversionCoefficients n (qr.1.take (ws.length - 4))

theorem conversionCoefficients_eq (n : Nat) (ws : List Nat)
    (hw : ∀ w ∈ ws, w < 2 ^ 32) (hlen : 4 * n ≤ ws.length) :
    conversionCoefficients n ws = ShrincsGolfCandidate.S2769.coefsOf n (wordValue ws) := by
  induction n generalizing ws with
  | zero => rfl
  | succ n ih =>
    have hfour : 4 ≤ ws.length := by omega
    have hspec := divWords_spec ws hw
    have htake : (((divWords ws).1).take (ws.length - 4)).length = ws.length - 4 := by
      rw [List.length_take, hspec.1, Nat.min_eq_left (Nat.sub_le ..)]
    rw [conversionCoefficients, coefsOf_divWords n ws hw]
    congr 1
    rw [ih _ (fun w h => hspec.2.1 w (List.mem_of_mem_take h)) (by rw [htake]; omega),
      divWords_shrink_value ws hw hfour, hspec.2.2.1]

/-- The remainder held in the three registers of the conversion loop. -/
def splitValue (lo mid hi : Word) : Nat :=
  lo.toNat + 2 ^ 64 * mid.toNat + 2 ^ 121 * hi.toNat

theorem packedWords_split (lo mid hi : Word) (hm : mid.toNat < 2 ^ 57) :
    packedWords (splitValue lo mid hi) =
      (lo.toNat, (mid ||| hi <<< 57).toNat, (hi >>> 7).toNat) := by
  have hlo := lo.isLt
  have q : splitValue lo mid hi / 2 ^ 64 = mid.toNat + 2 ^ 57 * hi.toNat := by
    unfold splitValue
    omega
  have r : splitValue lo mid hi % 2 ^ 64 = lo.toNat := by
    unfold splitValue
    omega
  unfold packedWords
  rw [r, q, or57' hi mid hm, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have loMid : (mid.toNat + 2 ^ 57 * hi.toNat) % 2 ^ 64 =
      mid.toNat + hi.toNat % 128 * 2 ^ 57 := by omega
  have hiWord : splitValue lo mid hi / 2 ^ 128 = hi.toNat / 2 ^ 7 := by
    rw [← show 2 ^ 64 * 2 ^ 64 = 2 ^ 128 by decide, ← Nat.div_div_eq_div_mul, q]
    omega
  rw [loMid, hiWord]

/-- First six instructions of SFIT's coefficient emit block. -/
def conversionEmitCode : List (BitVec 32) :=
  [0x008b3023#32, 0x03991313#32, 0x0064e4b3#32, 0x009b3423#32, 0x00795913#32, 0x012b3823#32]

shrincs_block conversionEmitBlock := symRun {} conversionEmitCode 0x1000#64 6

theorem conversion_emit {image : Image} {entry : Word} (hc : CodeAt image entry conversionEmitCode)
    (s : MachineState) (hpc : s.pc = entry) {addr : Nat} (ha : addr % 8 = 0)
    (hb : addr + 24 ≤ 0x1000000) (hd : s.getReg .x22 = BitVec.ofNat 64 addr)
    (hm : (s.getReg .x9).toNat < 2 ^ 57) :
    let p := packedWords (splitValue (s.getReg .x8) (s.getReg .x9) (s.getReg .x18))
    ∃ t, Steps image s 6 6 t ∧ t.pc = entry + 24#64 ∧ RegsPreserved [.x6, .x9, .x18] s t ∧
      t.getMem (BitVec.ofNat 64 addr) = BitVec.ofNat 64 p.1 ∧
      t.getMem (BitVec.ofNat 64 (addr + 8)) = BitVec.ofNat 64 p.2.1 ∧
      t.getMem (BitVec.ofNat 64 (addr + 16)) = BitVec.ofNat 64 p.2.2 ∧
      MemEqOutside [(addr, addr + 24)] s t := by
  have access (off : Nat) (hal : off % 8 = 0) (hlt : off ≤ 16) :
      accessValid (s.getReg .x22 + BitVec.ofNat 64 off) 8 = true := by
    rw [hd, bv_ofNat_add]
    exact accessValid_of_align8 (by omega) (by change addr + off + 8 ≤ 0x1000000; omega)
  have h := symRun_reloc conversionEmitBlock rfl hc s hpc (by
    simp only [Result.obligs, conversionEmitBlock.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    exact ⟨access 16 (by decide) (by decide), access 8 (by decide) (by decide), access 0 (by decide) (by decide)⟩)
  let pc := conversionEmitBlock.res.pc.eval s + (entry - 0x1000#64)
  let t := conversionEmitBlock.res.st.toState s pc
  dsimp only
  rw [packedWords_split _ _ _ hm]
  refine ⟨t, h, bv_reloc_eq _ _ _ rfl, SymState.regsPreserved rfl s pc, ?_, ?_, ?_, ?_⟩
  · have hwrite := FieldRun.read_reg conversionEmitBlock.res.st s pc .x22 0#64 (v := .reg .x8) rfl
    simpa only [hd, BitVec.add_zero, E.eval, BitVec.ofNat_toNat, BitVec.setWidth_eq] using hwrite
  · have hwrite := FieldRun.read_reg conversionEmitBlock.res.st s pc .x22 8#64
      (v := .bin .or (.reg .x9) (.bin .sll (.reg .x18) (.c 57#64))) rfl
    simpa only [hd, bv_ofNat_add, E.eval, BinOp.eval, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      show (57#64 : Word).toNat % 64 = 57 from rfl] using hwrite
  · have hwrite := FieldRun.read_reg conversionEmitBlock.res.st s pc .x22 16#64
      (v := .bin .srl (.reg .x18) (.c 7#64)) rfl
    simpa only [hd, bv_ofNat_add, E.eval, BinOp.eval, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      show (7#64 : Word).toNat % 64 = 7 from rfl] using hwrite
  · apply SymState.memEqOutside s pc
    intro kv hk a hh
    have hb' := hh _ (List.mem_cons_self ..)
    have outside (off : Nat) (ho : off ≤ 16) : a ≠ s.getReg .x22 + BitVec.ofNat 64 off := by
      rintro rfl
      rw [hd, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)] at hb'
      simp only at hb'
      omega
    simp only [conversionEmitBlock.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl <;> exact outside _ (by decide)

private theorem shift_or32 (x y : Word) (hy : y.toNat < 2 ^ 32) :
    (x <<< 32 ||| y).toNat = x.toNat % 2 ^ 32 * 2 ^ 32 + y.toNat := by
  have h := nat_lor_eq_add_of_shift (b := x.toNat % 2 ^ 32) hy
  rw [Nat.shiftLeft_eq] at h
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.or_comm, Nat.add_comm _ y.toNat, ← h]
  congr 1
  omega

private def sltuWord (x y : Word) : Word := if x.ult y then 1 else 0
private def addCarry (x y : Word) : Word := sltuWord (x + y) y

private theorem addCarry_spec (x y : Word) :
    (x + y).toNat + 2 ^ 64 * (addCarry x y).toNat = x.toNat + y.toNat ∧
      (addCarry x y).toNat ≤ 1 := by
  have hx := x.isLt
  have hy := y.isLt
  simp only [addCarry, sltuWord, BitVec.ult, BitVec.toNat_add, decide_eq_true_eq]
  split <;> simp only [BitVec.reduceToNat] <;> omega

private theorem addSmall {x y : Word} (h : x.toNat + y.toNat < 2 ^ 64) :
    (x + y).toNat = x.toNat + y.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

private theorem shrNat (x : Word) (n : Nat) :
    (x >>> n).toNat = x.toNat / 2 ^ n := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private def shiftedHigh (mid hi : Word) : Word := hi <<< 32 ||| mid >>> 25
private def shiftedMid (lo mid : Word) : Word := mid <<< 39 >>> 7 ||| lo >>> 32
private def shiftedLow (lo w : Word) : Word := lo <<< 32 ||| w

private theorem conversion_shift (lo mid hi w : Word) (hm : mid.toNat < 2 ^ 57)
    (hh : hi.toNat < 135) (hw : w.toNat < 2 ^ 32) :
    let v := splitValue lo mid hi * 2 ^ 32 + w.toNat
    (shiftedHigh mid hi).toNat = v / 2 ^ 121 ∧
    (shiftedHigh mid hi).toNat < 135 * 2 ^ 32 ∧
    (shiftedMid lo mid).toNat < 2 ^ 57 ∧
    (shiftedLow lo w).toNat + 2 ^ 64 * (shiftedMid lo mid).toNat = v % 2 ^ 121 := by
  have hlo := lo.isLt
  have hmid : (mid <<< 39 >>> 7).toNat = mid.toNat % 2 ^ 25 * 2 ^ 32 := by
    rw [shrNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega
  have hor : (mid <<< 39 >>> 7 ||| lo >>> 32).toNat =
      mid.toNat % 2 ^ 25 * 2 ^ 32 + lo.toNat / 2 ^ 32 := by
    rw [BitVec.toNat_or, hmid, shrNat, Nat.or_comm, ← Nat.shiftLeft_eq,
      nat_lor_eq_add_of_shift (by omega : lo.toNat / 2 ^ 32 < 2 ^ 32),
      Nat.shiftLeft_eq, Nat.add_comm]
  simp only [shiftedHigh, shiftedMid, shiftedLow, splitValue, hor, shift_or32 lo w hw]
  rw [shift_or32 hi (mid >>> 25) (by rw [shrNat]; omega), shrNat]
  omega

private def correctionMask (lo mid hi : Word) : Word :=
  sltuWord (((addCarry lo 2097151#64 + mid) >>> 57) + hi) 135#64 + 0xffffffffffffffff#64

private theorem conversion_correct (q lo mid hi : Word)
    (hq : q.toNat < 2 ^ 32) (hm : mid.toNat ≤ 2 ^ 57) (hh : hi.toNat < 135) :
    let r := splitValue lo mid hi
    let mask := correctionMask lo mid hi
    let k := mask &&& 2097151#64
    let m := mid + addCarry lo k
    (q - mask).toNat = (if r + correction < 135 * 2 ^ 121 then q.toNat else q.toNat + 1) ∧
    splitValue (lo + k) (m <<< 7 >>> 7) (hi + (m >>> 57) - (mask &&& 135#64)) =
      (if r + correction < 135 * 2 ^ 121 then r else r + correction - 135 * 2 ^ 121) := by
  have hlo := lo.isLt
  have hk := addCarry_spec lo 2097151#64
  have e₁ : (mid + addCarry lo 2097151#64).toNat = mid.toNat + (addCarry lo 2097151#64).toNat :=
    addSmall (by omega)
  have e₂ : (((mid + addCarry lo 2097151#64) >>> 57) + hi).toNat =
      (mid.toNat + (addCarry lo 2097151#64).toNat) / 2 ^ 57 + hi.toNat := by
    rw [addSmall, shrNat, e₁]
    rw [shrNat, e₁]
    omega
  have e₃ : (((mid + addCarry lo 2097151#64) >>> 57) + hi).toNat < 135 ↔
      splitValue lo mid hi + correction < 135 * 2 ^ 121 := by
    rw [e₂]
    simp only [splitValue, correction, BitVec.reduceToNat] at hk ⊢
    have hl := (lo + 2097151#64).isLt
    omega
  dsimp only
  have et : (((addCarry lo 2097151#64 + mid) >>> 57) + hi).ult 135#64 =
      decide (splitValue lo mid hi + correction < 135 * 2 ^ 121) := by
    rw [BitVec.add_comm (addCarry lo 2097151#64) mid]
    simp only [BitVec.ult, BitVec.reduceToNat, e₃]
  have ez : addCarry lo 0#64 = 0#64 := by simp [addCarry, sltuWord, BitVec.ult]
  unfold correctionMask
  simp only [sltuWord, et, decide_eq_true_eq]
  split_ifs with h
  · change (q - 0#64).toNat = q.toNat ∧
      splitValue (lo + 0#64) ((mid + addCarry lo 0#64) <<< 7 >>> 7)
        (hi + ((mid + addCarry lo 0#64) >>> 57) - 0#64) = splitValue lo mid hi
    simp only [BitVec.sub_zero, BitVec.add_zero, ez, true_and]
    have hn : (hi + (mid >>> 57)).toNat = hi.toNat + mid.toNat / 2 ^ 57 := by
      rw [addSmall (by rw [shrNat]; omega), shrNat]
    unfold splitValue
    rw [hn, bv_shl_shr_toNat mid 7 (by decide)]
    omega
  · change (q - 0xffffffffffffffff#64).toNat = q.toNat + 1 ∧
      splitValue (lo + 2097151#64) ((mid + addCarry lo 2097151#64) <<< 7 >>> 7)
        (hi + ((mid + addCarry lo 2097151#64) >>> 57) - 135#64) =
          splitValue lo mid hi + correction - 135 * 2 ^ 121
    rw [BitVec.toNat_sub, show (0xffffffffffffffff#64 : Word).toNat = 2 ^ 64 - 1 from rfl]
    constructor
    · omega
    · unfold splitValue at h ⊢
      have ehi : (hi + ((mid + addCarry lo 2097151#64) >>> 57)).toNat =
          (mid.toNat + (addCarry lo 2097151#64).toNat) / 2 ^ 57 + hi.toNat := by
        rw [BitVec.add_comm]
        exact e₂
      rw [BitVec.toNat_sub, ehi, bv_shl_shr_toNat _ 7 (by decide), e₁]
      simp only [correction, BitVec.reduceToNat] at hk h ⊢
      have hl := (lo + 2097151#64).isLt
      omega

private def quotientEstimate (h : Word) : Word := rv64_divu h 135#64
private def highRemainder (h : Word) : Word := rv64_remu h 135#64
private def estimateProduct (q : Word) : Word := q * 2097151#64

private theorem conversion_estimate (lo mid h : Word) (hm : mid.toNat < 2 ^ 57)
    (hh : h.toNat < 135 * 2 ^ 32) :
    let q := quotientEstimate h
    let a := highRemainder h
    let p := estimateProduct q
    let m := mid + addCarry lo p
    q.toNat = h.toNat / 135 ∧ q.toNat < 2 ^ 32 ∧ a.toNat < 135 ∧
    m.toNat ≤ 2 ^ 57 ∧
    splitValue (lo + p) m a = a.toNat * 2 ^ 121 + (lo.toNat + 2 ^ 64 * mid.toNat) +
      q.toNat * correction := by
  dsimp only
  have eq : (quotientEstimate h).toNat = h.toNat / 135 := rv64_divu_toNat _ _ (by decide)
  have ea : (highRemainder h).toNat = h.toNat % 135 := rv64_remu_toNat _ _ (by decide)
  have ep : (estimateProduct (quotientEstimate h)).toNat =
      (quotientEstimate h).toNat * correction := by
    unfold estimateProduct
    rw [BitVec.toNat_mul, Nat.mod_eq_of_lt]
    · rfl
    · simp only [BitVec.reduceToNat]
      omega
  have ec := addCarry_spec lo (estimateProduct (quotientEstimate h))
  have em := addSmall (x := mid) (y := addCarry lo (estimateProduct (quotientEstimate h)))
    (by omega)
  refine ⟨eq, by omega, by omega, by omega, ?_⟩
  unfold splitValue
  rw [em, ← ep]
  omega

private theorem conversion_calc (lo mid hi w : Word) (hm : mid.toNat < 2 ^ 57)
    (hr : splitValue lo mid hi < modulus) (hw : w.toNat < 2 ^ 32) :
    let v := splitValue lo mid hi * 2 ^ 32 + w.toNat
    let h := shiftedHigh mid hi
    let q := quotientEstimate h
    let a := highRemainder h
    let p := estimateProduct q
    let low := shiftedLow lo w + p
    let m := shiftedMid lo mid + addCarry (shiftedLow lo w) p
    let mask := correctionMask low m a
    let k := mask &&& 2097151#64
    let m' := m + addCarry low k
    (q - mask).toNat = v / modulus ∧
    (m' <<< 7 >>> 7).toNat < 2 ^ 57 ∧
    splitValue (low + k) (m' <<< 7 >>> 7) (a + (m' >>> 57) - (mask &&& 135#64)) =
      v % modulus := by
  intro v h q a p low m mask k m'
  have hh : hi.toNat < 135 := by
    unfold splitValue at hr
    simp only [modulus] at hr
    omega
  obtain ⟨eh, hb, hsm, hv⟩ := conversion_shift lo mid hi w hm hh hw
  change h.toNat = v / 2 ^ 121 at eh
  obtain ⟨eq, hq, ha, hm', er⟩ := conversion_estimate _ _ h hsm hb
  change q.toNat = h.toNat / 135 at eq
  change a.toNat < 135 at ha
  change m.toNat ≤ 2 ^ 57 at hm'
  change splitValue low m a = a.toNat * 2 ^ 121 +
    ((shiftedLow lo w).toNat + 2 ^ 64 * (shiftedMid lo mid).toNat) + q.toNat * correction at er
  have ea : a.toNat = h.toNat % 135 := rv64_remu_toNat _ _ (by decide)
  rw [hv, eq, ea, eh] at er
  have huv : v < modulus * 2 ^ 32 := by dsimp [v]; omega
  obtain ⟨eq', er'⟩ := conversion_correct q low m a hq hm' ha
  change (q - mask).toNat = _ at eq'
  change splitValue (low + k) (m' <<< 7 >>> 7) (a + (m' >>> 57) - (mask &&& 135#64)) = _ at er'
  have ed := divStep_eq huv
  rw [divStep] at ed
  rw [er, eq, eh] at eq'
  rw [er] at er'
  refine ⟨eq'.trans ?_, ?_, er'.trans ?_⟩
  · split_ifs at ed ⊢ <;> exact (Prod.mk.inj ed).1
  · rw [bv_shl_shr_toNat m' 7 (by decide)]
    exact Nat.mod_lt _ (by decide)
  · split_ifs at ed ⊢ <;> exact (Prod.mk.inj ed).2

/-- The SFIT loop body, from the cursor decrement through the back edge. -/
def conversionLimbCode : List (BitVec 32) :=
  [0xffc98993#32, 0x0009e503#32, 0x02091313#32, 0x0194d393#32, 0x00736333#32,
   0x039355b3#32, 0x03937933#32, 0x02749493#32, 0x0074d493#32, 0x02045313#32,
   0x0064e4b3#32, 0x02041413#32, 0x00a46433#32, 0x038583b3#32, 0x00740433#32,
   0x00743333#32, 0x006484b3#32, 0x01840333#32, 0x01833333#32, 0x00930333#32,
   0x03935313#32, 0x01230333#32, 0x01933333#32, 0xfff30313#32, 0x406585b3#32,
   0x00b9a023#32, 0x018373b3#32, 0x00740433#32, 0x007433b3#32, 0x007484b3#32,
   0x0394d393#32, 0x00790933#32, 0x08737313#32, 0x40690933#32, 0x00749493#32,
   0x0074d493#32, 0xf74998e3#32]

private def calcCode := (conversionLimbCode.drop 2).take 23
private def reduceCode := (conversionLimbCode.drop 26).take 10
shrincs_block calcBlock := symRun {} calcCode 0x1000#64 23
shrincs_block reduceBlock := symRun {} reduceCode 0x1000#64 10

private theorem calc_values (s : MachineState) (pc : Word)
    (hc : s.getReg .x24 = 2097151#64) (hd : s.getReg .x25 = 135#64) :
    let lo := s.getReg .x8
    let mid := s.getReg .x9
    let hi := s.getReg .x18
    let w := s.getReg .x10
    let h := shiftedHigh mid hi
    let q := quotientEstimate h
    let a := highRemainder h
    let p := estimateProduct q
    let low := shiftedLow lo w + p
    let m := shiftedMid lo mid + addCarry (shiftedLow lo w) p
    let mask := correctionMask low m a
    let t := calcBlock.res.st.toState s pc
    t.getReg .x8 = low ∧ t.getReg .x9 = m ∧ t.getReg .x18 = a ∧
      t.getReg .x6 = mask ∧ t.getReg .x11 = q - mask := by
  intro lo mid hi w h q a p low m mask t
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [t, SymState.toState_getReg, calcBlock.res, RegFile.get, E.eval, BinOp.eval, hc, hd]
  all_goals rfl

private theorem reduce_values (s : MachineState) (pc : Word) (hc : s.getReg .x24 = 2097151#64) :
    let lo := s.getReg .x8
    let mid := s.getReg .x9
    let hi := s.getReg .x18
    let mask := s.getReg .x6
    let k := mask &&& 2097151#64
    let m := mid + addCarry lo k
    let t := reduceBlock.res.st.toState s pc
    t.getReg .x8 = lo + k ∧ t.getReg .x9 = m <<< 7 >>> 7 ∧
      t.getReg .x18 = hi + (m >>> 57) - (mask &&& 135#64) := by
  simp only [SymState.toState_getReg, reduceBlock.res, RegFile.get, E.eval, BinOp.eval, hc]
  repeat first | constructor | rfl

def conversionLimbClob : List Reg := [.x6, .x7, .x8, .x9, .x10, .x11, .x18, .x19]

/-- A checked limb consumes the word immediately before the cursor, updates
that halfword in place, and either branches back or falls through to emit. -/
theorem conversion_limb {image : Image} {entry : Word} (hc : CodeAt image entry conversionLimbCode)
    (s : MachineState) (hpc : s.pc = entry) {base addr : Nat}
    (hal : addr % 4 = 0) (hb : addr + 4 ≤ MEMORY_BYTES)
    (hcur : s.getReg .x19 = BitVec.ofNat 64 (addr + 4))
    (hbase : s.getReg .x20 = BitVec.ofNat 64 base) (hbase' : base ≤ addr)
    (hC : s.getReg .x24 = 2097151#64) (hD : s.getReg .x25 = 135#64)
    (hm : (s.getReg .x9).toNat < 2 ^ 57)
    (hr : splitValue (s.getReg .x8) (s.getReg .x9) (s.getReg .x18) < modulus) :
    let a := BitVec.ofNat 64 addr
    let v := splitValue (s.getReg .x8) (s.getReg .x9) (s.getReg .x18) * 2 ^ 32 +
      (s.getWord32 a).toNat
    ∃ t, Steps image s 37 46 t ∧ t.pc = (if addr = base then entry + 148#64 else entry) ∧
      RegsPreserved conversionLimbClob s t ∧ t.getReg .x19 = a ∧
      (t.getReg .x9).toNat < 2 ^ 57 ∧
      splitValue (t.getReg .x8) (t.getReg .x9) (t.getReg .x18) = v % modulus ∧
      (∀ m, t.getMem m = (s.setWord32 a (BitVec.ofNat 32 (v / modulus))).getMem m) := by
  intro a v
  let u := (s.setReg .x19 a).setPC (entry + 4#64)
  let w := (s.getWord32 a).zeroExtend 64
  let z := (u.setReg .x10 w).setPC (entry + 8#64)
  have hc' : s.getReg .x19 + 0xfffffffffffffffc#64 = a := by
    rw [hcur, show (0xfffffffffffffffc#64 : Word) = -4#64 from rfl, ← BitVec.sub_eq_add_neg]
    apply BitVec.eq_of_toNat_eq
    change ((BitVec.ofNat 64 (addr + 4)) - 4#64).toNat = (BitVec.ofNat 64 addr).toNat
    rw [BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat]
    have h := show MEMORY_BYTES < 2 ^ 64 by decide
    omega
  have ha : a.toNat = addr := bv_ofNat_toNat_of_lt (by
    have h := show MEMORY_BYTES < 2 ^ 64 by decide
    omega)
  have hav : accessValid a 4 = true := accessValid_of_nat a 4 (by rwa [ha]) (by rwa [ha])
  have f₁ : fetch image s = some (.base (.ADDI .x19 .x19 0xffc#12)) := by
    apply (CodeAt.fetch_at hc 0 0xffc98993#32 rfl s (by simpa using hpc)).trans
    rfl
  have f₂ : fetch image u = some (.base (.LWU .x10 .x19 0#12)) := by
    apply (CodeAt.fetch_at hc 1 0x0009e503#32 rfl u rfl).trans
    rfl
  have su : Steps image s 1 1 u := by
    refine Steps.step f₁ ?_ (Steps.refl _)
    change some ((s.setReg .x19 (s.getReg .x19 + 0xfffffffffffffffc#64)).setPC (s.pc + 4#64)) = _
    rw [hc', hpc]
  have uz : Steps image u 1 1 z := by
    refine Steps.step f₂ ?_ (Steps.refl _)
    have h : u.getReg .x19 = a := by
      rw [MachineState.getReg_setPC]
      exact MachineState.getReg_setReg_eq (by decide)
    have hup : u.pc + (4 : Word) = entry + 8#64 := by
      change (entry + 4#64) + 4#64 = _
      exact BitVec.add_assoc entry 4#64 4#64
    simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr,
      show signExtend12 0#12 = (0 : Word) from rfl, h, show a + (0 : Word) = a from BitVec.add_zero a,
      hav, if_true, hup, z, w]
    rfl
  have rz : RegsPreserved [.x10, .x19] s z := by
    exact (setReg_regsPreserved (by decide) s a).trans
      ((setPC_regsPreserved [] _ _).trans ((setReg_regsPreserved (by decide) u w).trans
        (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)) (by simp) (fun _ h => h))
      (fun _ h => h) (fun _ h => h)
  let d := calcBlock.res.st.toState z (entry + 100#64)
  have zd : Steps image z 23 32 d := by
    have h := symRun_reloc calcBlock rfl (CodeAt.sub hc 2 23 (by decide)) z rfl trivial
    have hp : calcBlock.res.pc.eval z + (entry + 8#64 - 0x1000#64) = entry + 100#64 :=
      bv_reloc_off entry 8#64 4188#64 100#64 rfl
    rwa [hp] at h
  have rd : RegsPreserved [.x6, .x7, .x8, .x9, .x11, .x18] z d :=
    SymState.regsPreserved rfl _ _
  have md (x : Word) : d.getMem x = s.getMem x := SymState.memEq_of_nil rfl _ _ _
  have haddr : d.getReg .x19 = a := by
    rw [rd _ (by decide)]
    change (u.setReg .x10 w).getReg .x19 = _
    rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
    exact MachineState.getReg_setReg_eq (s := s) (r := .x19) (v := a) (by decide)
  let e := (d.setWord32 a ((d.getReg .x11).truncate 32)).setPC (entry + 104#64)
  have de : Steps image d 1 1 e := by
    have hf : fetch image d = some (.base (.SW .x19 .x11 0#12)) :=
      (CodeAt.fetch_at hc 25 0x00b9a023#32 rfl d rfl).trans rfl
    refine Steps.step hf ?_ (Steps.refl _)
    have hp : d.pc + (4 : Word) = entry + 104#64 := BitVec.add_assoc entry 100#64 4#64
    simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, e, haddr,
      show signExtend12 0#12 = (0 : Word) from rfl, show a + (0 : Word) = a from BitVec.add_zero a, hav, if_true, hp]
  have re : RegsPreserved [] d e := fun _ _ => rfl
  let g := reduceBlock.res.st.toState e (entry + 144#64)
  have eg : Steps image e 10 10 g := by
    have h := symRun_reloc reduceBlock rfl (CodeAt.sub hc 26 10 (by decide)) e rfl trivial
    have hp : reduceBlock.res.pc.eval e + (entry + 104#64 - 0x1000#64) = entry + 144#64 :=
      bv_reloc_off entry 104#64 4136#64 144#64 rfl
    rwa [hp] at h
  have rg : RegsPreserved [.x6, .x7, .x8, .x9, .x18] e g := SymState.regsPreserved rfl _ _
  have hcur' : g.getReg .x19 = a := (rg _ (by decide)).trans ((re _ (by decide)).trans haddr)
  have hbase'' : g.getReg .x20 = BitVec.ofNat 64 base := by
    rw [rg _ (by decide), re _ (by decide), rd _ (by decide), rz _ (by decide), hbase]
  have hbr : (g.getReg .x19 = g.getReg .x20) ↔ addr = base := by
    have hb' : base < 2 ^ 64 := by
      have h := show MEMORY_BYTES < 2 ^ 64 by decide
      omega
    rw [hcur', hbase'', ← BitVec.toNat_inj, ha, bv_ofNat_toNat_of_lt hb']
  let t := g.setPC (if addr = base then entry + 148#64 else entry)
  have gt : Steps image g 1 1 t := by
    have hf : fetch image g = some (.base (.BNE .x19 .x20 0x1f70#13)) :=
      (CodeAt.fetch_at hc 36 0xf74998e3#32 rfl g rfl).trans rfl
    refine Steps.step hf ?_ (Steps.refl _)
    simp only [ordinaryStep, memoryArgumentsValid, memAccess, if_true, execInstrBr, t, bne_iff_ne, ne_eq, hbr]
    have hgo : g.pc + signExtend13 0x1f70#13 = entry := by
      change (entry + 144#64) + 0xffffffffffffff70#64 = entry
      rw [BitVec.add_assoc]
      exact BitVec.add_zero entry
    have hend : g.pc + (4 : Word) = entry + 148#64 := BitVec.add_assoc entry 144#64 4#64
    by_cases h : addr = base <;> simp only [h, not_true_eq_false, not_false_eq_true,
      if_true, if_false, hend, hgo]
  have hcval := calc_values z (entry + 100#64)
    ((rz _ (by decide)).trans hC) ((rz _ (by decide)).trans hD)
  obtain ⟨dlo, dmid, dhi, dmask, dq⟩ := hcval
  change d.getReg .x8 = _ at dlo
  change d.getReg .x9 = _ at dmid
  change d.getReg .x18 = _ at dhi
  change d.getReg .x6 = _ at dmask
  change (d.getReg .x11) = _ at dq
  obtain ⟨glo, gmid, ghi⟩ := reduce_values e (entry + 144#64)
    ((re _ (by decide)).trans ((rd _ (by decide)).trans ((rz _ (by decide)).trans hC)))
  have wz : z.getReg .x10 = w := by
    rw [MachineState.getReg_setPC]
    exact MachineState.getReg_setReg_eq (by decide)
  have sz (r : Reg) (h : r ∉ [.x10, .x19]) : z.getReg r = s.getReg r := rz r h
  have wnat : w.toNat = (s.getWord32 a).toNat := by
    change ((s.getWord32 a).zeroExtend 64).toNat = _
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt ((s.getWord32 a).isLt.trans (by decide))]
  have math := conversion_calc (s.getReg .x8) (s.getReg .x9) (s.getReg .x18) w hm hr
    (by rw [wnat]; exact (s.getWord32 a).isLt)
  rw [← sz .x8 (by decide), ← sz .x9 (by decide), ← sz .x18 (by decide), ← wz] at math
  obtain ⟨mq, mm, mv⟩ := math
  have q : (d.getReg .x11).toNat = v / modulus := by
    rw [dq, mq, sz .x8 (by decide), sz .x9 (by decide), sz .x18 (by decide), wz, wnat]
  change g.getReg .x8 = _ at glo
  change g.getReg .x9 = _ at gmid
  change g.getReg .x18 = _ at ghi
  have er (r : Reg) : e.getReg r = d.getReg r := re r (by simp)
  have m : (t.getReg .x9).toNat < 2 ^ 57 := by
    change (g.getReg .x9).toNat < _
    simp only [gmid, er, dlo, dmid, dmask]
    exact mm
  have val : splitValue (t.getReg .x8) (t.getReg .x9) (t.getReg .x18) = v % modulus := by
    change splitValue (g.getReg .x8) (g.getReg .x9) (g.getReg .x18) = _
    simp only [glo, gmid, ghi, er, dlo, dmid, dhi, dmask]
    rw [mv, sz .x8 (by decide), sz .x9 (by decide), sz .x18 (by decide), wz, wnat]
  refine ⟨t, su.trans (uz.trans (zd.trans (de.trans (eg.trans gt)))), rfl, ?_, hcur', m, val, ?_⟩
  · have h₁ : RegsPreserved conversionLimbClob s d :=
      rz.trans rd (by intro r; cases r <;> decide) (by intro r; cases r <;> decide)
    have h₂ : RegsPreserved conversionLimbClob d g :=
      re.trans rg (by simp) (by intro r; cases r <;> decide)
    exact h₁.trans h₂ (fun _ h => h) (fun _ h => h)
  · intro x
    have hquot : (d.getReg .x11).truncate 32 = BitVec.ofNat 32 (v / modulus) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, q, BitVec.toNat_ofNat]
    change g.getMem x = _
    rw [SymState.memEq_of_nil (st := reduceBlock.res.st) rfl]
    change (d.setWord32 a ((d.getReg .x11).truncate 32)).getMem x = _
    simp only [MachineState.setWord32, hquot, md]
    by_cases h : x = alignToDword a
    · subst x
      simp only [MachineState.getMem_setMem_eq]
    · simp only [MachineState.getMem_setMem_ne h, md]

private theorem extract_replace32 (w : Word) (v : BitVec 32) {i j : Nat}
    (hi : i < 2) (hj : j < 2) :
    extractWord32 (replaceWord32 w i v) j = if j = i then v else extractWord32 w j := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have hm (n : Nat) : (0xffffffff : Nat).testBit n = decide (n < 32) := by
    rw [show (0xffffffff : Nat) = 2 ^ 32 - 1 from rfl, Nat.testBit_two_pow_sub_one]
  have h₁ : 32 + k < 64 := by omega
  have h₂ : ¬ 32 + k < 32 := by omega
  have h₃ : 32 + k - 32 = k := by omega
  have h₄ : v.getLsbD (32 + k) = false := BitVec.getLsbD_of_ge v _ (by omega)
  interval_cases i <;> interval_cases j <;>
    simp only [extractWord32, replaceWord32, BitVec.truncate_eq_setWidth, BitVec.zeroExtend,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat,
      Nat.zero_mul, Nat.one_mul, if_true, Nat.reduceEqDiff, if_false] <;>
    simp only [Nat.zero_add, Nat.sub_zero, Nat.not_lt_zero,
      hk, h₁, h₂, h₃, h₄, hm, show k < 64 by omega, decide_true, decide_false,
      Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false,
      Bool.not_true, Bool.not_false, Bool.false_or, Bool.or_false]


private theorem getWord32_setWord32 (s : MachineState) (a b : Word) (v : BitVec 32)
    (ha : a.toNat % 4 = 0) (hb : b.toNat % 4 = 0) :
    (s.setWord32 a v).getWord32 b = if b = a then v else s.getWord32 b := by
  unfold MachineState.getWord32 MachineState.setWord32
  by_cases he : alignToDword b = alignToDword a
  · rw [he, MachineState.getMem_setMem_eq, extract_replace32 _ _ (by have := byteOffset_lt_8 a; omega)
      (by have := byteOffset_lt_8 b; omega)]
    have hi : byteOffset b / 4 = byteOffset a / 4 ↔ b = a := by
      constructor
      · intro hh
        have h₁ := alignToDword_add_byteOffset a
        have h₂ := alignToDword_add_byteOffset b
        rw [he] at h₂
        have h₃ : byteOffset a % 4 = 0 := by rw [byteOffset_eq]; omega
        have h₄ : byteOffset b % 4 = 0 := by rw [byteOffset_eq]; omega
        exact BitVec.eq_of_toNat_eq (by omega)
      · rintro rfl
        rfl
    simp only [hi]
  · have hn : b ≠ a := fun e => he (congrArg alignToDword e)
    rw [MachineState.getMem_setMem_ne he, if_neg hn]

private def rawWordAddress (i : Nat) : Word := BitVec.ofNat 64 (rawBase + 4 * i)

def conversionWord (s : MachineState) (i : Nat) : Nat := (s.getWord32 (rawWordAddress i)).toNat

/-- The portion of the little-endian division input beginning at word index i. -/
def ConversionWords (s : MachineState) (i : Nat) (ws : List Nat) : Prop :=
  ∀ j, j < ws.length → conversionWord s (i + j) = ws.getD j 0

private abbrev rawWordCapacity : Nat := (coefBase - rawBase) / 4

private theorem rawWordAddress_toNat {i : Nat} (hi : i < rawWordCapacity) :
    (rawWordAddress i).toNat = rawBase + 4 * i :=
  bv_ofNat_toNat_of_lt (by simp only [rawWordCapacity, rawBase, coefBase] at hi ⊢; omega)

private theorem conversionWord_set (s t : MachineState) {i : Nat} (hi : i < rawWordCapacity)
    (q : Nat) (hq : q < 2 ^ 32)
    (hmem : ∀ a : Word, t.getMem a = (s.setWord32 (rawWordAddress i) (BitVec.ofNat 32 q)).getMem a)
    (j : Nat) (hj : j < rawWordCapacity) :
    conversionWord t j = if j = i then q else conversionWord s j := by
  unfold conversionWord
  conv_lhs => unfold MachineState.getWord32; rw [hmem]
  change ((s.setWord32 (rawWordAddress i) (BitVec.ofNat 32 q)).getWord32 (rawWordAddress j)).toNat = _
  have ea := rawWordAddress_toNat hi
  have eb := rawWordAddress_toNat hj
  rw [getWord32_setWord32 _ _ _ _ (by rw [ea]; simp only [rawBase]; omega)
      (by rw [eb]; simp only [rawBase]; omega)]
  have he : rawWordAddress j = rawWordAddress i ↔ j = i := by
    rw [← BitVec.toNat_inj, ea, eb]
    omega
  by_cases h : j = i <;> simp only [he, h, if_true, if_false, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq]

private theorem conversionWord_frame (s t : MachineState) {i : Nat} (hi : i < rawWordCapacity)
    (v : BitVec 32) (hmem : ∀ a : Word, t.getMem a = (s.setWord32 (rawWordAddress i) v).getMem a) :
    MemEqOutside [(rawBase, coefBase)] s t := by
  have ha := rawWordAddress_toNat hi
  have haddr : rawBase ≤ (alignToDword (rawWordAddress i)).toNat ∧
      (alignToDword (rawWordAddress i)).toNat < coefBase := by
    rw [alignToDword_toNat, ha]
    simp only [rawBase, coefBase, rawWordCapacity] at hi ⊢
    omega
  intro a hout
  have hne : a ≠ alignToDword (rawWordAddress i) := by
    rintro rfl
    have hh := hout _ (List.mem_cons_self ..)
    omega
  rw [hmem, MachineState.setWord32, MachineState.getMem_setMem_ne hne]

private def ConversionPassPost (image : Image) (entry : Word)
    (s : MachineState) (ws : List Nat) (i : Nat) : Prop :=
    ∃ t, Steps image s (37 * ws.length) (46 * ws.length) t ∧
      t.pc = (if i = 0 ∧ ws ≠ [] then entry + 148#64 else entry) ∧
      t.getReg .x19 = rawWordAddress i ∧ RegsPreserved conversionLimbClob s t ∧
      (t.getReg .x9).toNat < 2 ^ 57 ∧
      splitValue (t.getReg .x8) (t.getReg .x9) (t.getReg .x18) = (divWords ws).2 ∧
      ConversionWords t i (divWords ws).1 ∧ MemEqOutside [(rawBase, coefBase)] s t ∧
      (∀ j, j < rawWordCapacity → (j < i ∨ i + ws.length ≤ j) → conversionWord t j = conversionWord s j)

private theorem conversion_pass_pc (entry : Word) (i w : Nat) (ws : List Nat) :
    (if rawBase + 4 * i = rawBase then entry + 148#64 else entry) =
    (if i = 0 ∧ w :: ws ≠ [] then entry + 148#64 else entry) := by
  by_cases h : i = 0
  · have e : rawBase + 4 * i = rawBase := by omega
    rw [if_pos e, if_pos ⟨h, List.cons_ne_nil _ _⟩]
  · have e : rawBase + 4 * i ≠ rawBase := by omega
    rw [if_neg e, if_neg (fun hp => h hp.1)]

private theorem conversion_pass_step {image : Image} {entry : Word}
    (hc : CodeAt image entry conversionLimbCode) (s : MachineState) (w : Nat) (ws : List Nat)
    (i : Nat) (hi' : i + 1 + ws.length ≤ rawWordCapacity)
    (hbase : s.getReg .x20 = BitVec.ofNat 64 rawBase)
    (hC : s.getReg .x24 = 2097151#64) (hD : s.getReg .x25 = 135#64)
    (hw : ConversionWords s i (w :: ws)) (wt : ConversionWords s (i + 1) ws)
    (tail : ConversionPassPost image entry s ws (i + 1)) :
    ConversionPassPost image entry s (w :: ws) i := by
  obtain ⟨u, su, up, uc, ur, um, uv, uwords, uf, ukeep⟩ := tail
  have hii : i < rawWordCapacity := by omega
  have hwd : ∀ x ∈ ws, x < 2 ^ 32 := by
    intro x hx
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hx
    rw [← he, ← List.getD_eq_getElem _ _ hj, ← wt j hj]
    exact (s.getWord32 _).isLt
  have hw0 : conversionWord u i = w := by
    have hh := hw 0 (by simp)
    rw [ukeep i hii (Or.inl (by omega))]
    simpa only [Nat.add_zero, List.getD_cons_zero] using hh
  have hr : (divWords ws).2 < modulus := by
    rw [(divWords_spec ws hwd).2.2.2]
    exact Nat.mod_lt _ (by decide)
  have wb : w < 2 ^ 32 := by
    rw [← hw0]
    exact (u.getWord32 (rawWordAddress i)).isLt
  have hmul : (divWords ws).2 * 2 ^ 32 + w < modulus * 2 ^ 32 := by
    clear * - hr wb
    omega
  have hq : ((divWords ws).2 * 2 ^ 32 + w) / modulus < 2 ^ 32 :=
    Nat.div_lt_of_lt_mul (by simpa only [Nat.mul_comm modulus] using hmul)
  have up' : u.pc = entry := by simpa only [Nat.succ_ne_zero, false_and, if_false] using up
  have hcur' : u.getReg .x19 = BitVec.ofNat 64 (rawBase + 4 * i + 4) := by
    rw [uc, rawWordAddress, Nat.mul_add, Nat.add_assoc]
  have hab : rawBase + 4 * i + 4 ≤ MEMORY_BYTES := by
    clear * - hii
    simp only [rawBase, coefBase, rawWordCapacity, MEMORY_BYTES] at hii ⊢
    omega
  obtain ⟨t, ut, tp, tr, tc, tm, tv, tmem⟩ := conversion_limb hc u up'
    (addr := rawBase + 4 * i) (base := rawBase) (by simp only [rawBase]; omega) hab hcur'
    ((ur _ (by decide)).trans hbase) (by omega) ((ur _ (by decide)).trans hC)
    ((ur _ (by decide)).trans hD) um (by rw [uv]; exact hr)
  change splitValue (t.getReg .x8) (t.getReg .x9) (t.getReg .x18) =
    (splitValue (u.getReg .x8) (u.getReg .x9) (u.getReg .x18) * 2 ^ 32 + conversionWord u i) % modulus at tv
  change ∀ a, t.getMem a = (u.setWord32 (rawWordAddress i)
    (BitVec.ofNat 32 ((splitValue (u.getReg .x8) (u.getReg .x9) (u.getReg .x18) * 2 ^ 32 +
      conversionWord u i) / modulus))).getMem a at tmem
  rw [uv, hw0] at tv tmem
  have eq := divStep_eq hmul
  unfold ConversionPassPost
  refine ⟨t, (su.trans ut).of_eq (by simp [Nat.mul_succ]) (by simp [Nat.mul_succ]), ?_, tc,
    ur.trans tr (fun _ h => h) (fun _ h => h), tm, ?_, ?_,
    uf.trans (conversionWord_frame u t hii _ tmem), ?_⟩
  · exact tp.trans (conversion_pass_pc entry i w ws)
  · as_aux_lemma =>
      rw [divWords, eq]; exact tv
  · as_aux_lemma =>
      intro j hj
      have hl := (divWords_spec ws hwd).1
      rw [divWords, eq, List.length_cons, hl] at hj
      have hj' : i + j < rawWordCapacity := by omega
      rw [conversionWord_set u t hii _ hq tmem _ hj', divWords, eq]
      cases j with
      | zero => simp only [Nat.add_zero, if_true, List.getD_cons_zero]
      | succ j =>
        have hn : i + (j + 1) ≠ i := by omega
        rw [if_neg hn, List.getD_cons_succ]
        rw [show i + (j + 1) = i + 1 + j by omega]
        exact uwords j (by rw [hl]; omega)
  · as_aux_lemma =>
      intro j hj hout
      have hn : j ≠ i := by simp only [List.length_cons] at hout; omega
      rw [conversionWord_set u t hii _ hq tmem _ hj, if_neg hn]
      apply ukeep j hj
      simp only [List.length_cons] at hout
      omega



private theorem conversion_pass_go {image : Image} {entry : Word} (hc : CodeAt image entry conversionLimbCode)
    (ws : List Nat) (i : Nat) (s : MachineState) (hs : s.pc = entry)
    (hi : i + ws.length ≤ rawWordCapacity)
    (hcur : s.getReg .x19 = BitVec.ofNat 64 (rawBase + 4 * (i + ws.length)))
    (hbase : s.getReg .x20 = BitVec.ofNat 64 rawBase)
    (hC : s.getReg .x24 = 2097151#64) (hD : s.getReg .x25 = 135#64)
    (hz : s.getReg .x8 = 0#64 ∧ s.getReg .x9 = 0#64 ∧ s.getReg .x18 = 0#64)
    (hw : ConversionWords s i ws) :
    ConversionPassPost image entry s ws i := by
  induction ws generalizing i with
  | nil =>
    refine ⟨s, Steps.refl s, by simpa using hs, hcur, RegsPreserved.refl _ _, ?_, ?_,
      ?_, MemEqOutside.refl _ _, fun _ _ _ => rfl⟩
    · rw [hz.2.1]; decide
    · rw [hz.1, hz.2.1, hz.2.2]; rfl
    · intro _ h
      exact False.elim (Nat.not_lt_zero _ h)
  | cons w ws ih =>
    have hi' : i + 1 + ws.length ≤ rawWordCapacity := by simp only [List.length_cons] at hi; omega
    have cur : s.getReg .x19 = BitVec.ofNat 64 (rawBase + 4 * (i + 1 + ws.length)) := by
      rw [hcur, List.length_cons, Nat.add_right_comm i 1 ws.length, Nat.add_assoc]
    have wt : ConversionWords s (i + 1) ws := by
      intro j hj
      simpa only [Nat.add_assoc, Nat.add_comm 1 j, List.getD_cons_succ] using hw (j + 1) (by
        simpa only [List.length_cons] using Nat.succ_lt_succ hj)
    exact conversion_pass_step hc s w ws i hi' hbase hC hD hw wt (ih (i + 1) hi' cur wt)

/-- A full long-division pass turns raw words into their quotient, leaving the
remainder in x8/x9/x18 and falling through to the coefficient emit block. -/
theorem conversion_pass {image : Image} {entry : Word} (hc : CodeAt image entry conversionLimbCode)
    (s : MachineState) (hs : s.pc = entry) (ws : List Nat) (hne : ws ≠ [])
    (hlen : ws.length ≤ (coefBase - rawBase) / 4)
    (hcur : s.getReg .x19 = BitVec.ofNat 64 (rawBase + 4 * ws.length))
    (hbase : s.getReg .x20 = BitVec.ofNat 64 rawBase)
    (hC : s.getReg .x24 = 2097151#64) (hD : s.getReg .x25 = 135#64)
    (hz : s.getReg .x8 = 0#64 ∧ s.getReg .x9 = 0#64 ∧ s.getReg .x18 = 0#64)
    (hw : ConversionWords s 0 ws) :
    ∃ t, Steps image s (37 * ws.length) (46 * ws.length) t ∧ t.pc = entry + 148#64 ∧
      t.getReg .x19 = BitVec.ofNat 64 rawBase ∧ RegsPreserved conversionLimbClob s t ∧
      (t.getReg .x9).toNat < 2 ^ 57 ∧
      splitValue (t.getReg .x8) (t.getReg .x9) (t.getReg .x18) = wordValue ws % modulus ∧
      ConversionWords t 0 (divWords ws).1 ∧ MemEqOutside [(rawBase, coefBase)] s t := by
  obtain ⟨t, st, tp, tc, tr, tm, tv, tw, tf, _⟩ :=
    conversion_pass_go hc ws 0 s hs (by simpa) (by simpa) hbase hC hD hz hw
  have hwords : ∀ w ∈ ws, w < 2 ^ 32 := by
    intro w hm
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hm
    rw [← he, ← List.getD_eq_getElem _ _ hi, ← hw i hi]
    exact (s.getWord32 _).isLt
  rw [(divWords_spec ws hwords).2.2.2] at tv
  exact ⟨t, st, by simpa [hne] using tp, tc, tr, tm, tv, tw, tf⟩

private def conversionResetCode : List (BitVec 32) :=
  [0x000a8993#32, 0x00000413#32, 0x00000493#32, 0x00000913#32]

private def conversionNextCode : List (BitVec 32) :=
  [0x018b0b13#32, 0xff0a8a93#32, 0xfffb8b93#32, 0xf20b9ce3#32]

/-- One repeatable SFIT coefficient block. Its last instruction returns to the
reset block while coefficients remain, and falls through after the last one. -/
def conversionDigitCode : List (BitVec 32) :=
  conversionResetCode ++ conversionLimbCode ++ conversionEmitCode ++ conversionNextCode

shrincs_block conversionResetBlock := symRun {} conversionResetCode 0x1000#64 4
shrincs_block conversionNextBlock := symRun {} conversionNextCode 0x1000#64 4

def conversionDigitClob : List Reg := [.x21, .x22, .x23] ++ conversionLimbClob

structure ConversionRegs (s : MachineState) (width digit count : Nat) : Prop where
  base : s.getReg .x20 = BitVec.ofNat 64 rawBase
  stop : s.getReg .x21 = BitVec.ofNat 64 (rawBase + 4 * width)
  dest : s.getReg .x22 = BitVec.ofNat 64 (coefBase + 24 * digit)
  count_eq : s.getReg .x23 = BitVec.ofNat 64 count
  correction_eq : s.getReg .x24 = 2097151#64
  divisor : s.getReg .x25 = 135#64

def CoefficientAt (s : MachineState) (i c : Nat) : Prop :=
  let p := packedWords c
  s.getMem (BitVec.ofNat 64 (coefBase + 24 * i)) = BitVec.ofNat 64 p.1 ∧
  s.getMem (BitVec.ofNat 64 (coefBase + 24 * i + 8)) = BitVec.ofNat 64 p.2.1 ∧
  s.getMem (BitVec.ofNat 64 (coefBase + 24 * i + 16)) = BitVec.ofNat 64 p.2.2

/-- The SFIT unpacking sequence takes the canonical packed coefficient to
the radix-2^43 limbs used by the transform. -/
theorem packedWords_radix (c : Nat) (hc : c < modulus) :
    let p := packedWords c
    let lo := BitVec.ofNat 64 p.1
    let mid := BitVec.ofNat 64 p.2.1
    let hi := BitVec.ofNat 64 p.2.2
    let mask := BitVec.ofNat 64 (radix - 1)
    ((lo &&& mask).toNat, (((mid <<< 21) ||| (lo >>> 43)) &&& mask).toNat,
      ((mid >>> 22) ||| (hi <<< 42)).toNat) = radixWords c := by
  intro p lo mid hi mask
  obtain ⟨hl, hm, hh⟩ := packedWords_bounds hc
  have el : lo.toNat = c % 2 ^ 64 := bv_ofNat_toNat_of_lt hl
  have em : mid.toNat = c / 2 ^ 64 % 2 ^ 64 := bv_ofNat_toNat_of_lt hm
  have eh : hi.toNat = c / 2 ^ 128 := bv_ofNat_toNat_of_lt (hh.trans (by decide))
  have shr (x : Word) (k : Nat) : (x >>> k).toNat = x.toNat / 2 ^ k :=
    (BitVec.toNat_ushiftRight x k).trans (Nat.shiftRight_eq_div_pow ..)
  have es₁ : (lo >>> 43).toNat < 2 ^ 21 := by rw [shr, el]; omega
  have es₂ : (mid >>> 22).toNat < 2 ^ 42 := by rw [shr, em]; omega
  have es₃ : c / 2 ^ 128 < 2 ^ 22 := hh.trans (by decide)
  have ey : c / 2 ^ 64 / 2 ^ 64 = c / 2 ^ 128 := by rw [Nat.div_div_eq_div_mul]; rfl
  change ((lo &&& BitVec.ofNat 64 (2 ^ 43 - 1)).toNat,
    (((mid <<< 21) ||| (lo >>> 43)) &&& BitVec.ofNat 64 (2 ^ 43 - 1)).toNat,
    ((mid >>> 22) ||| (hi <<< 42)).toNat) = _
  rw [bv_and_mask_toNat _ 43 (by decide), bv_and_mask_toNat _ 43 (by decide),
    Ntt.word_join_nat mid (lo >>> 43) 21 (by decide) es₁, BitVec.or_comm (mid >>> 22),
    Ntt.word_join_nat hi (mid >>> 22) 42 (by decide) es₂, shr, shr, el, em, eh, radixWords]
  simp only [radix, show (2 ^ 43 : Nat) ^ 2 = 2 ^ 86 by decide, Nat.mod_eq_of_lt es₃]
  congr 1 <;> first | omega | (congr 1 <;> omega)

/-- The first coset loads the coefficient emitted by conversion directly
as a radix-2^43 triple. The bias is added by the following store block. -/
theorem CoefficientAt.first_load {image : Image} {entry : Word} (hcode : CodeAt image entry Ntt.code)
    {s : MachineState} {i c : Nat} (h : CoefficientAt s i c)
    (hpc : s.pc = entry + 108#64) (hcoef : coefBase + 24 * (i + 1) ≤ workBase)
    (hcur : s.getReg .x10 = BitVec.ofNat 64 (coefBase + 24 * i))
    (hmask : s.getReg .x3 = BitVec.ofNat 64 (radix - 1)) (hc : c < modulus) :
    ∃ t, Steps image s 11 11 t ∧ t.pc = entry + 152#64 ∧
      RegsPreserved [.x12, .x13, .x14, .x15, .x16, .x17] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      ((t.getReg .x15).toNat, (t.getReg .x16).toNat, (t.getReg .x17).toNat) = radixWords c := by
  have access (off : Nat) (ha : off % 8 = 0) (hb : off ≤ 16) :
      accessValid (s.getReg .x10 + BitVec.ofNat 64 off) 8 = true := by
    rw [hcur, bv_ofNat_add]
    exact accessValid_of_align8 (by simp only [coefBase]; omega)
      (by simp only [coefBase, workBase, MEMORY_BYTES] at hcoef ⊢; omega)
  obtain ⟨t, st, tp, tr, tm, rlo, rmid, rhi⟩ := Ntt.first_load hcode s hpc
    (by
      have hh := access 0 (by decide) (by decide)
      rwa [show s.getReg .x10 + BitVec.ofNat 64 0 = s.getReg .x10 from BitVec.add_zero _] at hh)
    (access 8 (by decide) (by decide)) (access 16 (by decide) (by decide))
  obtain ⟨hl, hm, hh⟩ := h
  refine ⟨t, st, tp, tr, tm, ?_⟩
  rw [rlo, rmid, rhi, hmask, hcur]
  simp only [bv_ofNat_add, hl, hm, hh]
  exact packedWords_radix c hc


private theorem first_band (c : Nat) (hc : c < modulus) :
    let a := radixWords c
    let d := Ntt.biasWords
    Ntt.LimbBand 0 ((BitVec.ofNat 64 d.1 + BitVec.ofNat 64 a.1).toNat,
      (BitVec.ofNat 64 d.2.1 + BitVec.ofNat 64 a.2.1).toNat,
      (BitVec.ofNat 64 d.2.2 + BitVec.ofNat 64 a.2.2).toNat) := by
  norm_num [Ntt.LimbBand, abs_le, BitVec.toNat_add, BitVec.toNat_ofNat, Ntt.biasWords,
    radixWords, radix, correction, high, modulus] at hc ⊢
  omega

/-- Execute the first-coset coefficient path from the packed conversion
output through copyback. The work cell and saved coefficient agree. -/
theorem CoefficientAt.first_prepare_band {image : Image} {entry : Word}
    (hcode : CodeAt image entry Ntt.code)
    {s : MachineState} {i j c table : Nat} (h : CoefficientAt s i c)
    (hpc : s.pc = entry + 108#64) (hcoef : coefBase + 24 * (i + 1) ≤ workBase)
    (hj : j < 1024) (hc : c < modulus)
    (hcur : s.getReg .x10 = BitVec.ofNat 64 (coefBase + 24 * i))
    (hwork : s.getReg .x9 = BitVec.ofNat 64 (workBase + 24 * j))
    (hmask : s.getReg .x3 = BitVec.ofNat 64 (radix - 1))
    (htable : s.getReg .x8 = BitVec.ofNat 64 table) (hta : table % 8 = 0)
    (htb : table + 56 ≤ MEMORY_BYTES) (htwork : workBase + 24 * (j + 1) ≤ table + 32)
    (hbias : Ntt.cell s (BitVec.ofNat 64 (table + 32)) =
      (BitVec.ofNat 64 Ntt.biasWords.1, BitVec.ofNat 64 Ntt.biasWords.2.1,
       BitVec.ofNat 64 Ntt.biasWords.2.2)) :
    let a := coefBase + 24 * i
    let b := workBase + 24 * j
    ∃ t, Steps image s 30 30 t ∧ t.pc = entry + 252#64 ∧
      RegsPreserved [.x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x24] s t ∧
      Ntt.cell t (BitVec.ofNat 64 a) = Ntt.cell t (BitVec.ofNat 64 b) ∧
      radixValue (Ntt.cellLimbs t (BitVec.ofNat 64 b)) = c + 64 * modulus ∧
      (Ntt.cellLimbs t (BitVec.ofNat 64 b)).1 < 128 * radix ∧
      (Ntt.cellLimbs t (BitVec.ofNat 64 b)).2.1 < 128 * radix ∧
      (Ntt.cellLimbs t (BitVec.ofNat 64 b)).2.2 < 128 * radix ∧
      MemEqOutside [(a, a + 24), (b, b + 24)] s t ∧
      Ntt.LimbBand 0 (Ntt.cellLimbs t (BitVec.ofNat 64 b)) ∧
      t.getReg .x10 = s.getReg .x10 + 24#64 ∧ t.getReg .x11 = s.getReg .x11 + 32#64 ∧
      t.getReg .x24 = s.getReg .x24 - 1#64 := by
  let a := coefBase + 24 * i
  let b := workBase + 24 * j
  have ha : a % 8 = 0 := by simp only [a, coefBase]; omega
  have hb : b % 8 = 0 := by simp only [b, workBase]; omega
  have hsep : a + 24 ≤ b := by simp only [a, b]; omega
  have hbm : b + 24 ≤ MEMORY_BYTES := by simp only [b, workBase, MEMORY_BYTES]; omega
  have ham : a + 24 ≤ MEMORY_BYTES := by omega
  obtain ⟨u, su, up, ur, um, uv⟩ := h.first_load hcode hpc hcoef hcur hmask hc
  have u8 := (ur .x8 (by decide)).trans htable
  have u9 := (ur .x9 (by decide)).trans hwork
  have u10 := (ur .x10 (by decide)).trans hcur
  obtain ⟨v, uvstep, vp, vr, vcell, vm⟩ := Ntt.first_bias hcode u up u8 u9 hta hb htb hbm
    (Or.inl (by omega))
  have v9 := (vr .x9 (by decide)).trans u9
  have v10 := (vr .x10 (by decide)).trans u10
  obtain ⟨t, vt, tp, tr, tcell, tm, xt, yt, zt⟩ :=
    Ntt.copyback hcode v vp v9 v10 hb ha hbm ham (Or.inl hsep)
  rw [v9, v10] at tcell
  have tv : Ntt.cell t (BitVec.ofNat 64 b) = Ntt.cell v (BitVec.ofNat 64 b) :=
    Ntt.cell_preserved hbm tm fun p hp => by
      obtain rfl := List.mem_singleton.mp hp
      exact Or.inr hsep
  rw [← tv] at tcell
  have ul : u.getReg .x15 = BitVec.ofNat 64 (radixWords c).1 := by
    have e := congrArg Prod.fst uv
    simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using congrArg (BitVec.ofNat 64) e
  have umid : u.getReg .x16 = BitVec.ofNat 64 (radixWords c).2.1 := by
    have e := congrArg (fun w : Words => w.2.1) uv
    simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using congrArg (BitVec.ofNat 64) e
  have uh : u.getReg .x17 = BitVec.ofNat 64 (radixWords c).2.2 := by
    have e := congrArg (fun w : Words => w.2.2) uv
    simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using congrArg (BitVec.ofNat 64) e
  have hbias' : Ntt.cell s (BitVec.ofNat 64 table + 32#64) =
      (BitVec.ofNat 64 Ntt.biasWords.1, BitVec.ofNat 64 Ntt.biasWords.2.1,
       BitVec.ofNat 64 Ntt.biasWords.2.2) := by
    rwa [bv_ofNat_add]
  have e₀ := congrArg Prod.fst hbias'
  have e₁ := congrArg (fun w : Word × Word × Word => w.2.1) hbias'
  have e₂ := congrArg (fun w : Word × Word × Word => w.2.2) hbias'
  simp only [Ntt.cell, BitVec.add_assoc] at e₀ e₁ e₂
  change s.getMem (BitVec.ofNat 64 table + 40#64) = _ at e₁
  change s.getMem (BitVec.ofNat 64 table + 48#64) = _ at e₂
  rw [u9, u8, ul, umid, uh, um, um, um, e₀, e₁, e₂] at vcell
  change Ntt.cell v (BitVec.ofNat 64 b) = _ at vcell
  have limbs :
      let w := Ntt.cellLimbs t (BitVec.ofNat 64 b)
      radixValue w = c + 64 * modulus ∧ w.1 < 128 * radix ∧
        w.2.1 < 128 * radix ∧ w.2.2 < 128 * radix := by
    simpa only [Ntt.cellLimbs, tv, vcell] using Ntt.first_bias_value hc
  obtain ⟨hvalue, hlo, hmid, hhi⟩ := limbs
  refine ⟨t, (su.trans (uvstep.trans vt)).of_eq rfl rfl, tp, ?_, tcell,
    hvalue, hlo, hmid, hhi, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    rw [tr r (fun h => hr (by simp_all)), vr r (fun h => hr (by simp_all))]
    exact ur r (fun h => hr (by simp_all))
  · intro addr haout
    have hc' := tm addr fun p hp => by
      obtain rfl := List.mem_singleton.mp hp
      exact haout _ (List.mem_cons_self ..)
    have hw' := vm addr fun p hp => haout p (List.mem_cons_of_mem _ hp)
    exact hc'.trans (hw'.trans (um addr))

  · change Ntt.LimbBand 0 (Ntt.cellLimbs t (BitVec.ofNat 64 b))
    simp only [Ntt.cellLimbs, tv, vcell]
    exact first_band c hc
  · rw [xt, v10, hcur]
  · rw [yt, vr .x11 (by decide), ur .x11 (by decide)]
  · rw [zt, vr .x24 (by decide), ur .x24 (by decide)]

theorem CoefficientAt.first_prepare {image : Image} {entry : Word}
    (hcode : CodeAt image entry Ntt.code)
    {s : MachineState} {i j c table : Nat} (h : CoefficientAt s i c)
    (hpc : s.pc = entry + 108#64) (hcoef : coefBase + 24 * (i + 1) ≤ workBase)
    (hj : j < 1024) (hc : c < modulus)
    (hcur : s.getReg .x10 = BitVec.ofNat 64 (coefBase + 24 * i))
    (hwork : s.getReg .x9 = BitVec.ofNat 64 (workBase + 24 * j))
    (hmask : s.getReg .x3 = BitVec.ofNat 64 (radix - 1))
    (htable : s.getReg .x8 = BitVec.ofNat 64 table) (hta : table % 8 = 0)
    (htb : table + 56 ≤ MEMORY_BYTES) (htwork : workBase + 24 * (j + 1) ≤ table + 32)
    (hbias : Ntt.cell s (BitVec.ofNat 64 (table + 32)) =
      (BitVec.ofNat 64 Ntt.biasWords.1, BitVec.ofNat 64 Ntt.biasWords.2.1,
       BitVec.ofNat 64 Ntt.biasWords.2.2)) :
    let a := coefBase + 24 * i
    let b := workBase + 24 * j
    ∃ t, Steps image s 30 30 t ∧ t.pc = entry + 252#64 ∧
      RegsPreserved [.x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x24] s t ∧
      Ntt.cell t (BitVec.ofNat 64 a) = Ntt.cell t (BitVec.ofNat 64 b) ∧
      radixValue (Ntt.cellLimbs t (BitVec.ofNat 64 b)) = c + 64 * modulus ∧
      (Ntt.cellLimbs t (BitVec.ofNat 64 b)).1 < 128 * radix ∧
      (Ntt.cellLimbs t (BitVec.ofNat 64 b)).2.1 < 128 * radix ∧
      (Ntt.cellLimbs t (BitVec.ofNat 64 b)).2.2 < 128 * radix ∧
      MemEqOutside [(a, a + 24), (b, b + 24)] s t := by
  obtain ⟨t,run,pc,r,copy,value,lo,mid,hi,f,_⟩ :=
    h.first_prepare_band hcode hpc hcoef hj hc hcur hwork hmask htable hta htb htwork hbias
  exact ⟨t,run,pc,r,copy,value,lo,mid,hi,f⟩

private theorem conversion_next {image : Image} {entry : Word} (hc : CodeAt image entry conversionDigitCode)
    (s : MachineState) (hp : s.pc = entry + 188#64) {width digit left : Nat}
    (hr : ConversionRegs s width digit (left + 1)) (hw : 4 ≤ width) (hl : left < 2 ^ 64) :
    ∃ t, Steps image s 4 4 t ∧ t.pc = (if left = 0 then entry + 204#64 else entry) ∧
      ConversionRegs t (width - 4) (digit + 1) left ∧
      RegsPreserved [.x21, .x22, .x23] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have code : CodeAt image (entry + 188#64) conversionNextCode := CodeAt.sub hc 47 4 (by decide)
  have run := symRun_reloc conversionNextBlock rfl code s hp trivial
  let pc := conversionNextBlock.res.pc.eval s + (entry + 188#64 - 0x1000#64)
  let t := conversionNextBlock.res.st.toState s pc
  have regs : RegsPreserved [.x21, .x22, .x23] s t := SymState.regsPreserved rfl _ _
  have sub16 : BitVec.ofNat 64 (rawBase + 4 * width) + 0xfffffffffffffff0#64 =
      BitVec.ofNat 64 (rawBase + 4 * (width - 4)) := by
    have e : rawBase + 4 * width = rawBase + 4 * (width - 4) + 16 := by omega
    rw [e, ← bv_ofNat_add, BitVec.add_assoc]
    exact BitVec.add_zero _
  have sub1 : BitVec.ofNat 64 (left + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 left := by
    rw [← bv_ofNat_add, BitVec.add_assoc]
    exact BitVec.add_zero _
  have e0 : BitVec.ofNat 64 left = 0#64 ↔ left = 0 := by
    rw [← BitVec.toNat_inj, bv_ofNat_toNat_of_lt hl, BitVec.toNat_zero]
  refine ⟨t, run, ?_, ⟨(regs _ (by decide)).trans hr.base, ?_, ?_, ?_,
    (regs _ (by decide)).trans hr.correction_eq, (regs _ (by decide)).trans hr.divisor⟩,
    regs, SymState.memEq_of_nil rfl _ _⟩
  · simp only [t, pc, SymState.toState_pc, conversionNextBlock.res, E.eval, BinOp.eval,
      CmpOp.eval, bne_iff_ne, hr.count_eq, sub1, ne_eq, e0]
    by_cases h : left = 0
    · simp only [h, not_true_eq_false, if_false, if_true]
      exact bv_reloc_off entry 188#64 4112#64 204#64 rfl
    · simp only [h, not_false_eq_true, if_true, if_false]
      exact (bv_reloc_off entry 188#64 3908#64 0#64 rfl).trans (BitVec.add_zero _)
  · simpa only [t, SymState.toState_getReg, conversionNextBlock.res, RegFile.get,
      E.eval, BinOp.eval, hr.stop] using sub16
  · simp only [t, SymState.toState_getReg, conversionNextBlock.res, RegFile.get,
      E.eval, BinOp.eval, hr.dest, bv_ofNat_add, Nat.mul_succ, Nat.add_assoc]
  · simpa only [t, SymState.toState_getReg, conversionNextBlock.res, RegFile.get,
      E.eval, BinOp.eval, hr.count_eq] using sub1

theorem conversion_digit {image : Image} {entry : Word} (hc : CodeAt image entry conversionDigitCode)
    (s : MachineState) (hs : s.pc = entry) (ws : List Nat) (i left : Nat)
    (hlen : 4 ≤ ws.length) (hraw : ws.length ≤ (coefBase - rawBase) / 4)
    (hcoef : coefBase + 24 * (i + 1) ≤ workBase) (hleft : left < 2 ^ 64)
    (hr : ConversionRegs s ws.length i (left + 1)) (hw : ConversionWords s 0 ws) :
    ∃ t, Steps image s (14 + 37 * ws.length) (14 + 46 * ws.length) t ∧
      t.pc = (if left = 0 then entry + 204#64 else entry) ∧
      ConversionRegs t (ws.length - 4) (i + 1) left ∧
      RegsPreserved conversionDigitClob s t ∧
      CoefficientAt t i (wordValue ws % modulus) ∧
      ConversionWords t 0 ((divWords ws).1.take (ws.length - 4)) ∧
      MemEqOutside [(rawBase, coefBase), (coefBase + 24 * i, coefBase + 24 * (i + 1))] s t := by
  have rc : CodeAt image entry conversionResetCode := by
    have h : CodeAt image (entry + 0#64) conversionResetCode := CodeAt.sub hc 0 4 (by decide)
    rwa [show entry + 0#64 = entry from BitVec.add_zero _] at h
  let u := conversionResetBlock.res.st.toState s (entry + 16#64)
  have su : Steps image s 4 4 u := by
    have h := symRun_reloc conversionResetBlock rfl rc s hs trivial
    have e : conversionResetBlock.res.pc.eval s + (entry - 0x1000#64) = entry + 16#64 :=
      bv_reloc_eq entry _ 16#64 rfl
    rwa [e] at h
  have ur : RegsPreserved [.x19, .x8, .x9, .x18] s u := SymState.regsPreserved rfl _ _
  have urc : u.getReg .x19 = BitVec.ofNat 64 (rawBase + 4 * ws.length) := hr.stop
  have uz : u.getReg .x8 = 0#64 ∧ u.getReg .x9 = 0#64 ∧ u.getReg .x18 = 0#64 :=
    ⟨rfl, rfl, rfl⟩
  have um : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl _ _
  have uw : ConversionWords u 0 ws := by
    intro j hj
    simpa only [conversionWord, MachineState.getWord32, um] using hw j hj
  have pass : CodeAt image (entry + 16#64) conversionLimbCode := CodeAt.sub hc 4 37 (by decide)
  obtain ⟨v, uv, vp, _, vr, vm, vv, vw, vf⟩ :=
    conversion_pass pass u rfl ws (by rintro rfl; simp at hlen) hraw urc
      ((ur _ (by decide)).trans hr.base) ((ur _ (by decide)).trans hr.correction_eq)
      ((ur _ (by decide)).trans hr.divisor) uz uw
  have emit : CodeAt image (entry + 164#64) conversionEmitCode := CodeAt.sub hc 41 6 (by decide)
  have vp' : v.pc = entry + 164#64 := vp.trans (BitVec.add_assoc entry 16#64 148#64)
  have vdest : v.getReg .x22 = BitVec.ofNat 64 (coefBase + 24 * i) :=
    (vr _ (by decide)).trans ((ur _ (by decide)).trans hr.dest)
  have haddr : coefBase + 24 * i + 24 ≤ 0x1000000 := by simp only [coefBase, workBase] at hcoef ⊢; omega
  obtain ⟨z, vz, zp, zr, z₀, z₁, z₂, zf⟩ := conversion_emit emit v vp'
    (by simp only [coefBase]; omega) haddr vdest vm
  have zp' : z.pc = entry + 188#64 := zp.trans (BitVec.add_assoc entry 164#64 24#64)
  have sv : RegsPreserved conversionLimbClob s v :=
    ur.trans vr (by intro r; cases r <;> decide) (fun _ h => h)
  have sz : RegsPreserved conversionLimbClob s z :=
    sv.trans zr (fun _ h => h) (by intro r; cases r <;> decide)
  have zregs : ConversionRegs z ws.length i (left + 1) :=
    ⟨(sz _ (by decide)).trans hr.base, (sz _ (by decide)).trans hr.stop,
      (sz _ (by decide)).trans hr.dest, (sz _ (by decide)).trans hr.count_eq,
      (sz _ (by decide)).trans hr.correction_eq, (sz _ (by decide)).trans hr.divisor⟩
  obtain ⟨t, zt, tp, treg, tr, tm⟩ := conversion_next hc z zp' zregs hlen hleft
  refine ⟨t, (su.trans (uv.trans (vz.trans zt))).of_eq (by omega) (by omega), tp, treg, ?_, ?_, ?_, ?_⟩
  · exact sz.trans tr (by intro r; cases r <;> decide) (by intro r; cases r <;> decide)
  · simpa only [CoefficientAt, tm, vv, Nat.mul_succ, Nat.add_assoc] using And.intro z₀ (And.intro z₁ z₂)
  · intro j hj
    have hjb : j < min (ws.length - 4) (divWords ws).1.length := by rwa [List.length_take] at hj
    have hj' : j < (divWords ws).1.length := by omega
    have ha : j < rawWordCapacity := by
      change ws.length ≤ rawWordCapacity at hraw
      omega
    have hlt : (alignToDword (rawWordAddress (0 + j))).toNat < coefBase := by
      rw [alignToDword_toNat, Nat.zero_add, rawWordAddress_toNat ha]
      simp only [rawWordCapacity, rawBase, coefBase] at ha ⊢
      omega
    have hhmem : z.getMem (alignToDword (rawWordAddress (0 + j))) =
        v.getMem (alignToDword (rawWordAddress (0 + j))) := by
      apply zf
      intro p hp
      obtain rfl := List.mem_singleton.mp hp
      exact Or.inl (hlt.trans_le (Nat.le_add_right ..))
    unfold conversionWord
    rw [MachineState.getWord32, tm, hhmem]
    change conversionWord v (0 + j) = _
    rw [vw j hj']
    rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hj', List.getElem_take]
  · intro a ha
    rw [tm, zf, vf, um]
    · intro p hp
      obtain rfl := List.mem_singleton.mp hp
      exact ha _ (List.mem_cons_self ..)
    · intro p hp
      obtain rfl := List.mem_singleton.mp hp
      have h := ha (coefBase + 24 * i, coefBase + 24 * (i + 1)) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      simpa only [Nat.mul_succ, Nat.add_assoc] using h

private theorem conversionWords_lt {s : MachineState} {i : Nat} {ws : List Nat}
    (h : ConversionWords s i ws) : ∀ w ∈ ws, w < 2 ^ 32 := by
  intro w hm
  obtain ⟨j, hj, eq⟩ := List.mem_iff_getElem.mp hm
  rw [← eq, ← List.getD_eq_getElem _ _ hj, ← h j hj]
  exact (s.getWord32 _).isLt

def conversionVisits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, width => width + conversionVisits n (width - 4)

def CoefficientsAt (s : MachineState) (start : Nat) (cs : List Nat) : Prop :=
  ∀ i, i < cs.length → CoefficientAt s (start + i) (cs.getD i 0)

private theorem CoefficientAt.frame {s t : MachineState} {first count i c : Nat}
    (h : CoefficientAt s i c)
    (hf : MemEqOutside [(rawBase, coefBase), (coefBase + 24 * first, coefBase + 24 * (first + count))] s t)
    (hi : i < first) (hb : coefBase + 24 * (i + 1) ≤ workBase) : CoefficientAt t i c := by
  have eq (off : Nat) (hoff : off ≤ 16) :
      t.getMem (BitVec.ofNat 64 (coefBase + 24 * i + off)) =
        s.getMem (BitVec.ofNat 64 (coefBase + 24 * i + off)) := by
    apply hf
    intro rng hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rw [bv_ofNat_toNat_of_lt (by simp only [coefBase, workBase] at hb ⊢; omega)]
    rcases hr with rfl | rfl
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)
  have e0 : t.getMem (BitVec.ofNat 64 (coefBase + 24 * i)) =
      s.getMem (BitVec.ofNat 64 (coefBase + 24 * i)) := eq 0 (by decide)
  simpa only [CoefficientAt, e0, eq 8 (by decide), eq 16 (by decide)] using h

/-- All repeated division passes starting at the digit reset. The coefficient
stores are in ascending order, with exactly four quotient words dropped per pass. -/
theorem conversion_digits {image : Image} {entry : Word} (hc : CodeAt image entry conversionDigitCode)
    (s : MachineState) (hs : s.pc = entry) (ws : List Nat) (i n : Nat)
    (hraw : ws.length ≤ (coefBase - rawBase) / 4) (hlen : 4 * (n + 1) ≤ ws.length)
    (hcoef : coefBase + 24 * (i + (n + 1)) ≤ workBase)
    (hr : ConversionRegs s ws.length i (n + 1)) (hw : ConversionWords s 0 ws) :
    let visits := conversionVisits (n + 1) ws.length
    ∃ t, Steps image s (14 * (n + 1) + 37 * visits) (14 * (n + 1) + 46 * visits) t ∧
      t.pc = entry + 204#64 ∧ RegsPreserved conversionDigitClob s t ∧
      CoefficientsAt t i (conversionCoefficients (n + 1) ws) ∧
      MemEqOutside [(rawBase, coefBase), (coefBase + 24 * i, coefBase + 24 * (i + (n + 1)))] s t := by
  induction n generalizing s ws i with
  | zero =>
    obtain ⟨t, st, tp, _, tr, tw, _, tf⟩ :=
      conversion_digit hc s hs ws i 0 (by omega) hraw hcoef (by decide) hr hw
    refine ⟨t, st.of_eq (by simp [conversionVisits]) (by simp [conversionVisits]),
      by simpa using tp, tr, ?_, tf⟩
    intro j hj
    have e : j = 0 := by simp [conversionCoefficients] at hj; omega
    subst j
    simpa [conversionCoefficients, (divWords_spec ws (conversionWords_lt hw)).2.2.2] using tw
  | succ n ih =>
    have h₁ : coefBase + 24 * (i + 1) ≤ workBase := by omega
    have h₂ : n + 1 < 2 ^ 64 := by simp only [coefBase, rawBase] at hraw; omega
    obtain ⟨u, su, up, ur, ureg, uc, uw, uf⟩ :=
      conversion_digit hc s hs ws i (n + 1) (by omega) hraw h₁ h₂ hr hw
    let qs := (divWords ws).1.take (ws.length - 4)
    have hq : qs.length = ws.length - 4 := by
      exact (List.length_take ..).trans (by rw [(divWords_spec ws (conversionWords_lt hw)).1, Nat.min_eq_left (Nat.sub_le ..)])
    have up' : u.pc = entry := by simpa using up
    have e₁ : (i + 1) + (n + 1) = i + (n + 1 + 1) := by omega
    obtain ⟨t, ut, tp, tr, tc, tf⟩ := ih u up' qs (i + 1)
      (by rw [hq]; omega) (by rw [hq]; omega) (by rwa [e₁]) (hq.symm ▸ ur) uw
    have e₂ := (divWords_spec ws (conversionWords_lt hw)).2.2.2
    refine ⟨t, (su.trans ut).of_eq ?_ ?_, tp, ureg.trans tr (fun _ h => h) (fun _ h => h), ?_, ?_⟩
    · change 14 + 37 * ws.length + (14 * (n + 1) + 37 * conversionVisits (n + 1) qs.length) =
        14 * (n + 1 + 1) + 37 * (ws.length + conversionVisits (n + 1) (ws.length - 4))
      rw [hq]
      omega
    · change 14 + 46 * ws.length + (14 * (n + 1) + 46 * conversionVisits (n + 1) qs.length) =
        14 * (n + 1 + 1) + 46 * (ws.length + conversionVisits (n + 1) (ws.length - 4))
      rw [hq]
      omega
    · intro j hj
      rw [conversionCoefficients, List.length_cons] at hj
      cases j with
      | zero => simpa only [Nat.add_zero, conversionCoefficients, List.getD_cons_zero, e₂] using uc.frame tf (by omega) h₁
      | succ j =>
        change CoefficientAt t (i + (j + 1))
          (((divWords ws).2 :: conversionCoefficients (n + 1) qs).getD (j + 1) 0)
        rw [List.getD_cons_succ, show i + (j + 1) = i + 1 + j by omega]
        exact tc j (Nat.lt_of_succ_lt_succ hj)
    · intro a hh
      rw [tf, uf]
      · intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact hh (rawBase, coefBase) (List.mem_cons_self ..)
        · rcases hh (coefBase + 24 * i, coefBase + 24 * (i + (n + 1 + 1)))
            (List.mem_cons_of_mem _ (List.mem_cons_self ..)) with h | h
          · exact Or.inl h
          · exact Or.inr (by omega)
      · intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact hh (rawBase, coefBase) (List.mem_cons_self ..)
        · have ht := hh (coefBase + 24 * i, coefBase + 24 * (i + (n + 1 + 1)))
            (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          rcases ht with h | h
          · exact Or.inl (by omega)
          · exact Or.inr (by rw [e₁]; exact h)

private def conversionSetupCode (l : Fin 4) : List (BitVec 32) :=
  [0x00040a37#32, 0x000a0a13#32,
   ![0x00041ab7#32, 0x00042ab7#32, 0x00041ab7#32, 0x00041ab7#32] l,
   ![0x340a8a93#32, 0x760a8a93#32, 0x1a0a8a93#32, 0x4c0a8a93#32] l,
   0x00044b37#32, 0x000b0b13#32,
   ![0x13200b93#32, 0x27300b93#32, 0x11800b93#32, 0x14900b93#32] l,
   0x00200c37#32, 0xfffc0c13#32, 0x08700c93#32]

/-- SFIT's coefficient conversion phase, specialized to a tree layer. -/
def conversionCode (l : Fin 4) : List (BitVec 32) :=
  conversionSetupCode l ++ conversionDigitCode

theorem conversion_code_length (l : Fin 4) : (conversionCode l).length = 61 := rfl

shrincs_block conversionSetup0 := symRun {} (conversionSetupCode 0) 0x1000#64 10
shrincs_block conversionSetup1 := symRun {} (conversionSetupCode 1) 0x1000#64 10
shrincs_block conversionSetup2 := symRun {} (conversionSetupCode 2) 0x1000#64 10
shrincs_block conversionSetup3 := symRun {} (conversionSetupCode 3) 0x1000#64 10

private theorem conversion_setup {image : Image} {entry : Word} (l : Fin 4)
    (hc : CodeAt image entry (conversionSetupCode l)) (s : MachineState) (hs : s.pc = entry) :
    ∃ t, Steps image s 10 10 t ∧ t.pc = entry + 40#64 ∧
      ConversionRegs t (8 * prfCalls l) 0 (coefficients l) ∧
      RegsPreserved [.x20, .x21, .x22, .x23, .x24, .x25] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  let finish (r : Result) := r.st.toState s (r.pc.eval s + (entry - 0x1000#64))
  fin_cases l
  all_goals
    first
    | refine ⟨finish conversionSetup0.res, symRun_reloc conversionSetup0 rfl hc s hs trivial, ?_, ?_, ?_, ?_⟩
    | refine ⟨finish conversionSetup1.res, symRun_reloc conversionSetup1 rfl hc s hs trivial, ?_, ?_, ?_, ?_⟩
    | refine ⟨finish conversionSetup2.res, symRun_reloc conversionSetup2 rfl hc s hs trivial, ?_, ?_, ?_, ?_⟩
    | refine ⟨finish conversionSetup3.res, symRun_reloc conversionSetup3 rfl hc s hs trivial, ?_, ?_, ?_, ?_⟩
  all_goals first
    | exact bv_reloc_eq entry _ 40#64 rfl
    | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    | exact SymState.regsPreserved rfl _ _
    | exact SymState.memEq_of_nil rfl _ _

def conversionClob : List Reg := [.x20, .x24, .x25] ++ conversionDigitClob

/-- The standalone conversion block produces every packed coefficient. It
preserves the caller's stack and writes only the scratch and coefficient frame. -/
theorem conversion_run {image : Image} {entry : Word} (l : Fin 4)
    (hc : CodeAt image entry (conversionCode l)) (s : MachineState) (hp : s.pc = entry)
    (ws : List Nat) (hlen : ws.length = 8 * prfCalls l) (hw : ConversionWords s 0 ws) :
    let visits := conversionVisits (coefficients l) ws.length
    ∃ t, Steps image s (10 + 14 * coefficients l + 37 * visits)
        (10 + 14 * coefficients l + 46 * visits) t ∧
      t.pc = entry + 244#64 ∧ RegsPreserved conversionClob s t ∧
      CoefficientsAt t 0 (ShrincsGolfCandidate.S2769.coefsOf (coefficients l) (wordValue ws)) ∧
      MemEqOutside [(rawBase, coefBase), (coefBase, coefBase + 24 * coefficients l)] s t := by
  intro visits
  have setup : CodeAt image entry (conversionSetupCode l) := by
    have h : CodeAt image (entry + 0#64) (conversionSetupCode l) :=
      CodeAt.sub hc 0 10 (by rw [conversion_code_length]; decide)
    rwa [show entry + 0#64 = entry from BitVec.add_zero _] at h
  obtain ⟨u, su, up, ur, urg, um⟩ := conversion_setup l setup s hp
  have digits : CodeAt image (entry + 40#64) conversionDigitCode := CodeAt.sub hc 10 51 (by rw [conversion_code_length])
  have hpos : 0 < coefficients l := by fin_cases l <;> decide
  obtain ⟨n, hn⟩ : ∃ n, coefficients l = n + 1 := ⟨coefficients l - 1, by omega⟩
  have hraw : ws.length ≤ (coefBase - rawBase) / 4 := by rw [hlen]; fin_cases l <;> decide
  have hwidth : 4 * (n + 1) ≤ ws.length := by rw [← hn, hlen]; fin_cases l <;> decide
  have hcoef : coefBase + 24 * (0 + (n + 1)) ≤ workBase := by rw [← hn]; fin_cases l <;> decide
  have uw : ConversionWords u 0 ws := by
    intro j hj
    simpa only [conversionWord, MachineState.getWord32, um] using hw j hj
  rw [← hlen, hn] at ur
  obtain ⟨t, ut, tp, tr, tc, tf⟩ := conversion_digits digits u up ws 0 n hraw hwidth hcoef ur uw
  rw [conversionCoefficients_eq _ _ (conversionWords_lt uw) hwidth, ← hn] at tc
  refine ⟨t, (su.trans ut).of_eq ?_ ?_, tp.trans (BitVec.add_assoc entry 40#64 204#64),
    urg.trans tr (by intro r; cases r <;> decide) (by intro r; cases r <;> decide), tc, ?_⟩
  · rw [← hn]; unfold visits; omega
  · rw [← hn]; unfold visits; omega
  · intro a ha
    rw [tf, um]
    simpa only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, ← hn] using ha

/-- Signer callers share one coefficient loop. The jump replaces the
identity add to x20, keeping the same setup cost and preserving x1. -/
def conversionStub (l : Fin 4) : List (BitVec 32) :=
  [0x00040a37#32,
   ![0x00041ab7#32, 0x00042ab7#32, 0x00041ab7#32, 0x00041ab7#32] l,
   ![0x340a8a93#32, 0x760a8a93#32, 0x1a0a8a93#32, 0x4c0a8a93#32] l,
   0x00044b37#32, 0x000b0b13#32,
   ![0x13200b93#32, 0x27300b93#32, 0x11800b93#32, 0x14900b93#32] l,
   0x00200c37#32, 0xfffc0c13#32, 0x08700c93#32,
   ![0x07c0006f#32, 0x0540006f#32, 0x02c0006f#32, 0x0040006f#32] l]

theorem conversion_stub_length (l : Fin 4) : (conversionStub l).length = 10 := rfl
theorem conversion_digit_length : conversionDigitCode.length = 51 := rfl

shrincs_block stubSetup0 := symRun {} (conversionStub 0) 0x1000#64 10
shrincs_block stubSetup1 := symRun {} (conversionStub 1) 0x1000#64 10
shrincs_block stubSetup2 := symRun {} (conversionStub 2) 0x1000#64 10
shrincs_block stubSetup3 := symRun {} (conversionStub 3) 0x1000#64 10

private theorem conversion_stub_setup {image : Image} (l : Fin 4)
    (hc : CodeAt image (BitVec.ofNat 64 (0x1444 + 40*l.val)) (conversionStub l))
    (s : MachineState) (hs : s.pc = (BitVec.ofNat 64 (0x1444 + 40*l.val))) :
    ∃ t, Steps image s 10 10 t ∧ t.pc = 0x14e4 ∧
      ConversionRegs t (8 * prfCalls l) 0 (coefficients l) ∧
      RegsPreserved [.x20, .x21, .x22, .x23, .x24, .x25] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  fin_cases l
  · exact ⟨_,symRun_reloc stubSetup0 rfl hc s hs trivial,rfl,
      ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,SymState.regsPreserved rfl _ _,SymState.memEq_of_nil rfl _ _⟩
  · exact ⟨_,symRun_reloc stubSetup1 rfl hc s hs trivial,rfl,
      ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,SymState.regsPreserved rfl _ _,SymState.memEq_of_nil rfl _ _⟩
  · exact ⟨_,symRun_reloc stubSetup2 rfl hc s hs trivial,rfl,
      ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,SymState.regsPreserved rfl _ _,SymState.memEq_of_nil rfl _ _⟩
  · exact ⟨_,symRun_reloc stubSetup3 rfl hc s hs trivial,rfl,
      ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,SymState.regsPreserved rfl _ _,SymState.memEq_of_nil rfl _ _⟩

/-- The signer returns through the one shared return instruction at 0x15b0. -/
theorem conversion_shared_run {image : Image} (l : Fin 4)
    (hc : CodeAt image (BitVec.ofNat 64 (0x1444 + 40*l.val)) (conversionStub l))
    (digits : CodeAt image 0x14e4 conversionDigitCode)
    (s : MachineState) (hp : s.pc = (BitVec.ofNat 64 (0x1444 + 40*l.val)))
    (ws : List Nat) (hlen : ws.length = 8 * prfCalls l) (hw : ConversionWords s 0 ws) :
    let visits := conversionVisits (coefficients l) ws.length
    ∃ t, Steps image s (10 + 14 * coefficients l + 37 * visits)
        (10 + 14 * coefficients l + 46 * visits) t ∧
      t.pc = 0x15b0 ∧ RegsPreserved conversionClob s t ∧
      CoefficientsAt t 0 (ShrincsGolfCandidate.S2769.coefsOf (coefficients l) (wordValue ws)) ∧
      MemEqOutside [(rawBase, coefBase), (coefBase, coefBase + 24 * coefficients l)] s t := by
  intro visits
  obtain ⟨u, su, up, ur, urg, um⟩ := conversion_stub_setup l hc s hp
  have hpos : 0 < coefficients l := by fin_cases l <;> decide
  obtain ⟨n, hn⟩ : ∃ n, coefficients l = n + 1 := ⟨coefficients l - 1, by omega⟩
  have hraw : ws.length ≤ (coefBase - rawBase) / 4 := by rw [hlen]; fin_cases l <;> decide
  have hwidth : 4 * (n + 1) ≤ ws.length := by rw [← hn, hlen]; fin_cases l <;> decide
  have hcoef : coefBase + 24 * (0 + (n + 1)) ≤ workBase := by rw [← hn]; fin_cases l <;> decide
  have uw : ConversionWords u 0 ws := by
    intro j hj
    simpa only [conversionWord, MachineState.getWord32, um] using hw j hj
  rw [← hlen, hn] at ur
  obtain ⟨t, ut, tp, tr, tc, tf⟩ := conversion_digits digits u up ws 0 n hraw hwidth hcoef ur uw
  rw [conversionCoefficients_eq _ _ (conversionWords_lt uw) hwidth, ← hn] at tc
  refine ⟨t, (su.trans ut).of_eq ?_ ?_, tp,
    urg.trans tr (by intro r; cases r <;> decide) (by intro r; cases r <;> decide), tc, ?_⟩
  · rw [← hn]; unfold visits; omega
  · rw [← hn]; unfold visits; omega
  · intro a ha
    rw [tf, um]
    simpa only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, ← hn] using ha

end ShrincsGolfCandidate.S2769.Machine.TreeField

/-! ### From converted coefficients to packed tree starts -/

namespace ShrincsGolfCandidate.S2769.Machine.Ntt.Prep

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers (accessValid_of_align8)
open TreeField
open Pass (w ptr)
open CosetNTT.Clip (D)
open CosetNTT (size reverseIndex)

variable {image : Image} {entry : Word} {s t : MachineState}
  {l : Fin 4} {ro i j : Nat} {a : CosetNTT.Clip.Coef l}

abbrev coef (i : Nat) := coefBase + 24*i
abbrev rev (l : Fin 4) (i : Nat) := reverseIndex (logLength l) i
abbrev dst (l : Fin 4) (i : Nat) := ptr (rev l i)
abbrev row (ro i : Nat) := ro + 1432 + 32*i
abbrev frame (l : Fin 4) := (coefBase,coef (D l)) :: Pass.slab l
abbrev changes (l : Fin 4) (i : Nat) :=
  (dst l i,dst l i+24) :: (if i < D l then [(coef i,coef i+24)] else [])
abbrev innerRegs : List Reg := [.x9,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x18,.x19,
    .x20,.x21,.x22,.x24,.x30,.x31]
abbrev clob : List Reg := .x29 :: innerRegs

theorem dBound (l : Fin 4) : D l ≤ 627 ∧ D l ≤ size l := by fin_cases l <;> decide
theorem rev_lt (l : Fin 4) (i : Nat) : rev l i < size l := by
  rw [size_eq]; exact reverseIndex_lt _ _

def value (a : CosetNTT.Clip.Coef l) (j i : Nat) : ZMod CosetNTT.P :=
  if h : i < size l then CosetNTT.Clip.twist a j ⟨i,h⟩ else 0

def Digit (s : MachineState) (p : Nat) (v : ZMod modulus) :=
  LimbBand 0 (cellLimbs s (w p)) ∧ (radixValue (cellLimbs s (w p)) : ZMod modulus) = v

def Input (a : CosetNTT.Clip.Coef l) (j i : Nat) (s : MachineState) :=
  ∀ h : i < D l, if j = 0 then CoefficientAt s i (a ⟨i,h⟩).val
    else Digit s (coef i) (value a (j-1) i)

def Output (a : CosetNTT.Clip.Coef l) (j i : Nat) (s : MachineState) :=
  Digit s (dst l i) (value a j i) ∧ (i < D l → Digit s (coef i) (value a j i))

/-- The seven header words, the twist rows and the common twiddle table. -/
structure Loaded (ro : Nat) (s : MachineState) : Prop where
  align : ro % 8 = 0
  above : 0x4e000 ≤ ro
  bound : ro + 74616 ≤ MEMORY_BYTES
  mask : s.getMem (w ro) = w (radix-1)
  recip : s.getMem (w ro + 8#64) = w (2^64 / 135)
  highReg : s.getMem (w ro + 16#64) = w high
  corr : s.getMem (w ro + 24#64) = w correction
  bias : cell s (w ro + 32#64) = (w biasWords.1, w biasWords.2.1, w biasWords.2.2)
  twist : ∀ i < 627, ∀ k < 12, s.getMem (w (row ro i) + cellDelta k) =
    bytesToWordLE ((data.drop (56 + 32*i + 8*cellIndex k)).take 8)
  tables : Pass.Tables (ro + twiddleOffset) s

theorem Loaded.keep (h : Loaded ro s) (f : MemEqOutside (frame l) s t) : Loaded ro t := by
  have above := h.above
  have sz := Pass.size_bound l
  have dc := (dBound l).1
  have bound := h.bound
  unfold MEMORY_BYTES at bound
  have keep (n : Nat) (hn : n < 74616) : t.getMem (w ro + w n) = s.getMem (w ro + w n) := by
    apply f
    simp only [w, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega : ro+n < 2^64)]
    simp [frame, Pass.slab, ptr, coef, coefBase]; omega
  have keep0 : t.getMem (w ro) = s.getMem (w ro) := by simpa [w] using keep 0 (by decide)
  refine ⟨h.align, above, h.bound, keep0.trans h.mask, (keep 8 (by decide)).trans h.recip,
    (keep 16 (by decide)).trans h.highReg, (keep 24 (by decide)).trans h.corr, ?_, ?_, ?_⟩
  · have key : cell t (w ro + 32#64) = cell s (w ro + 32#64) := by
      unfold cell
      rw [BitVec.add_assoc, BitVec.add_assoc]
      exact Prod.ext (keep 32 (by decide)) (Prod.ext (keep 40 (by decide)) (keep 48 (by decide)))
    exact key.trans h.bias
  · intro i hi k hk
    refine Eq.trans ?_ (h.twist i hi k hk)
    have := cellIndex_lt k hk
    rw [centerAddr (a:=row ro i) (by unfold row; omega),
      show row ro i - 1376 = ro + (56+32*i) by unfold row; omega]
    simpa only [w,bv_ofNat_add,Nat.add_assoc] using keep (56+32*i+8*cellIndex k) (by omega)
  · refine ⟨h.tables.align,h.tables.above,h.tables.bound,?_⟩
    intro i pos hi k hk
    refine Eq.trans ?_ (h.tables.read i pos hi k hk)
    have := cellIndex_lt k hk
    rw [centerAddr (a:=ro+twiddleOffset+96*i) (by unfold twiddleOffset; omega),
      show ro+twiddleOffset+96*i-1376 = ro+(22776+96*i) by unfold twiddleOffset; omega]
    simpa only [w,bv_ofNat_add,Nat.add_assoc] using keep (22776+96*i+8*cellIndex k) (by omega)

structure Fixed (l : Fin 4) (j ro : Nat) (s : MachineState) : Prop where
  mask : s.getReg .x3 = w (radix - 1)
  recip : s.getReg .x4 = w (2^64 / 135)
  hi : s.getReg .x5 = w high
  corr : s.getReg .x6 = w correction
  base : s.getReg .x8 = w ro
  len : s.getReg .x23 = w (size l)
  coset : s.getReg .x25 = w j
  table : s.getReg .x26 = w (ro + twiddleOffset)
  work : s.getReg .x28 = w 0x48000
  loaded : Loaded ro s

theorem Fixed.keep (h : Fixed l j ro s) (r : RegsPreserved clob s t)
    (f : MemEqOutside (frame l) s t) : Fixed l j ro t :=
  ⟨(r _ (by decide)).trans h.mask, (r _ (by decide)).trans h.recip, (r _ (by decide)).trans h.hi,
   (r _ (by decide)).trans h.corr, (r _ (by decide)).trans h.base, (r _ (by decide)).trans h.len,
   (r _ (by decide)).trans h.coset, (r _ (by decide)).trans h.table, (r _ (by decide)).trans h.work,
   h.loaded.keep f⟩

structure Cursor (l : Fin 4) (ro i : Nat) (s : MachineState) : Prop where
  coeff : s.getReg .x10 = w (coef (min i (D l)))
  matrix : s.getReg .x11 = w (row ro (min i (D l)))
  remain : s.getReg .x24 = w (D l - i)

theorem Cursor.advance (c : Cursor l ro i s) (hi : i < D l)
    (x : t.getReg .x10 = s.getReg .x10 + 24#64) (y : t.getReg .x11 = s.getReg .x11 + 32#64)
    (z : t.getReg .x24 = s.getReg .x24 - 1#64) : Cursor l ro (i+1) t := by
  have := (dBound l).1
  constructor
  · rw [x,c.coeff,min_eq_left hi.le,min_eq_left hi]
    change w (coef i) + w 24 = _
    simp only [w, coef, bv_ofNat_add, Nat.mul_add, Nat.mul_one, Nat.add_assoc]
  · rw [y,c.matrix,min_eq_left hi.le,min_eq_left hi]
    change w (row ro i) + w 32 = _
    simp only [w, row, bv_ofNat_add, Nat.mul_add, Nat.mul_one, Nat.add_assoc]
  · rw [z,c.remain]
    change w (D l-i) - w 1 = _
    rw [bv_ofNat_sub (by omega) (by omega), Nat.sub_sub]

theorem subframe (f : MemEqOutside (changes l i) s t) : MemEqOutside (frame l) s t := by
  have := rev_lt l i
  apply f.mono
  intro p h
  simp [frame, Pass.slab, coef, ptr] at h
  by_cases e : i < D l <;> simp [changes,e,dst,ptr,coef] <;> omega

theorem other {k : Nat} (hi : i < size l) (hk : k < size l) (ne : k ≠ i)
    (f : MemEqOutside (changes l i) s t) :
    cell t (w (dst l k)) = cell s (w (dst l k)) ∧
    (k < D l → cell t (w (coef k)) = cell s (w (coef k))) := by
  have dn := (dBound l).1
  have := Pass.size_bound l
  have := rev_lt l k
  have diff : rev l k ≠ rev l i := by
    intro h
    apply ne
    rw [size_eq] at hi hk
    simpa only [rev, reverse_index_involutive _ k hk, reverse_index_involutive _ i hi] using
      congrArg (reverseIndex (logLength l)) h
  constructor
  · apply cell_preserved (by unfold dst ptr MEMORY_BYTES; omega) f
    by_cases e : i < D l <;> simp [changes,e,dst,ptr,coef,coefBase] <;> omega
  · intro h
    apply cell_preserved (by unfold coef coefBase MEMORY_BYTES; omega) f
    by_cases e : i < D l <;> simp [changes,e,dst,ptr,coef,coefBase] <;> omega

theorem Input.keep {k : Nat} (h : Input a j k s)
    (same : k < D l → cell t (w (coef k)) = cell s (w (coef k))) : Input a j k t := by
  intro hk
  specialize h hk
  specialize same hk
  split at h
  next e =>
    rw [if_pos e]
    have m := Prod.mk.inj same
    have m' := Prod.mk.inj m.2
    have e0 := m.1
    have e1 := m'.1
    have e2 := m'.2
    simp only [w, coef, bv_ofNat_add] at e0 e1 e2
    simpa only [CoefficientAt, e0, e1, e2] using h
  next e =>
    rw [if_neg e]
    simpa only [Digit, cellLimbs, same] using h

theorem Output.keep {k : Nat} (h : Output a j k s)
    (same : cell t (w (dst l k)) = cell s (w (dst l k)) ∧
      (k < D l → cell t (w (coef k)) = cell s (w (coef k)))) : Output a j k t := by
  constructor
  · simpa only [Digit, cellLimbs, same.1] using h.1
  · intro hk
    simpa only [Digit, cellLimbs, same.2 hk] using h.2 hk

theorem emit (hc : CodeAt image entry code) (hi : i < D l)
    (fix : Fixed l j ro s) (cur : Cursor l ro i s) (src : Input a j i s)
    (pc : s.pc = if j = 0 then entry + 108#64 else entry + 76#64)
    (left : s.getReg .x9 = w (dst l i)) :
    ∃ t, Steps image s (if j = 0 then 30 else 110) (if j = 0 then 30 else 167) t ∧
      t.pc = entry + 252#64 ∧ RegsPreserved innerRegs s t ∧ MemEqOutside (changes l i) s t ∧
      Output a j i t ∧ Cursor l ro (i+1) t := by
  have above := fix.loaded.above
  have bound := fix.loaded.bound
  have d := (dBound l).1
  have ri := (rev_lt l i).trans_le (Pass.size_bound l)
  have ik := hi.trans_le (dBound l).2
  have cb : coefBase + 24*(i+1) ≤ workBase := by unfold coefBase workBase; omega
  have right := cur.coeff
  have mat := cur.matrix
  rw [min_eq_left hi.le] at right mat
  specialize src hi
  by_cases hz : j = 0
  · subst j
    simp only [↓reduceIte] at src pc ⊢
    have bias : cell s (w (ro+32)) = (w biasWords.1, w biasWords.2.1, w biasWords.2.2) := by
      exact (congrArg (cell s) (bv_ofNat_add ro 32).symm).trans fix.loaded.bias
    obtain ⟨t,run,tp,tr,tm,v,_,_,_,f,band,x,y,z⟩ :=
      src.first_prepare_band hc pc cb ri (a ⟨i,hi⟩).isLt right left fix.mask
        fix.base fix.loaded.align (by omega) (by unfold workBase; omega) bias
    have digit : Digit t (dst l i) (value a 0 i) := by
      refine ⟨band, ?_⟩
      change (radixValue (cellLimbs t (w (workBase + 24 * rev l i))) : ZMod modulus) = _
      rw [v, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
      simp only [value, dif_pos ik, CosetNTT.Clip.twist, dif_pos hi, zero_mul, pow_zero, one_mul]
      rfl
    refine ⟨t,run,tp,tr.mono (by decide),?_,⟨digit,fun _ => ?_⟩,cur.advance hi x y z⟩
    · intro p out
      apply f
      simp only [changes, if_pos hi, List.forall_mem_cons, List.not_mem_nil, false_implies,
        forall_const, and_true] at out
      simpa using And.intro out.2 out.1
    · unfold Digit cellLimbs
      rw [show cell t (w (coef i)) = cell t (w (dst l i)) from tm]
      exact digit
  · simp only [if_neg hz] at src pc ⊢
    have read := twist_matrix_read s (w (row ro i)) (hi.trans_le d) (fix.loaded.twist i (hi.trans_le d))
    have loose := limb_band_loose (by decide : 0 ≤ 10) src.1
    have seed := fix.loaded.bias
    rw [← mat] at read
    rw [← right] at loose
    rw [← fix.base] at seed
    have al := fix.loaded.align
    obtain ⟨t,run,tp,tr,f,same,rv,band,x,y,z⟩ := twist_band_run hc s pc (2^i % modulus)
      fix.base left right mat (by unfold dst ptr; omega) (by unfold coef coefBase; omega)
      al (by unfold row; omega) (by unfold coef coefBase MEMORY_BYTES; omega)
      (by omega) (by unfold row; omega) (Or.inr (by unfold coef coefBase dst ptr; omega))
      (by unfold dst ptr; omega) (by unfold row; omega) seed read fix.mask fix.hi loose
    rw [left,right] at same
    rw [left] at band
    have eq := rv.1
    rw [left,right,src.2,ZMod.natCast_mod,Nat.cast_pow] at eq
    have digit : Digit t (dst l i) (value a j i) := by
      refine ⟨band, eq.trans ?_⟩
      simp only [value, dif_pos ik,Nat.cast_ofNat]
      have h := CosetNTT.Clip.twist_succ a (j-1) ⟨i,ik⟩
      rw [Nat.sub_add_cancel (by omega : 1 ≤ j), mul_comm] at h
      exact h.symm
    refine ⟨t,run,tp,tr.mono (by decide),?_,⟨digit,fun _ => ?_⟩,cur.advance hi x y z⟩
    · simpa only [changes, if_pos hi] using f
    · unfold Digit
      rw [← same]
      exact digit

theorem Input.same (h : Input a j i s) (m : ∀ p, t.getMem p = s.getMem p) :
    Input a j i t := h.keep (fun _ => by simp only [cell, m])

theorem Output.same (h : Output a j i s) (m : ∀ p, t.getMem p = s.getMem p) :
    Output a j i t := h.keep (by simp [cell, m])

theorem word_zero {n : Nat} (hn : n < 2^64) : w n = 0#64 ↔ n = 0 := by
  rw [← BitVec.toNat_inj, bv_ofNat_toNat_of_lt hn]
  rfl

def price (l : Fin 4) (j i later : Nat) :=
  if i < D l then 6 + (if j = 0 then 30 else later) else 11

theorem prepare (hc : CodeAt image entry code) (hi : i < size l) (hj : j < 2^64)
    (fix : Fixed l j ro s) (cur : Cursor l ro i s) (src : Input a j i s)
    (pc : s.pc = entry + 52#64) (idx : s.getReg .x29 = w (rev l i)) :
    ∃ t, Steps image s (price l j i 110) (price l j i 167) t ∧
      t.pc = entry + 252#64 ∧ RegsPreserved innerRegs s t ∧ MemEqOutside (changes l i) s t ∧
      Output a j i t ∧ Cursor l ro (i+1) t := by
  obtain ⟨u,su,up,ur,um,left⟩ := prep_address hc s pc _ idx fix.work
  have dn := (dBound l).1
  rw [cur.remain] at up
  simp only [word_zero (by omega : D l-i < 2^64), Nat.sub_eq_zero_iff_le] at up
  by_cases e : i < D l
  · rw [if_neg (by omega)] at up
    obtain ⟨v,uv,vp,vr,vm⟩ := prep_coset hc u up
    rw [ur .x25 (by decide),fix.coset] at vp
    simp only [word_zero hj] at vp
    have r : RegsPreserved [.x9,.x30] s v := ur.trans vr (by decide) (by decide)
    have m (p : Word) := (vm p).trans (um p)
    have cv : Cursor l ro i v := ⟨(r _ (by decide)).trans cur.coeff,
      (r _ (by decide)).trans cur.matrix, (r _ (by decide)).trans cur.remain⟩
    obtain ⟨t,vt,tp,tr,tm,out,c⟩ := emit hc e (fix.keep (r.mono (by decide)) (fun p _ => m p))
      cv (src.same m) vp ((vr _ (by decide)).trans left)
    simp only [price, if_pos e]
    exact ⟨t,(su.trans uv).trans vt,tp,r.trans tr (by decide) (by decide),
      fun p hp => (tm p hp).trans (m p),out,c⟩
  · rw [if_pos (by omega)] at up
    have above := fix.loaded.above
    have bound := fix.loaded.bound
    have ri := (rev_lt l i).trans_le (Pass.size_bound l)
    have ub := (ur .x8 (by decide)).trans fix.base
    obtain ⟨t,ut,tp,tr,eq,tm⟩ := seed_bias hc u 57 (Or.inr rfl) up ub left
      fix.loaded.align (by omega) (by omega)
      (by unfold MEMORY_BYTES; omega) (Or.inl (by omega))
    rw [left,ub] at eq
    simp only [cell, um] at eq
    have key : cell t (w (dst l i)) = _ := eq.trans fix.loaded.bias
    have digit : Digit t (dst l i) (value a j i) := by
      simp only [Digit, cellLimbs, key, w, value, dif_pos hi, CosetNTT.Clip.twist, dif_neg e]
      have h : ((w biasWords.1).toNat,(w biasWords.2.1).toNat,(w biasWords.2.2).toNat) =
          biasWords := by decide
      rw [h, show radixValue biasWords = 64 * modulus from bias_value]
      refine ⟨?_, ?_⟩
      · norm_num [LimbBand, biasWords, radix, high, correction]
      · rw [Nat.cast_mul, ZMod.natCast_self, mul_zero]; rfl
    have r : RegsPreserved [.x9,.x12,.x30] s t := ur.trans tr (by decide) (by decide)
    simp only [price, changes, if_neg e]
    refine ⟨t,su.trans ut,tp,r.mono (by decide),fun p hp => (tm p hp).trans (um p),
      ⟨digit,fun h => (e h).elim⟩,?_⟩
    have eq1 : min (i+1) (D l) = min i (D l) := by omega
    have eq2 : D l - (i+1) = D l - i := by omega
    constructor
    · rw [r _ (by decide),cur.coeff,eq1]
    · rw [r _ (by decide),cur.matrix,eq1]
    · rw [r _ (by decide),cur.remain,eq2]

def budget (l : Fin 4) (j later : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => budget l j later n + price l j n later +
      (4 * (reverseAdvance (logLength l) (rev l n)).2 + 2)

theorem rev_zero (m : Nat) : reverseIndex m 0 = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [reverseIndex, ih]

theorem loop (hc : CodeAt image entry code) (hj : j < 2^64)
    (fix : Fixed l j ro s) (cur : Cursor l ro 0 s) (src : ∀ i, Input a j i s)
    (pc : s.pc = entry + 52#64) (idx : s.getReg .x29 = 0#64)
    (n : Nat) (hn : n ≤ size l) :
    ∃ t, Steps image s (budget l j 110 n) (budget l j 167 n) t ∧
      t.pc = (if n < size l then entry + 52#64 else entry + 276#64) ∧
      RegsPreserved clob s t ∧ MemEqOutside (frame l) s t ∧ Cursor l ro n t ∧
      (n < size l → t.getReg .x29 = w (rev l n)) ∧
      (∀ k < n, Output a j k t) ∧ (∀ k, n ≤ k → k < size l → Input a j k t) := by
  induction n with
  | zero =>
    have pos : 0 < size l := by rw [size_eq]; positivity
    rw [if_pos pos]
    exact ⟨s,Steps.refl s,pc,.refl _ _,.refl _ _,cur,fun _ => by rw [rev,rev_zero]; exact idx,
      fun _ h => (Nat.not_lt_zero _ h).elim,fun k _ _ => src k⟩
  | succ i ih =>
    have hi : i < size l := hn
    obtain ⟨u,su,up,ur,um,cu,ui,done,rest⟩ := ih hi.le
    rw [if_pos hi] at up
    have fu := fix.keep ur um
    obtain ⟨v,uv,vp,vr,vm,out,cv⟩ := prepare hc hi hj fu cu (rest i le_rfl hi) up (ui hi)
    have sz := Pass.size_bound l
    have hlen : (v.getReg .x23).toNat = 2 ^ logLength l := by
      rw [vr _ (by decide),fu.len,bv_ofNat_toNat_of_lt (by omega),size_eq]
    have hidx : (v.getReg .x29).toNat = rev l i := by
      have := rev_lt l i
      rw [vr _ (by decide),ui hi,bv_ofNat_toNat_of_lt (by omega)]
    obtain ⟨t,vt,tp,tr,tm,ti⟩ :=
      advance_run hc (logLength l) i (by rwa [← size_eq]) v vp hlen hidx
    rw [← size_eq] at tp ti
    have r : RegsPreserved clob s v := ur.trans vr (by decide) (by decide)
    refine ⟨t,(su.trans uv).trans vt,?_,r.trans tr (by decide) (by decide),
      (um.trans (subframe vm)).trans (fun p _ => tm p),
      ⟨(tr _ (by decide)).trans cv.coeff,(tr _ (by decide)).trans cv.matrix,
        (tr _ (by decide)).trans cv.remain⟩,?_,?_,?_⟩
    · by_cases e : i+1 < size l
      · have nz : rev l (i+1) ≠ 0 := by
          intro h
          have inv := reverse_index_involutive (logLength l) (i+1) (by rwa [← size_eq])
          rw [rev] at h
          rw [h,rev_zero] at inv
          omega
        rw [if_pos e]
        rwa [Nat.mod_eq_of_lt e, if_neg nz] at tp
      · have eq : i+1 = size l := by omega
        rw [if_neg e]
        simpa only [eq, Nat.mod_self, rev_zero, ↓reduceIte] using tp
    · intro h
      rw [Nat.mod_eq_of_lt h] at ti
      unfold rev w
      rw [← ti, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · intro k hk
      apply Output.same (t := t) (s := v) _ tm
      by_cases e : k = i
      · exact e.symm ▸ out
      exact (done k (by omega)).keep (other hi (by omega) e vm)
    · intro k hk hk'
      exact ((rest k (by omega) hk').keep (other hi hk' (by omega) vm).2).same tm

abbrev setupRegs : List Reg := [.x3,.x4,.x5,.x6,.x10,.x11,.x23,.x24,.x25,.x26,.x27,.x28,.x29]

theorem setup (hc : CodeAt image entry code) (pc : s.pc = entry)
    (base : s.getReg .x8 = w ro) (load : Loaded ro s)
    (len : s.getReg .x10 = w (size l)) (count : s.getReg .x11 = w (D l))
    (coset : s.getReg .x12 = w j) (table : s.getReg .x13 = w (ro+twiddleOffset)) :
    ∃ t, Steps image s 13 13 t ∧ t.pc = entry + 52#64 ∧ t.getReg .x29 = 0#64 ∧
      RegsPreserved setupRegs s t ∧ (∀ p, t.getMem p = s.getMem p) ∧
      Fixed l j ro t ∧ Cursor l ro 0 t := by
  have access (k : Nat) (hk : k % 8 = 0) (hb : k ≤ 24) : accessValid (s.getReg .x8 + w k) 8 = true := by
    have := load.align
    have := load.bound
    rw [base, bv_ofNat_add]
    exact accessValid_of_align8 (by omega) (by omega)
  obtain ⟨u,su,up,ur,um,m,r,h,c⟩ := setup_run hc s pc
    (by simpa only [w, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using access 0 (by decide) (by decide))
    (access 8 (by decide) (by decide)) (access 16 (by decide) (by decide)) (access 24 (by decide) (by decide))
  obtain ⟨t,ut,tp,tr,tm,n,d,jr,tb,_,work,idx,mat,x⟩ := cursors_run hc u up
  have mem (p : Word) := (tm p).trans (um p)
  rw [base] at m r h c
  rw [ur _ (by decide),base] at mat
  refine ⟨t,su.trans ut,tp,idx,ur.trans tr (by decide) (by decide),mem,
    ⟨(tr _ (by decide)).trans (m.trans load.mask), (tr _ (by decide)).trans (r.trans load.recip),
      (tr _ (by decide)).trans (h.trans load.highReg), (tr _ (by decide)).trans (c.trans load.corr),
      (tr _ (by decide)).trans ((ur _ (by decide)).trans base),
      n.trans ((ur _ (by decide)).trans len), jr.trans ((ur _ (by decide)).trans coset),
      tb.trans ((ur _ (by decide)).trans table), work, load.keep (l := l) (fun p _ => mem p)⟩, ?_⟩
  constructor
  · simpa only [min_eq_left (Nat.zero_le _),coef,mul_zero,Nat.add_zero] using x
  · simpa only [min_eq_left (Nat.zero_le _),row,mul_zero,Nat.add_zero,w,bv_ofNat_add] using mat
  · exact d.trans ((ur _ (by decide)).trans count)

private theorem section_word {bs : List Byte} {s : MachineState} {ro : Nat}
    (read : ∀ i, 8*i < 74616 →
      s.getMem (w (ro + 8*i)) = bytesToWordLE ((bs.drop (8*i)).take 8))
    (addr offset k : Nat) (eq : addr = ro + offset)
    (align : offset % 8 = 0) (bound : offset + 8*k < 74616) :
    s.getMem (w addr + w (8*k)) = bytesToWordLE ((bs.drop (offset+8*k)).take 8) := by
  have h := read (offset/8 + k) (by omega)
  rw [show 8*(offset/8+k) = offset+8*k by omega] at h
  rw [eq,bv_ofNat_add,Nat.add_assoc]
  exact h

set_option maxRecDepth 4096 in
/-- A single word view of the linked NTT section suffices for all three
parts of the read-only invariant. -/
theorem loaded_of_data {s : MachineState} {ro : Nat} (align : ro % 8 = 0)
    (above : 0x4e000 ≤ ro) (bound : ro + 74616 ≤ MEMORY_BYTES)
    (read : ∀ i, 8*i < 74616 →
      s.getMem (w (ro + 8*i)) = bytesToWordLE ((data.drop (8*i)).take 8)) : Loaded ro s := by
  have hdr (i : Nat) (hi : i < 7) : s.getMem (w ro + w (8*i)) = w (headerWords[i]'hi) := by
    rw [bv_ofNat_add]
    exact (read i (by omega)).trans (header_read i hi)
  have at0 := hdr 0 (by decide)
  rw [show w (8*0) = 0#64 from rfl, BitVec.add_zero] at at0
  refine ⟨align,above,bound,at0,hdr 1 (by decide),hdr 2 (by decide),hdr 3 (by decide),?_,?_,
    ⟨by unfold twiddleOffset; omega,by unfold twiddleOffset; omega,by unfold twiddleOffset; omega,?_⟩⟩
  · unfold cell
    rw [BitVec.add_assoc,BitVec.add_assoc]
    exact Prod.ext (hdr 4 (by decide)) (Prod.ext (hdr 5 (by decide)) (hdr 6 (by decide)))
  · intro i hi k hk
    have := cellIndex_lt k hk
    rw [centerAddr (a:=row ro i) (by unfold row; omega)]
    exact section_word read _ (56+32*i) (cellIndex k) (by unfold row; omega) (by omega) (by omega)
  · intro i pos hi k hk
    have := cellIndex_lt k hk
    rw [centerAddr (a:=ro+twiddleOffset+96*i) (by unfold twiddleOffset; omega)]
    exact section_word read _ (22776+96*i) (cellIndex k) (by unfold twiddleOffset; omega)
      (by omega) (by omega)

theorem initial {l : Fin 4} {s : MachineState} (a : CosetNTT.Clip.Coef l)
    (h : CoefficientsAt s 0 (List.ofFn fun i => (a i).val)) :
    ∀ i, Input a 0 i s := by
  intro i hi
  rw [if_pos rfl]
  have bound : i < (List.ofFn fun i => (a i).val).length := by simpa
  simpa only [zero_add,List.getD_eq_getElem _ _ bound,List.getElem_ofFn] using h i bound

/-- The conversion result in the form returned by PrfAnswers.convert_run. -/
theorem converted {l : Fin 4} {s : MachineState} (X : Nat)
    (h : CoefficientsAt s 0 (coefsOf (D l) X)) :
    ∀ i, Input (l := l) (S2795.Red.Gen.digits CosetNTT.P (D l) X) 0 i s := by
  rw [CosetNTT.coefsOf_eq] at h
  exact initial _ h

/-- Count the carry iterations, including the wrap at the end of the slab. -/
def carries (m : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => carries m n + (reverseAdvance m (reverseIndex m n)).2

theorem carries_pairs (m n : Nat) : carries (m+1) (2*n) = 2*n + carries m n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have even : reverseIndex (m+1) (2*n) = reverseIndex m n := by
      rw [reverseIndex, Nat.mul_mod_right, Nat.mul_div_cancel_left _ (by decide),zero_mul,zero_add]
    have odd : reverseIndex (m+1) (2*n+1) = 2^m + reverseIndex m n := by
      rw [reverseIndex, show (2*n+1)%2 = 1 by omega, show (2*n+1)/2 = n by omega, one_mul]
    have lt := reverseIndex_lt m n
    rw [Nat.mul_succ, carries, carries, ih, even, odd, reverseAdvance,
      if_pos lt, reverseAdvance, if_neg (by omega), Nat.add_sub_cancel_left]
    conv_rhs => rw [carries]
    dsimp only
    omega

theorem carries_full (m : Nat) : carries m (2^m) + 1 = 2*2^m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ', carries_pairs]; omega

theorem budget_eq (l : Fin 4) (j later n : Nat) :
    budget l j later n = min n (D l) * (6 + if j = 0 then 30 else later) +
      (n - D l) * 11 + 4*carries (logLength l) n + 2*n := by
  induction n with
  | zero => simp [budget,carries]
  | succ i ih =>
    rw [budget,ih,carries]
    unfold price rev
    by_cases h : i < D l
    · rw [if_pos h,min_eq_left h.le,min_eq_left h, Nat.succ_mul i]
      omega
    · rw [if_neg h,min_eq_right (by omega : D l ≤ i),min_eq_right (by omega : D l ≤ i+1)]
      omega

theorem budget_full (l : Fin 4) (j later : Nat) :
    budget l j later (size l) = D l * (6 + if j = 0 then 30 else later) +
      (size l - D l) * 11 + (10*size l - 4) := by
  have eq := carries_full (logLength l)
  rw [← size_eq] at eq
  rw [budget_eq, min_eq_right (dBound l).2]
  omega

end ShrincsGolfCandidate.S2769.Machine.Ntt.Prep

namespace ShrincsGolfCandidate.S2769.Machine.Ntt
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base

open TreeField
open Pass (w)
open CosetNTT.Clip (D)
open CosetNTT (size)

def transformSteps (l : Fin 4) (j : Nat) :=
  13 + Prep.budget l j 110 (size l) + ditSteps l
def transformCycles (l : Fin 4) (j : Nat) :=
  13 + Prep.budget l j 167 (size l) + ditCycles l

abbrev transformRegs : List Reg := [.x3,.x4,.x5,.x6,.x9,.x10,.x11,.x12,.x13,.x14,.x15,
    .x16,.x17,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27,.x28,.x29,.x30,.x31]

/-- One complete invocation of the shared transform. Coset zero consumes
packed coefficients. Later calls use the saved limbs from the previous call.
The output includes that same invariant for the next coset. -/
theorem transform_run {image : Image} {entry : Word} (hc : CodeAt image entry code)
    {l : Fin 4} (a : CosetNTT.Clip.Coef l) (j : Fin (CosetNTT.cosets l))
    {s : MachineState} {ro : Nat} (pc : s.pc = entry)
    (base : s.getReg .x8 = w ro) (load : Prep.Loaded ro s)
    (len : s.getReg .x10 = w (size l)) (count : s.getReg .x11 = w (D l))
    (coset : s.getReg .x12 = w j) (table : s.getReg .x13 = w (ro+twiddleOffset))
    (src : ∀ i, Prep.Input a j i s) :
    ∃ t, Steps image s (transformSteps l j) (transformCycles l j) t ∧
      t.pc = (s.getReg .x1 &&& ~~~1#64) ∧ RegsPreserved transformRegs s t ∧
      MemEqOutside (Prep.frame l) s t ∧
      (∀ i, Prep.Input a (j.val+1) i t) ∧
      ∀ x : CosetNTT.Pos l, (CosetNTT.place x).1 = j →
        cellLimbs t (w (Pass.ptr (CosetNTT.place x).2)) = packedWords (CosetNTT.Clip.start a x).val := by
  obtain ⟨u,su,up,idx,ur,um,fix,cur⟩ := Prep.setup hc pc base load len count coset table
  have hj : j.val < 2^64 := j.isLt.trans_le (by fin_cases l <;> decide)
  obtain ⟨v,uv,vp,vr,vm,_,_,done,_⟩ :=
    Prep.loop hc hj fix cur (fun i => (src i).same um) up idx _ le_rfl
  rw [if_neg (by omega)] at vp
  have f := fix.keep vr vm
  have prep : Prepared a j v := by
    intro k
    have digit := (done k k.isLt).1
    unfold Prep.value at digit
    rw [dif_pos k.isLt] at digit
    exact digit
  obtain ⟨t,vt,tp,tr,tm,out⟩ := dit_run hc a j vp f.len f.work f.table f.loaded.tables
    f.mask f.recip f.hi f.corr prep
  rw [vr _ (by decide),ur _ (by decide)] at tp
  have rv : RegsPreserved transformRegs s v := ur.trans vr (by decide) (by decide)
  refine ⟨t,(su.trans uv).trans vt,tp,rv.trans tr (by decide) (by decide),?_,?_,out⟩
  · intro p h
    exact (tm p (fun q hq => h q (List.mem_cons_of_mem _ hq))).trans ((vm p h).trans (um p))
  · intro i hi
    rw [if_neg (by omega), Nat.add_sub_cancel]
    obtain ⟨dc,ds⟩ := Prep.dBound l
    have keep := cell_preserved (a := Prep.coef i) (by unfold Prep.coef coefBase MEMORY_BYTES; omega) tm
      (by simp [Pass.slab,Prep.coef,coefBase]; omega)
    simpa only [Prep.Digit,cellLimbs,w,keep] using (done i (hi.trans_le ds)).2 hi

/-- Core cycles from entry through return, excluding the caller and scatter. -/
theorem transform_cycles (l : Fin 4) (j : Nat) :
    transformCycles l j = if j = 0 then (![347783,774629,347133,348358] : Fin 4 → Nat) l
      else (![389705,860528,385493,393431] : Fin 4 → Nat) l := by
  rw [transformCycles, Prep.budget_full]
  by_cases h : j = 0 <;> simp only [h, ↓reduceIte] <;> fin_cases l <;> decide

end ShrincsGolfCandidate.S2769.Machine.Ntt
