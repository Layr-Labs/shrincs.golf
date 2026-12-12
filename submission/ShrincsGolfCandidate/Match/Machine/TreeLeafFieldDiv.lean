import ShrincsGolfCandidate.Match.Machine.TreeLeafFieldPoly

/-! # Lane F, part 2: the long division loops of `coefs` -/

namespace ShrincsGolfCandidate.S2769.Machine.FieldRun

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

/-! ### Arithmetic -/

/-- One limb as two half limbs. -/
theorem half_math (r w : Nat) : (r * 2 ^ 64 + w) % P_F = ((r * 2 ^ 32 + w / 2 ^ 32) % P_F * 2 ^ 32 + w % 2 ^ 32) % P_F ∧
    (r * 2 ^ 64 + w) / P_F = (r * 2 ^ 32 + w / 2 ^ 32) / P_F * 2 ^ 32 + ((r * 2 ^ 32 + w / 2 ^ 32) % P_F * 2 ^ 32 + w % 2 ^ 32) / P_F := by
  have hP : 0 < P_F := by norm_num [P_F]
  have e : r * 2 ^ 64 + w = (r * 2 ^ 32 + w / 2 ^ 32) % P_F * 2 ^ 32 + w % 2 ^ 32 + P_F * ((r * 2 ^ 32 + w / 2 ^ 32) / P_F * 2 ^ 32) := by
    have h1 := Nat.div_add_mod (r * 2 ^ 32 + w / 2 ^ 32) P_F
    have h2 := Nat.div_add_mod w (2 ^ 32)
    generalize (r * 2 ^ 32 + w / 2 ^ 32) / P_F = a at *
    generalize (r * 2 ^ 32 + w / 2 ^ 32) % P_F = c at *
    rw [← Nat.mul_assoc]
    generalize P_F * a = d at *
    omega
  constructor
  · conv_lhs => rw [e, Nat.add_mul_mod_self_left]
  · conv_lhs => rw [e, Nat.add_mul_div_left _ _ hP, Nat.add_comm]

theorem half_lt {r c : Nat} (hr : r < P_F) (hc : c < 2 ^ 32) : (r * 2 ^ 32 + c) / P_F < 2 ^ 32 :=
  Nat.div_lt_of_lt_mul (by simp only [P_F] at *; omega)

/-- One limb of a long division of `Y` by `P_F`. -/
theorem limb_math (Y : Nat) : (Y / 2 ^ 64 % P_F * 2 ^ 64 + Y % 2 ^ 64) % P_F = Y % P_F ∧
    BitVec.ofNat 64 ((Y / 2 ^ 64 % P_F * 2 ^ 64 + Y % 2 ^ 64) / P_F) = BitVec.ofNat 64 (Y / P_F) := by
  have hP : 0 < P_F := by norm_num [P_F]
  have e : Y = Y / 2 ^ 64 % P_F * 2 ^ 64 + Y % 2 ^ 64 + P_F * (Y / 2 ^ 64 / P_F * 2 ^ 64) := by
    have h1 := Nat.div_add_mod (Y / 2 ^ 64) P_F
    generalize Y / 2 ^ 64 / P_F = a at *
    generalize Y / 2 ^ 64 % P_F = c at *
    rw [← Nat.mul_assoc]
    generalize P_F * a = d at *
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

theorem small_lt {c : Nat} (h : c < 2 ^ 32) : c < P_F := lt_trans h (by norm_num [P_F])

theorem cf_limb {image : Image} {b p : Word} (hm : CodeAt image b mulmodC) (hc : CodeAt image p CODE_coefs) (hp : p = b + FIELD_coefs)
    (r w j : Nat) (hr : r < P_F) (hw : w < 2 ^ 64) (hj : j < 52) (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 54))
    (h21 : s.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * j)) (h18 : s.getReg .x18 = 0x4000#64) (h13 : s.getReg .x13 = BitVec.ofNat 64 (2 ^ 32))
    (h15 : s.getReg .x15 = 0#64) (h16 : s.getReg .x16 = 0#64) (hA : NatRegs s .x10 .x11 .x12 r)
    (hn : s.getMem (BitVec.ofNat 64 (0x4000 + 8 * j)) = BitVec.ofNat 64 w) :
    ∃ t, Steps image s 111 159 t ∧ t.pc = p + BitVec.ofNat 64 (4 * if j = 0 then 65 else 54) ∧ RegsPreserved limbClob s t ∧
      t.getMem (BitVec.ofNat 64 (0x4000 + 8 * j)) = BitVec.ofNat 64 ((r * 2 ^ 64 + w) / P_F) ∧
      (∀ m, m ≠ BitVec.ofNat 64 (0x4000 + 8 * j) → t.getMem m = s.getMem m) ∧ (∀ i, j = i + 1 → t.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * i)) ∧
      NatRegs t .x10 .x11 .x12 ((r * 2 ^ 64 + w) % P_F) := by
  have hAd : accessValid (BitVec.ofNat 64 (0x4000 + 8 * j)) 8 = true := accessValid_of_align8 (by omega) (by simp only [MEMORY_BYTES]; omega)
  have hhi : w / 2 ^ 32 < 2 ^ 32 := by omega
  have hlo : w % 2 ^ 32 < 2 ^ 32 := by omega
  have hP : 0 < P_F := by norm_num [P_F]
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
  have v3 : (cfSymL2.res.st.toState t2 q3).getReg .x23 = BitVec.ofNat 64 ((r * 2 ^ 32 + w / 2 ^ 32) / P_F) <<< 32 ∧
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
  have hq : BitVec.ofNat 64 ((r * 2 ^ 32 + w / 2 ^ 32) / P_F) <<< 32 ||| BitVec.ofNat 64 (((r * 2 ^ 32 + w / 2 ^ 32) % P_F * 2 ^ 32 + w % 2 ^ 32) / P_F) =
      BitVec.ofNat 64 ((r * 2 ^ 64 + w) / P_F) := by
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
      s.getReg .x15 = 0#64 → s.getReg .x16 = 0#64 → NatRegs s .x10 .x11 .x12 (X / 2 ^ (64 * (j + 1)) % P_F) → Lims s (j + 1) X →
      ∃ t, Steps image s (111 * (j + 1)) (159 * (j + 1)) t ∧ t.pc = p + BitVec.ofNat 64 (4 * 65) ∧ RegsPreserved limbClob s t ∧
        Lims t (j + 1) (X / P_F) ∧ MemEqOutside [(0x4000, 0x4000 + 8 * (j + 1))] s t ∧ NatRegs t .x10 .x11 .x12 (X % P_F) := by
  have hP : 0 < P_F := by norm_num [P_F]
  -- one turn, with its meaning for `X`
  have key : ∀ j < n, ∀ s : MachineState, s.pc = p + BitVec.ofNat 64 (4 * 54) →
      s.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * j) → s.getReg .x18 = 0x4000#64 → s.getReg .x13 = BitVec.ofNat 64 (2 ^ 32) →
      s.getReg .x15 = 0#64 → s.getReg .x16 = 0#64 → NatRegs s .x10 .x11 .x12 (X / 2 ^ (64 * (j + 1)) % P_F) → Lims s (j + 1) X →
      ∃ t, Steps image s 111 159 t ∧ t.pc = p + BitVec.ofNat 64 (4 * if j = 0 then 65 else 54) ∧ RegsPreserved limbClob s t ∧
        t.getMem (BitVec.ofNat 64 (0x4000 + 8 * j)) = BitVec.ofNat 64 (X / P_F / 2 ^ (64 * j)) ∧
        (∀ m, m ≠ BitVec.ofNat 64 (0x4000 + 8 * j) → t.getMem m = s.getMem m) ∧ (∀ i, j = i + 1 → t.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * i)) ∧
        NatRegs t .x10 .x11 .x12 (X / 2 ^ (64 * j) % P_F) := by
    intro j hj s hpc h21 h18 h13 h15 h16 hA hL
    have hY : X / 2 ^ (64 * (j + 1)) = X / 2 ^ (64 * j) / 2 ^ 64 := by rw [Nat.div_div_eq_div_mul, ← pow_add]; rfl
    have hY2 : X / P_F / 2 ^ (64 * j) = X / 2 ^ (64 * j) / P_F := by rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]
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
      t.getReg .x19 = BitVec.ofNat 64 (A + 32 * (k + 1)) ∧ Lims t n (X / P_F) ∧ NodeAt t (BitVec.ofNat 64 (A + 32 * k)) (BitVec.ofNat 129 (X % P_F)) ∧
      MemEqOutside [(0x4000, 0x41a0), (A + 32 * k, A + 32 * (k + 1))] s t := by
  have hP : 0 < P_F := by norm_num [P_F]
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

theorem coefsOf_length : ∀ n X, (coefsOf n X).length = n
  | 0, _ => rfl
  | n + 1, X => by rw [coefsOf, List.length_cons, coefsOf_length n]

theorem coefsOf_getD : ∀ n X i, i < n → (coefsOf n X).getD i 0 = X / P_F ^ i % P_F
  | n + 1, X, 0, _ => by simp [coefsOf]
  | n + 1, X, i + 1, h => by
    rw [coefsOf, List.getD_cons_succ, coefsOf_getD n _ i (by omega), Nat.div_div_eq_div_mul, ← pow_succ']

/-- The digits `k, ..., N - 1`. -/
theorem cf_digs {image : Image} {b p : Word} (hm : CodeAt image b mulmodC) (hc : CodeAt image p CODE_coefs) (hp : p = b + FIELD_coefs)
    (n A N : Nat) (hn0 : 1 ≤ n) (hn : n ≤ 52) (hA8 : A % 8 = 0) (hA1 : 0x41a0 ≤ A) (hA2 : A + 808 ≤ 0x200000) (hN : N ≤ 25) :
    ∀ d k X, k + d + 1 = N → ∀ s : MachineState, s.pc = p + BitVec.ofNat 64 (4 * 46) → s.getReg .x9 = BitVec.ofNat 64 (0x4000 + 8 * (n - 1)) →
      s.getReg .x18 = 0x4000#64 → s.getReg .x19 = BitVec.ofNat 64 (A + 32 * k) → s.getReg .x20 = BitVec.ofNat 64 (A + 32 * N) → X < 2 ^ (64 * n) → Lims s n X →
      ∃ t, Steps image s ((111 * n + 13) * (d + 1)) ((159 * n + 13) * (d + 1)) t ∧ t.pc = p + BitVec.ofNat 64 (4 * 70) ∧ RegsPreserved digClob s t ∧
        (∀ i < d + 1, NodeAt t (BitVec.ofNat 64 (A + 32 * (k + i))) (BitVec.ofNat 129 (X / P_F ^ i % P_F))) ∧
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
    obtain ⟨u, su, pu, ru, nu, mu⟩ := ih (k + 1) (X / P_F) (by omega) t pt ((rt _ (by decide)).trans h9) ((rt _ (by decide)).trans h18) et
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

/-! ### 32-bit `lwu`/`sw` long division loop for keygen (VM-safe, `n ≤ 52`) -/

def divL1KgC : List (BitVec 32) := [0x000ae703#32]
def divL2KgC : List (BitVec 32) := [0x011aa023#32, 0xffca8a93#32, 0xff2af8e3#32]
def divStoreKgC : List (BitVec 32) := [0x00a9b023#32, 0x00b9b423#32, 0x00c9b823#32, 0x02098993#32, 0xfb49eee3#32]

private def cfDecBrKg : List (BitVec 32) := divL2KgC.drop 1
shrincs_block cfSymDecBrKg := symRun {} cfDecBrKg 0x1000#64 10
private theorem cfIndDecBrKg : allPcIndep cfDecBrKg = true := rfl

private theorem decode_lwu_x14_x21 : decodeInstruction 0x000ae703#32 = some (.base (.LWU .x14 .x21 0#12)) := rfl
private theorem decode_sw_x21_x17 : decodeInstruction 0x011aa023#32 = some (.base (.SW .x21 .x17 0#12)) := rfl

private theorem step_lwu_x14_safe {image : Image} {s : MachineState}
    (hf : fetch image s = some (.base (.LWU .x14 .x21 0#12)))
    (hv : safeAccessValid (s.getReg .x21) 4 = true) :
    SafeSteps image s 1 1 ((s.setReg .x14 ((s.getWord32 (s.getReg .x21)).zeroExtend 64)).setPC (s.pc + 4#64)) := by
  have haddr : s.getReg .x21 + signExtend12 0#12 = s.getReg .x21 := by rw [show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hs : ordinaryStep s (.base (.LWU .x14 .x21 0#12)) =
      some ((s.setReg .x14 ((s.getWord32 (s.getReg .x21)).zeroExtend 64)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, haddr, safeAccessValid_accessValid hv, execInstrBr]
  exact SafeSteps.step hf hs (by simpa [SafeInstr, memAccess, haddr] using safeAccessValid_safeWord hv) (SafeSteps.refl _)

private theorem step_sw_x17_safe {image : Image} {s : MachineState}
    (hf : fetch image s = some (.base (.SW .x21 .x17 0#12)))
    (hv : safeAccessValid (s.getReg .x21) 4 = true) :
    SafeSteps image s 1 1 ((s.setWord32 (s.getReg .x21) ((s.getReg .x17).truncate 32)).setPC (s.pc + 4#64)) := by
  have haddr : s.getReg .x21 + signExtend12 0#12 = s.getReg .x21 := by rw [show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hs : ordinaryStep s (.base (.SW .x21 .x17 0#12)) =
      some ((s.setWord32 (s.getReg .x21) ((s.getReg .x17).truncate 32)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, haddr, safeAccessValid_accessValid hv, execInstrBr]
  exact SafeSteps.step hf hs (by simpa [SafeInstr, memAccess, haddr] using safeAccessValid_safeWord hv) (SafeSteps.refl _)

private theorem alignToDword_lo_kg (j : Nat) (hj : j < 52) :
    alignToDword (BitVec.ofNat 64 (0x4000 + 8 * j)) = BitVec.ofNat 64 (0x4000 + 8 * j) ∧
    (byteOffset (BitVec.ofNat 64 (0x4000 + 8 * j))) / 4 = 0 :=
  (by decide +kernel : ∀ j < 52,
    alignToDword (BitVec.ofNat 64 (0x4000 + 8 * j)) = BitVec.ofNat 64 (0x4000 + 8 * j) ∧
    (byteOffset (BitVec.ofNat 64 (0x4000 + 8 * j))) / 4 = 0) j hj

private theorem alignToDword_hi_kg (j : Nat) (hj : j < 52) :
    alignToDword (BitVec.ofNat 64 (0x4000 + 8 * j + 4)) = BitVec.ofNat 64 (0x4000 + 8 * j) ∧
    (byteOffset (BitVec.ofNat 64 (0x4000 + 8 * j + 4))) / 4 = 1 :=
  (by decide +kernel : ∀ j < 52,
    alignToDword (BitVec.ofNat 64 (0x4000 + 8 * j + 4)) = BitVec.ofNat 64 (0x4000 + 8 * j) ∧
    (byteOffset (BitVec.ofNat 64 (0x4000 + 8 * j + 4))) / 4 = 1) j hj

private theorem getReg_setWord32 (s : MachineState) (a : Word) (v : BitVec 32) (r : Reg) :
    (s.setWord32 a v).getReg r = s.getReg r := by
  cases r <;> rfl

def limbClobKg : List Reg := [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x14, .x17, .x21, .x28, .x29, .x30, .x31]

theorem lwu4_ofNat {w : Nat} (hw : w < 2 ^ 64) : (UnOp.ld .wu 4).eval (BitVec.ofNat 64 w) = BitVec.ofNat 64 (w / 2 ^ 32) := by
  unfold UnOp.eval LoadKind.fromWord extractWord32
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

private theorem mask32_tb : ∀ k < 64, Nat.testBit 4294967295 k = decide (k < 32) := by decide

theorem lwu0_replace_hi {w q : Nat} :
    (UnOp.ld .wu 0).eval (replaceWord32 (BitVec.ofNat 64 w) 1 ((BitVec.ofNat 64 q).truncate 32)) = BitVec.ofNat 64 (w % 2 ^ 32) := by
  unfold UnOp.eval LoadKind.fromWord extractWord32 replaceWord32
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
    BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
  by_cases h32 : i < 32
  · rw [Nat.testBit_mod_two_pow]; simp [h32, hi]
  · rw [Nat.testBit_mod_two_pow]; simp [h32]

theorem replace_lo_hi {w q1 q0 : Nat} (hq0 : q0 < 2 ^ 32) :
    replaceWord32 (replaceWord32 (BitVec.ofNat 64 w) 1 ((BitVec.ofNat 64 q1).truncate 32)) 0 ((BitVec.ofNat 64 q0).truncate 32) =
      BitVec.ofNat 64 (q1 * 2 ^ 32 + q0) := by
  unfold replaceWord32
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.truncate, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and, Nat.one_mul, Nat.zero_mul, Nat.sub_zero,
    Nat.not_lt_zero, decide_false, Bool.not_false]
  rw [mask32_tb i hi]
  by_cases h32 : i < 32
  · simp only [h32, decide_true, Bool.not_true, Bool.and_false, Bool.false_or, Bool.true_and]
    rw [Nat.mul_comm, Nat.two_pow_add_eq_or_of_lt hq0, Nat.testBit_or, Nat.testBit_two_pow_mul]
    simp [show ¬ (32 ≤ i) by omega]
  · have hge : 32 ≤ i := by omega
    have hlt : i - 32 < 64 := by omega
    have hlt32 : i - 32 < 32 := by omega
    rw [mask32_tb (i - 32) hlt]
    simp only [h32, hlt32, hlt, decide_false, decide_true, Bool.false_and, Bool.or_false, Bool.not_false,
      Bool.and_true, Bool.not_true, Bool.and_false, Bool.false_or, Bool.true_and]
    rw [Nat.mul_comm, Nat.two_pow_add_eq_or_of_lt hq0, Nat.testBit_or, Nat.testBit_two_pow_mul,
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hq0 (Nat.pow_le_pow_right (by decide) hge))]
    simp [hge]

structure DivBodyKg (image : Image) (b p : Word) : Prop where
  hp4 : p.toNat % 4 = 0
  l1 : CodeAt image (p + BitVec.ofNat 64 (4 * 8)) divL1KgC
  c1 : CallAt image (p + BitVec.ofNat 64 (4 * 9)) b
  l2 : CodeAt image (p + BitVec.ofNat 64 (4 * 10)) divL2KgC
  st : CodeAt image (p + BitVec.ofNat 64 (4 * 13)) divStoreKgC

private theorem cf_half_kg {image : Image} {b p : Word} (hm : CodeAt image b mulmodC) (hc : DivBodyKg image b p)
    (r c j hi : Nat) (hr : r < P_F) (hc32 : c < 2 ^ 32) (hj : j < 52) (hhi : hi < 2)
    (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 8))
    (h21 : s.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * j + 4 * hi))
    (h18 : s.getReg .x18 = 0x4000#64) (h13 : s.getReg .x13 = BitVec.ofNat 64 (2 ^ 32))
    (h15 : s.getReg .x15 = 0#64) (h16 : s.getReg .x16 = 0#64) (hA : NatRegs s .x10 .x11 .x12 r)
    (hval : (s.getWord32 (BitVec.ofNat 64 (0x4000 + 8 * j + 4 * hi))).zeroExtend 64 = BitVec.ofNat 64 c) :
    ∃ t, SafeSteps image s 55 79 t ∧
      t.pc = p + BitVec.ofNat 64 (4 * if j = 0 ∧ hi = 0 then 13 else 8) ∧
      RegsPreserved limbClobKg s t ∧
      t.getMem (BitVec.ofNat 64 (0x4000 + 8 * j)) =
        replaceWord32 (s.getMem (BitVec.ofNat 64 (0x4000 + 8 * j))) hi ((BitVec.ofNat 64 ((r * 2 ^ 32 + c) / P_F)).truncate 32) ∧
      (∀ m, m ≠ BitVec.ofNat 64 (0x4000 + 8 * j) → t.getMem m = s.getMem m) ∧
      (hi = 1 → t.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * j)) ∧
      (∀ i, hi = 0 → j = i + 1 → t.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * i + 4)) ∧
      NatRegs t .x10 .x11 .x12 ((r * 2 ^ 32 + c) % P_F) := by
  have hMB : MEMORY_BYTES = 2 ^ 24 := rfl
  have hAv : safeAccessValid (BitVec.ofNat 64 (0x4000 + 8 * j + 4 * hi)) 4 = true :=
    safeAccessValid_of_nat _ 4 (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold VM_LO; omega))
  have hAlW : alignToDword (BitVec.ofNat 64 (0x4000 + 8 * j + 4 * hi)) = BitVec.ofNat 64 (0x4000 + 8 * j) ∧
      (byteOffset (BitVec.ofNat 64 (0x4000 + 8 * j + 4 * hi))) / 4 = hi := by
    rcases (show hi = 0 ∨ hi = 1 by omega) with rfl | rfl
    · simpa using alignToDword_lo_kg j hj
    · simpa using alignToDword_hi_kg j hj
  have hfL : fetch image s = some (.base (.LWU .x14 .x21 0#12)) := by
    rw [CodeAt.fetch_at hc.l1 0 0x000ae703#32 rfl s (hpc.trans (BitVec.add_zero _).symm), decode_lwu_x14_x21]
  have s1 := step_lwu_x14_safe hfL (by rw [h21]; exact hAv)
  set t1 := (s.setReg .x14 ((s.getWord32 (s.getReg .x21)).zeroExtend 64)).setPC (s.pc + 4#64) with ht1
  have p1 : t1.pc = p + BitVec.ofNat 64 (4 * 9) := by change s.pc + 4#64 = _; rw [hpc, BitVec.add_assoc]; rfl
  have r1 : RegsPreserved [.x14] s t1 := fun r hr => by
    rw [ht1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by intro h; subst h; simp at hr)]
  have v1 : t1.getReg .x14 = BitVec.ofNat 64 c := by
    rw [ht1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), h21]; exact hval
  have m1 : ∀ m, t1.getMem m = s.getMem m := fun m => by rw [ht1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  obtain ⟨wJ1, offJ1, hcJ1, hdJ1, htJ1⟩ := hc.c1
  have hf1 : fetch image t1 = some (.base (.JAL .x1 offJ1)) := by
    rw [CodeAt.fetch_at hcJ1 0 wJ1 rfl t1 (p1.trans (BitVec.add_zero _).symm), hdJ1]
  obtain ⟨t2, s2, p2, r2, m2, v2, u2⟩ := mmCall_safe hm hf1 (by rw [p1]; exact htJ1)
    (by rw [p1, BitVec.add_assoc]; exact ret_align hc.hp4 10) r (2 ^ 32) c hr le_rfl (small_lt hc32) (fun _ => hc32)
    ⟨(r1 _ (by decide)).trans hA.1, (r1 _ (by decide)).trans hA.2.1, (r1 _ (by decide)).trans hA.2.2⟩ ((r1 _ (by decide)).trans h13)
    (small_regs hc32 v1 ((r1 _ (by decide)).trans h15) ((r1 _ (by decide)).trans h16))
  rw [p1, BitVec.add_assoc] at p2
  have r12 : RegsPreserved limbClobKg s t2 := r1.trans r2 (by decide) (by decide)
  have t2_21 : t2.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * j + 4 * hi) := (r2 .x21 (by decide)).trans ((r1 .x21 (by decide)).trans h21)
  have hfS : fetch image t2 = some (.base (.SW .x21 .x17 0#12)) := by
    rw [CodeAt.fetch_at hc.l2 0 0x011aa023#32 rfl t2 (p2.trans (BitVec.add_zero _).symm), decode_sw_x21_x17]
  have s3 := step_sw_x17_safe hfS (by rw [t2_21]; exact hAv)
  set t3 := (t2.setWord32 (t2.getReg .x21) ((t2.getReg .x17).truncate 32)).setPC (t2.pc + 4#64) with ht3
  have p3 : t3.pc = p + BitVec.ofNat 64 (4 * 11) := by change t2.pc + 4#64 = _; rw [p2, BitVec.add_assoc]; rfl
  have r3 : ∀ r, t3.getReg r = t2.getReg r := fun r => by rw [ht3, MachineState.getReg_setPC, getReg_setWord32]
  have m3_eq : t3.getMem (BitVec.ofNat 64 (0x4000 + 8 * j)) =
      replaceWord32 (s.getMem (BitVec.ofNat 64 (0x4000 + 8 * j))) hi ((BitVec.ofNat 64 ((r * 2 ^ 32 + c) / P_F)).truncate 32) := by
    rw [ht3, MachineState.getMem_setPC, MachineState.setWord32, t2_21, hAlW.1, hAlW.2, u2,
        MachineState.getMem_setMem_eq, m2, m1]
  have m3_ne : ∀ m, m ≠ BitVec.ofNat 64 (0x4000 + 8 * j) → t3.getMem m = s.getMem m := fun m hm => by
    rw [ht3, MachineState.getMem_setPC, MachineState.setWord32, t2_21, hAlW.1,
        MachineState.getMem_setMem_ne hm, m2, m1]
  have hDecBr : CodeAt image (p + BitVec.ofNat 64 (4 * 11)) cfDecBrKg := by
    have h := CodeAt.sub hc.l2 1 2 (by decide)
    rw [BitVec.add_assoc] at h
    exact h
  have s4 := symRun_safe_reloc cfSymDecBrKg cfIndDecBrKg hDecBr t3 p3 (by simp [Result.obligsSafe, cfSymDecBrKg.res, Oblig.allSafe])
  have e21 : t3.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * j + 4 * hi) := (r3 .x21).trans t2_21
  have e18 : t3.getReg .x18 = 0x4000#64 := (r3 .x18).trans ((r12 .x18 (by decide)).trans h18)
  have eg : (BitVec.ofNat 64 (0x4000 + 8 * j + 4 * hi) + 18446744073709551612#64).toNat = 0x4000 + 8 * j + 4 * hi - 4 := by
    simp only [wadd, wof]; omega
  refine ⟨_, (((s1.trans s2).trans s3).trans s4).of_eq rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [SymState.toState_pc, cfSymDecBrKg.res, E.eval, BinOp.eval, CmpOp.eval, e21, e18, bv_uge_eq, eg, decide_eq_true_eq]
    rw [show (0x4000#64 : Word).toNat = 0x4000 from rfl]
    by_cases h0 : j = 0 ∧ hi = 0
    · rw [if_pos h0, if_neg (by omega)]
      exact bv_reloc_off p _ _ _ (by decide)
    · rw [if_neg h0, if_pos (by omega)]
      exact bv_reloc_off p _ _ _ (by decide)
  · exact (r12.trans (show RegsPreserved [] t2 t3 from fun r _ => r3 r) (fun _ h => h) (by decide)).trans
      (SymState.regsPreserved (clob := [.x21]) rfl t3 _) (fun _ h => h) (by decide)
  · rw [SymState.memEq_of_nil rfl t3 _]; exact m3_eq
  · intro m hm; rw [SymState.memEq_of_nil rfl t3 _]; exact m3_ne m hm
  · intro h1; subst h1
    simp only [SymState.toState_getReg, cfSymDecBrKg.res, RegFile.get, E.eval, BinOp.eval, e21]
    apply BitVec.eq_of_toNat_eq; rw [eg, wof]; omega
  · intro i h0 hji; subst h0; subst hji
    simp only [SymState.toState_getReg, cfSymDecBrKg.res, RegFile.get, E.eval, BinOp.eval, e21]
    apply BitVec.eq_of_toNat_eq; rw [eg, wof]; omega
  · refine ⟨?_, ?_, ?_⟩ <;> simp only [SymState.toState_getReg, cfSymDecBrKg.res, RegFile.get, E.eval, r3]
    · exact v2.1
    · exact v2.2.1
    · exact v2.2.2

theorem cf_limb_kg_safe {image : Image} {b p : Word} (hm : CodeAt image b mulmodC) (hc : DivBodyKg image b p)
    (r w j : Nat) (hr : r < P_F) (hw : w < 2 ^ 64) (hj : j < 52) (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 8))
    (h21 : s.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * j + 4)) (h18 : s.getReg .x18 = 0x4000#64) (h13 : s.getReg .x13 = BitVec.ofNat 64 (2 ^ 32))
    (h15 : s.getReg .x15 = 0#64) (h16 : s.getReg .x16 = 0#64) (hA : NatRegs s .x10 .x11 .x12 r)
    (hn : s.getMem (BitVec.ofNat 64 (0x4000 + 8 * j)) = BitVec.ofNat 64 w) :
    ∃ t, SafeSteps image s 110 158 t ∧ t.pc = p + BitVec.ofNat 64 (4 * if j = 0 then 13 else 8) ∧ RegsPreserved limbClobKg s t ∧
      t.getMem (BitVec.ofNat 64 (0x4000 + 8 * j)) = BitVec.ofNat 64 ((r * 2 ^ 64 + w) / P_F) ∧
      (∀ m, m ≠ BitVec.ofNat 64 (0x4000 + 8 * j) → t.getMem m = s.getMem m) ∧ (∀ i, j = i + 1 → t.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * i + 4)) ∧
      NatRegs t .x10 .x11 .x12 ((r * 2 ^ 64 + w) % P_F) := by
  have hP : 0 < P_F := by norm_num [P_F]
  have hhi : w / 2 ^ 32 < 2 ^ 32 := by omega
  have hlo : w % 2 ^ 32 < 2 ^ 32 := by omega
  have hAl1 := alignToDword_hi_kg j hj
  have hval1 : (s.getWord32 (BitVec.ofNat 64 (0x4000 + 8 * j + 4 * 1))).zeroExtend 64 = BitVec.ofNat 64 (w / 2 ^ 32) := by
    rw [show 0x4000 + 8 * j + 4 * 1 = 0x4000 + 8 * j + 4 by omega, MachineState.getWord32, hAl1.1, hAl1.2, hn]
    exact lwu4_ofNat hw
  obtain ⟨u, su, pu, ru, mu_eq, mu_ne, u21, -, vu⟩ := cf_half_kg hm hc r (w / 2 ^ 32) j 1 hr hhi hj (by omega) s hpc h21 h18 h13 h15 h16 hA hval1
  rw [if_neg (by omega)] at pu
  have hAl0 := alignToDword_lo_kg j hj
  have hval0 : (u.getWord32 (BitVec.ofNat 64 (0x4000 + 8 * j + 4 * 0))).zeroExtend 64 = BitVec.ofNat 64 (w % 2 ^ 32) := by
    rw [show 0x4000 + 8 * j + 4 * 0 = 0x4000 + 8 * j by omega, MachineState.getWord32, hAl0.1, hAl0.2, mu_eq, hn]
    exact lwu0_replace_hi
  obtain ⟨t, st, pt, rt, mt_eq, mt_ne, -, t21, vt⟩ := cf_half_kg hm hc _ (w % 2 ^ 32) j 0 (Nat.mod_lt _ hP) hlo hj (by omega) u pu
    (by simpa using u21 rfl) ((ru .x18 (by decide)).trans h18) ((ru .x13 (by decide)).trans h13)
    ((ru .x15 (by decide)).trans h15) ((ru .x16 (by decide)).trans h16) vu hval0
  rw [← (half_math r w).1] at vt
  refine ⟨t, (su.trans st).of_eq rfl rfl, ?_, ru.trans rt (fun _ h => h) (fun _ h => h), ?_, fun m hm => (mt_ne m hm).trans (mu_ne m hm), fun i hi => t21 i rfl hi, vt⟩
  · simpa using pt
  · rw [mt_eq, mu_eq, hn, (half_math r w).2]
    exact replace_lo_hi (half_lt (Nat.mod_lt _ hP) hlo)

theorem cf_limbs_kg_safe {image : Image} {b p : Word} (hm : CodeAt image b mulmodC) (hc : DivBodyKg image b p)
    (n X : Nat) (hn : n ≤ 52) : ∀ j < n, ∀ s : MachineState, s.pc = p + BitVec.ofNat 64 (4 * 8) →
      s.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * j + 4) → s.getReg .x18 = 0x4000#64 → s.getReg .x13 = BitVec.ofNat 64 (2 ^ 32) →
      s.getReg .x15 = 0#64 → s.getReg .x16 = 0#64 → NatRegs s .x10 .x11 .x12 (X / 2 ^ (64 * (j + 1)) % P_F) → Lims s (j + 1) X →
      ∃ t, SafeSteps image s (110 * (j + 1)) (158 * (j + 1)) t ∧ t.pc = p + BitVec.ofNat 64 (4 * 13) ∧ RegsPreserved limbClobKg s t ∧
        Lims t (j + 1) (X / P_F) ∧ MemEqOutside [(0x4000, 0x4000 + 8 * (j + 1))] s t ∧ NatRegs t .x10 .x11 .x12 (X % P_F) := by
  have hP : 0 < P_F := by norm_num [P_F]
  have key : ∀ j < n, ∀ s : MachineState, s.pc = p + BitVec.ofNat 64 (4 * 8) →
      s.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * j + 4) → s.getReg .x18 = 0x4000#64 → s.getReg .x13 = BitVec.ofNat 64 (2 ^ 32) →
      s.getReg .x15 = 0#64 → s.getReg .x16 = 0#64 → NatRegs s .x10 .x11 .x12 (X / 2 ^ (64 * (j + 1)) % P_F) → Lims s (j + 1) X →
      ∃ t, SafeSteps image s 110 158 t ∧ t.pc = p + BitVec.ofNat 64 (4 * if j = 0 then 13 else 8) ∧ RegsPreserved limbClobKg s t ∧
        t.getMem (BitVec.ofNat 64 (0x4000 + 8 * j)) = BitVec.ofNat 64 (X / P_F / 2 ^ (64 * j)) ∧
        (∀ m, m ≠ BitVec.ofNat 64 (0x4000 + 8 * j) → t.getMem m = s.getMem m) ∧ (∀ i, j = i + 1 → t.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * i + 4)) ∧
        NatRegs t .x10 .x11 .x12 (X / 2 ^ (64 * j) % P_F) := by
    intro j hj s hpc h21 h18 h13 h15 h16 hA hL
    have hY : X / 2 ^ (64 * (j + 1)) = X / 2 ^ (64 * j) / 2 ^ 64 := by rw [Nat.div_div_eq_div_mul, ← pow_add]; rfl
    have hY2 : X / P_F / 2 ^ (64 * j) = X / 2 ^ (64 * j) / P_F := by rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]
    have hl := hL j (by omega)
    rw [hY] at hA
    rw [hY2]
    generalize X / 2 ^ (64 * j) = Y at *
    have hw : BitVec.ofNat 64 Y = BitVec.ofNat 64 (Y % 2 ^ 64) := BitVec.eq_of_toNat_eq (by simp only [wof]; omega)
    obtain ⟨t, st, pt, rt, l1, l2, e, vt⟩ := cf_limb_kg_safe hm hc _ _ j (Nat.mod_lt _ hP) (Nat.mod_lt _ (by decide)) (by omega) s hpc h21 h18 h13 h15 h16 hA (hl.trans hw)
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

end ShrincsGolfCandidate.S2769.Machine.FieldRun
