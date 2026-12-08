import ShrincsGolfCandidate.S2795.Machine.UnpackBase

/-! # Lane U: the digits of the mixed-radix number, and the rejection test -/

namespace ShrincsGolfCandidate.S2795.Machine.UnpackU

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.LeafByteSpecs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.DivLimbs

set_option maxRecDepth 8000

/-! ### Numbers -/

/-- Product of the first `i` radices. -/
def preRad (i : Nat) : Nat := (smallRad.take i).prod
/-- Digits of `N`. -/
def dig (N i : Nat) : Nat := N / preRad i % smallRad.getD i 0

theorem decode_getD : ∀ (rs : List Nat) (v i : Nat), i < rs.length → (FracCodec.decode rs v).getD i 0 = v / (rs.take i).prod % rs.getD i 0
  | [], _, _, h => absurd h (by simp)
  | r :: rs, v, 0, _ => by simp
  | r :: rs, v, i + 1, h => by
    rw [FracCodec.decode_cons, List.getD_cons_succ, decode_getD rs (v / r) i (by simpa using h), List.take_succ_cons, List.prod_cons, List.getD_cons_succ,
      Nat.div_div_eq_div_mul]

theorem dig_eq (N : Nat) {i : Nat} (h : i < 180) : (FracCodec.decode smallRad N).getD i 0 = dig N i :=
  decode_getD _ _ _ (by rw [smallRad_length]; exact h)

theorem preRad_succ {i : Nat} (h : i < 180) : preRad (i + 1) = preRad i * smallRad.getD i 0 := by
  have h' : i < smallRad.length := by rw [smallRad_length]; exact h
  rw [preRad, preRad, List.take_add_one, List.getElem?_eq_getElem h', Option.toList_some, List.prod_append, List.prod_singleton,
    List.getD_eq_getElem _ _ h']

theorem dig_next (N : Nat) {i : Nat} (h : i < 180) : N / preRad i / smallRad.getD i 0 = N / preRad (i + 1) := by
  rw [preRad_succ h, Nat.div_div_eq_div_mul]

/-- Base radix (positions 0 and 1) of triple `k`. -/
def triRad (k : Nat) : Nat := if k < 45 then 140 else 70
/-- Third radix (position 2) of triple `k`. -/
def triRad2 (k : Nat) : Nat := if k < 44 then 140 else 70
/-- Combined radix product of triple `k`. -/
def triProd (k : Nat) : Nat := triRad k * triRad k * triRad2 k
theorem triRad_eq : ∀ k < 56, smallRad.getD (12 + 3 * k) 0 = triRad k ∧ smallRad.getD (12 + 3 * k + 1) 0 = triRad k ∧ smallRad.getD (12 + 3 * k + 2) 0 = triRad2 k := by
  decide +kernel
theorem headRad_pos : ∀ k < 12, 0 < smallRad.getD k 0 ∧ smallRad.getD k 0 < 2 ^ 32 := by decide +kernel
theorem smallRad_big : 2 ^ 1296 < 2 * smallRad.prod := by decide +kernel
theorem preRad_all : preRad 180 = smallRad.prod := by
  rw [preRad, List.take_of_length_le (by rw [smallRad_length])]

theorem div_mod_tri (x r r2 : Nat) (hr : 0 < r) (hr2 : 0 < r2) :
    let q := x % (r * r * r2)
    q % r = x % r ∧ q / r % r = x / r % r ∧ q / r / r = x / r / r % r2 ∧
      x / (r * r * r2) = x / r / r / r2 := by
  intro q
  set m := x / (r * r * r2)
  have hP : 0 < r * r * r2 := Nat.mul_pos (Nat.mul_pos hr hr) hr2
  have hq : q < r * r * r2 := Nat.mod_lt x hP
  have hx : r * r * r2 * m + q = x := Nat.div_add_mod x (r * r * r2)
  have hd3 : m = x / r / r / r2 := by rw [Nat.div_div_eq_div_mul x r r, Nat.div_div_eq_div_mul x (r * r) r2]
  have hd1 : x / r = r * r2 * m + q / r := by
    rw [← hx, show r * r * r2 * m = r * (r * r2 * m) by ring, Nat.mul_add_div hr]
  have hd2 : x / r / r = r2 * m + q / r / r := by
    rw [hd1, show r * r2 * m = r * (r2 * m) by ring, Nat.mul_add_div hr]
  have hq2 : q / r / r < r2 := by
    rw [Nat.div_div_eq_div_mul]
    exact (Nat.div_lt_iff_lt_mul (Nat.mul_pos hr hr)).mpr (by rw [Nat.mul_comm r2]; exact hq)
  refine ⟨?_, ?_, ?_, hd3⟩
  · rw [← hx, show r * r * r2 * m = r * (r * r2 * m) by ring, Nat.mul_add_mod]
  · rw [hd1, show r * r2 * m = r * (r2 * m) by ring, Nat.mul_add_mod]
  · rw [hd2, Nat.mul_add_mod, Nat.mod_eq_of_lt hq2]

/-- The three digits of one division by `triProd k`. -/
theorem tri_math (N k : Nat) (hk : k < 56) :
    let q := N / preRad (12 + 3 * k) % triProd k
    q % triRad k = dig N (12 + 3 * k) ∧ q / triRad k % triRad k = dig N (12 + 3 * k + 1) ∧ q / triRad k / triRad k = dig N (12 + 3 * k + 2) ∧
      N / preRad (12 + 3 * k) / triProd k = N / preRad (12 + 3 * (k + 1)) := by
  intro q
  obtain ⟨e0, e1, e2⟩ := triRad_eq k hk
  have hr : 0 < triRad k := by unfold triRad; split <;> decide
  have hr2 : 0 < triRad2 k := by unfold triRad2; split <;> decide
  have n0 := dig_next N (i := 12 + 3 * k) (by omega)
  have n1 := dig_next N (i := 12 + 3 * k + 1) (by omega)
  have n2 := dig_next N (i := 12 + 3 * k + 2) (by omega)
  rw [e0] at n0; rw [e1] at n1; rw [e2] at n2
  obtain ⟨d0, d1, d2, d3⟩ := div_mod_tri (N / preRad (12 + 3 * k)) (triRad k) (triRad2 k) hr hr2
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [q, triProd]; rw [d0, dig, e0]
  · dsimp only [q, triProd]; rw [d1, dig, e1, n0]
  · dsimp only [q, triProd]; rw [d2, dig, e2, n0, n1]
  · dsimp only [triProd]; rw [d3, n0, n1, n2]; rfl

/-- The program rejects exactly the numbers that the definition rejects: the last quotient is 0 or 1. -/
theorem reject_iff {N : Nat} (hN : N < 2 ^ 1296) : N / preRad 180 % 2 ^ 32 = 0 ↔ N < smallRad.prod := by
  have hb := smallRad_big
  rw [preRad_all]
  have hp : 0 < smallRad.prod := by omega
  have h2 : N / smallRad.prod < 2 := (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
  rw [Nat.mod_eq_of_lt (by omega), Nat.div_eq_zero_iff]
  omega

/-! ### The triples: 38 to 55 -/

/-- Digits `0 .. k - 1` in memory. -/
def Digs (t : MachineState) (N k : Nat) : Prop := ∀ i < k, t.getMem (BitVec.ofNat 64 (0x1a00 + 8 * i)) = BitVec.ofNat 64 (dig N i)

theorem Digs.keep {t u : MachineState} {N k : Nat} (h : Digs t N k) (hk : k ≤ 180) {rs : List (Nat × Nat)} (hm : MemEqOutside rs t u)
    (hrs : ∀ r ∈ rs, r.2 ≤ 0x1a00 ∨ 0x1a00 + 8 * k ≤ r.1) : Digs u N k := fun i hi => by
  rw [← h i hi]
  refine hm _ fun r hr => ?_
  have := hrs r hr
  rw [bv_ofNat_toNat_of_lt (by omega)]; omega

shrincs_block tA := symRun {} ((CODE_unpack_sig.drop 38).take 3) (PU 38) 9
shrincs_block tB := symRun {} ((CODE_unpack_sig.drop 41).take 1) (PU 41) 9
shrincs_block tC := symRun {} ((CODE_unpack_sig.drop 42).take 4) (PU 42) 9
shrincs_block tD := symRun {} ((CODE_unpack_sig.drop 46).take 10) (PU 46) 19
shrincs_block tdA := symRun {} (CODE_vf_tri_divmod.take 2) VF_PC_tri_divmod 5
shrincs_block tdB := symRun {} ((CODE_vf_tri_divmod.drop 2).take 2) (VF_PC_tri_divmod + 8#64) 5
shrincs_block tdC := symRun {} ((CODE_vf_tri_divmod.drop 3).take 1) (VF_PC_tri_divmod + 12#64) 5

structure TriI (s0 : MachineState) (sp : Nat) (sig : Sig) (N k : Nat) (t : MachineState) : Prop where
  fr : Fr s0 sp sig t
  pc : t.pc = PU (if k < 56 then 38 else 56)
  s0 : t.getReg .x8 = BitVec.ofNat 64 k
  s1 : t.getReg .x9 = 56#64
  s2 : t.getReg .x18 = BitVec.ofNat 64 (0x1a00 + 8 * (12 + 3 * k))
  s3 : t.getReg .x19 = 0x1a00#64
  limbs : LimbsInMem t 41 (N / preRad (12 + 3 * k))
  digs : Digs t N (12 + 3 * k)

/-- Radix choice. -/
theorem tri_sel (k : Nat) (hk : k < 56) (s : MachineState) (hpc : s.pc = PU 38) (h8 : s.getReg .x8 = BitVec.ofNat 64 k) :
    ∃ t, Go 4 s t ∧ t.pc = PU 42 ∧ t.getReg .x20 = BitVec.ofNat 64 (triRad k) ∧ RegsPreserved [.x5, .x20] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have g1 := go_sym tA 3 (by decide) (by decide) s hpc (by simp [Result.obligs, tA.res, Oblig.all])
  have hr : RegsPreserved [.x5, .x20] s (tA.res.toState s) := SymState.regsPreserved (by decide) s _
  have hm : ∀ a, (tA.res.toState s).getMem a = s.getMem a := fun a => rfl
  have hu : (BitVec.ofNat 64 k).ult 45#64 = decide (k < 45) := onat_ult (by omega) (by decide)
  by_cases h : k < 45
  · have hp : (tA.res.toState s).pc = PU 41 := by
      simp only [Result.toState_pc, tA.res, E.eval, CmpOp.eval, h8, hu, h]; rfl
    have g2 := go_sym tB 1 (by decide) (by decide) _ hp (by simp [Result.obligs, tB.res, Oblig.all])
    refine ⟨_, g1.trans g2, rfl, ?_, hr.trans (SymState.regsPreserved (clob := [.x5, .x20]) (by decide) _ _) (fun _ h => h) (fun _ h => h), hm⟩
    rw [triRad, if_pos h]; rfl
  · refine ⟨_, g1.mono (by decide), ?_, ?_, hr, hm⟩
    · simp only [Result.toState_pc, tA.res, E.eval, CmpOp.eval, h8, hu, h]; rfl
    · rw [triRad, if_neg h]; rfl

theorem tri_post (a p k : Nat) (ha : a < 2 ^ 64) (hk : k < 56) (hp : p = 0x1a00 + 8 * (12 + 3 * k)) (r : Nat) (hr : 0 < r ∧ r < 2 ^ 64) (s : MachineState)
    (hpc : s.pc = PU 46) (h8 : s.getReg .x8 = BitVec.ofNat 64 k) (h9 : s.getReg .x9 = 56#64) (h10 : s.getReg .x10 = BitVec.ofNat 64 a)
    (h18 : s.getReg .x18 = BitVec.ofNat 64 p) (h20 : s.getReg .x20 = BitVec.ofNat 64 r) :
    ∃ t, Go 22 s t ∧ t.pc = PU (if k + 1 < 56 then 38 else 56) ∧ t.getReg .x8 = BitVec.ofNat 64 (k + 1) ∧ t.getReg .x18 = BitVec.ofNat 64 (p + 24) ∧
      RegsPreserved [.x6, .x8, .x10, .x18] s t ∧ MemEqOutside [(p, p + 24)] s t ∧ t.getMem (BitVec.ofNat 64 p) = BitVec.ofNat 64 (a % r) ∧
      t.getMem (BitVec.ofNat 64 (p + 8)) = BitVec.ofNat 64 (a / r % r) ∧ t.getMem (BitVec.ofNat 64 (p + 16)) = BitVec.ofNat 64 (a / r / r) := by
  have hq : a / r < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) ha
  have g := go_sym tD 22 (by decide) (by decide) s hpc (by
    simp only [Result.obligs, tD.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h18, bv_ofNat_add, and_true, BitVec.add_zero]
    refine ⟨valid8 ?_ ?_, valid8 ?_ ?_, valid8 ?_ ?_⟩ <;> omega)
  have hu : (BitVec.ofNat 64 (k + 1)).ult 56#64 = decide (k + 1 < 56) := onat_ult (by omega) (by decide)
  have hmem : ∀ x, (tD.res.toState s).getMem x = if x = BitVec.ofNat 64 (p + 16) then BitVec.ofNat 64 (a / r / r) else
      if x = BitVec.ofNat 64 (p + 8) then BitVec.ofNat 64 (a / r % r) else if x = BitVec.ofNat 64 p then BitVec.ofNat 64 (a % r) else s.getMem x := fun x => by
    simp only [Result.toState_getMem, tD.res, memEval, Addr.eval, E.eval, BinOp.eval, h18, h20, h10, bv_ofNat_add, BitVec.add_zero,
      rv64_divu_ofNat a r ha hr.1 hr.2, rv64_remu_ofNat a r ha hr.1 hr.2, rv64_remu_ofNat (a / r) r hq hr.1 hr.2, rv64_divu_ofNat (a / r) r hq hr.1 hr.2]
  refine ⟨_, g, ?_, ?_, ?_, SymState.regsPreserved (by decide) s _, fun x hx => ?_, ?_, ?_, ?_⟩
  · simp only [Result.toState_pc, tD.res, E.eval, CmpOp.eval, BinOp.eval, h8, h9, bv_ofNat_add, hu]
    by_cases h : k + 1 < 56 <;> simp only [h] <;> rfl
  · simp only [Result.toState_getReg, tD.res, RegFile.get, E.eval, BinOp.eval, h8, bv_ofNat_add]
  · simp only [Result.toState_getReg, tD.res, RegFile.get, E.eval, BinOp.eval, h18, bv_ofNat_add]
  · have := hx _ List.mem_cons_self
    have hne : ∀ j < 24, x ≠ BitVec.ofNat 64 (p + j) := by
      rintro j hj rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega
    rw [hmem, if_neg (hne 16 (by decide)), if_neg (hne 8 (by decide)), if_neg (by simpa using hne 0 (by decide))]
  · rw [hmem, if_neg (by rw [onat_inj] <;> omega), if_neg (by rw [onat_inj] <;> omega), if_pos rfl]
  · rw [hmem, if_neg (by rw [onat_inj] <;> omega), if_pos rfl]
  · rw [hmem, if_pos rfl]

theorem call_tri_divmod (s : MachineState) (hpc : s.pc = VF_PC_tri_divmod) (N k : Nat) (hk : k < 56) (hl : LimbsInMem s 41 N)
    (h8 : s.getReg .x8 = BitVec.ofNat 64 k) (h10 : s.getReg .x10 = BitVec.ofNat 64 (triRad k * triRad k * triRad k))
    (h11 : s.getReg .x11 = 41#64) :
    ∃ t, Go 586 s t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x10 = BitVec.ofNat 64 (N % triProd k) ∧ LimbsInMem t 41 (N / triProd k) ∧
      RegsPreserved divmodLimbs32Clob s t ∧ MemEqOutside [(0x1800, 0x1948)] s t := by
  have gA : Go 2 s (tdA.res.toState s) :=
    ⟨_, _, by decide, by decide, symRun_sound tdA (CodeAt.sub codeAt_VF_tri_divmod 0 2 (by decide)) s hpc (by trivial)⟩
  set s1 := tdA.res.toState s with hs1
  have k1 : RegsPreserved [.x5] s s1 := SymState.regsPreserved (by decide) s _
  have m1 : ∀ a, s1.getMem a = s.getMem a := fun _ => rfl
  have hmid : ∃ s2, Go 4 s s2 ∧ s2.pc = VF_PC_divmod_limbs32 ∧ RegsPreserved [.x5, .x10] s s2 ∧ (∀ a, s2.getMem a = s.getMem a) ∧
      s2.getReg .x10 = BitVec.ofNat 64 (triProd k) := by
    by_cases h44 : k = 44
    · subst h44
      have p1 : s1.pc = VF_PC_tri_divmod + 8#64 := by
        simp only [s1, Result.toState_pc, tdA.res, E.eval, CmpOp.eval, h8]; rfl
      have gB : Go 2 s1 (tdB.res.toState s1) :=
        ⟨_, _, by decide, by decide, symRun_sound tdB (CodeAt.sub codeAt_VF_tri_divmod 2 2 (by decide)) s1 p1 (by trivial)⟩
      refine ⟨tdB.res.toState s1, (gA.trans gB).mono (by decide), rfl,
        k1.trans (SymState.regsPreserved (clob := [.x10]) (by decide) s1 _) (by decide) (by decide),
        fun a => m1 a, ?_⟩
      simp only [Result.toState_getReg, tdB.res, RegFile.get, E.eval, BinOp.eval, k1 .x10 (by decide), h10]; decide
    · have hne : (BitVec.ofNat 64 k == 44#64) = false := by
        rw [beq_eq_false_iff_ne]; intro e
        have := congrArg BitVec.toNat e
        rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact h44 this
      have p1 : s1.pc = VF_PC_tri_divmod + 12#64 := by
        simp only [s1, Result.toState_pc, tdA.res, E.eval, CmpOp.eval, h8, bne, hne]; rfl
      have gC : Go 1 s1 (tdC.res.toState s1) :=
        ⟨_, _, by decide, by decide, symRun_sound tdC (CodeAt.sub codeAt_VF_tri_divmod 3 1 (by decide)) s1 p1 (by trivial)⟩
      have hreq : triProd k = triRad k * triRad k * triRad k := by unfold triProd triRad triRad2; split_ifs <;> omega
      refine ⟨tdC.res.toState s1, (gA.trans gC).mono (by decide), rfl,
        k1.trans (SymState.regsPreserved (clob := []) (by decide) s1 _) (by decide) (by decide),
        fun a => m1 a, ?_⟩
      rw [hreq, show (tdC.res.toState s1).getReg .x10 = s1.getReg .x10 from rfl, k1 .x10 (by decide), h10]
  obtain ⟨s2, g2, p2, k2, m2, s2_10⟩ := hmid
  have hP0 : 0 < triProd k := by unfold triProd triRad triRad2; split_ifs <;> decide
  have hP : triProd k < 2 ^ 32 := by unfold triProd triRad triRad2; split_ifs <;> decide
  obtain ⟨t, g3, p3, v3, l3, k3, m3⟩ := call_dml s2 p2 N (triProd k) hP0 hP
    ⟨hl.1, fun i hi => by rw [m2]; exact hl.2 i hi⟩ s2_10 ((k2 .x11 (by decide)).trans h11)
  refine ⟨t, (g2.trans g3).mono (by decide), by rw [p3, k2 .x1 (by decide)], v3, l3,
    k2.trans k3 (by decide) (by decide), fun a ha => (m3 a ha).trans (m2 a)⟩

theorem tri_step {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} {N k : Nat} (hk : k < 56) (s : MachineState)
    (h : TriI s0 sp sig N k s) : ∃ t, Go 622 s t ∧ TriI s0 sp sig N (k + 1) t := by
  have hpc := h.pc
  rw [if_pos hk] at hpc
  obtain ⟨t1, g1, p1, r1, k1, m1⟩ := tri_sel k hk s hpc h.s0
  have hr : 0 < triRad k ∧ triRad k ≤ 140 := by unfold triRad; split <;> decide
  have hP0 : 0 < triProd k ∧ triProd k ≤ 140 * 140 * 140 := by unfold triProd triRad triRad2; split_ifs <;> decide
  have g2 := go_sym tC 10 (by decide) (by decide) t1 p1 (by simp [Result.obligs, tC.res, Oblig.all])
  have k2 : RegsPreserved [.x1, .x10, .x11] t1 (tC.res.toState t1) := SymState.regsPreserved (by decide) t1 _
  have m2 : ∀ a, (tC.res.toState t1).getMem a = t1.getMem a := fun a => rfl
  have e1 : (tC.res.toState t1).getReg .x1 = PU 46 := rfl
  have e11 : (tC.res.toState t1).getReg .x11 = 41#64 := rfl
  have e10 : (tC.res.toState t1).getReg .x10 = BitVec.ofNat 64 (triRad k * triRad k * triRad k) := by
    simp only [Result.toState_getReg, tC.res, RegFile.get, E.eval, BinOp.eval, r1, bv_ofNat_mul]
  have e8 : (tC.res.toState t1).getReg .x8 = BitVec.ofNat 64 k := by rw [k2 .x8 (by decide), k1 .x8 (by decide), h.s0]
  have p2 : (tC.res.toState t1).pc = VF_PC_tri_divmod := rfl
  generalize tC.res.toState t1 = t2 at *
  obtain ⟨t3, g3, p3, v3, l3, k3, m3⟩ := call_tri_divmod t2 p2 (N / preRad (12 + 3 * k)) k hk
    ⟨h.limbs.1, fun i hi => by rw [m2, m1]; exact h.limbs.2 i hi⟩ e8 e10 e11
  rw [e1] at p3
  obtain ⟨t4, g4, p4, v8, v18, k4, m4, d0, d1, d2⟩ := tri_post _ _ k (lt_trans (Nat.mod_lt _ hP0.1) (by omega)) hk rfl (triRad k) ⟨hr.1, by omega⟩ t3 p3
    (by rw [k3 _ (by decide), k2 _ (by decide), k1 _ (by decide), h.s0]) (by rw [k3 _ (by decide), k2 _ (by decide), k1 _ (by decide), h.s1]) v3
    (by rw [k3 _ (by decide), k2 _ (by decide), k1 _ (by decide), h.s2]) (by rw [k3 _ (by decide), k2 _ (by decide), r1])
  obtain ⟨q0, q1, q2, q3⟩ := tri_math N k hk
  have m13 : MemEqOutside [(0x1800, 0x1948)] s t3 := fun a ha => by rw [m3 a ha, m2, m1]
  have k13 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x20, .x28, .x29] s t3 :=
    (k1.trans k2 (c := [.x1, .x5, .x10, .x11, .x20]) (by decide) (by decide)).trans k3 (by decide) (by decide)
  have f3 := h.fr.next hsp k13 (by decide) m13 (by simp)
  refine ⟨t4, (((g1.trans g2).trans g3).trans g4).mono (by decide), ?_, p4, v8, ?_, ?_, ?_, ?_, ?_⟩
  · refine f3.next hsp k4 (by decide) m4 ?_
    simp only [List.mem_singleton, forall_eq]; omega
  · rw [k4 _ (by decide), k13 _ (by decide), h.s1]
  · rw [v18]; congr 1
  · rw [k4 _ (by decide), k13 _ (by decide), h.s3]
  · rw [← q3]
    refine l3.of_memEqOutside (by decide) m4 ?_
    simp only [List.mem_singleton, forall_eq]; omega
  · have hd : Digs t4 N (12 + 3 * k) := (h.digs.keep (by omega) m13 (by simp)).keep (by omega) m4 (by simp)
    intro i hi
    rcases (show i < 12 + 3 * k ∨ i = 12 + 3 * k ∨ i = 12 + 3 * k + 1 ∨ i = 12 + 3 * k + 2 by omega) with h | rfl | rfl | rfl
    · exact hd i h
    · rw [d0, q0]
    · rw [← q1, ← d1]; congr 2
    · rw [← q2, ← d2]; congr 2

theorem tri_loop {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} {N : Nat} (s : MachineState)
    (h : TriI s0 sp sig N 0 s) : ∃ t, Go 34832 s t ∧ TriI s0 sp sig N 56 t :=
  Go.loop (n := 56) (a := 622) (fun _ hi s hs => tri_step hsp hi s hs) h

end ShrincsGolfCandidate.S2795.Machine.UnpackU
