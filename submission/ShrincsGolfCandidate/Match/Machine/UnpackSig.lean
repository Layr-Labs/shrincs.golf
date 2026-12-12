import ShrincsGolfCandidate.Match.Machine.UnpackBase

section -- UnpackTri
/-! # Lane U: the digits of the mixed-radix number, and the rejection test -/

namespace ShrincsGolfCandidate.S2769.Machine.UnpackU

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2795 (FracCodec.decode FracCodec.decode_cons FracCodec.decodeChecked)
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafByteSpecs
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

theorem dig_eq (N : Nat) {i : Nat} (h : i < 185) : (FracCodec.decode smallRad N).getD i 0 = dig N i :=
  decode_getD _ _ _ (by rw [smallRad_length]; exact h)

theorem preRad_succ {i : Nat} (h : i < 185) : preRad (i + 1) = preRad i * smallRad.getD i 0 := by
  have h' : i < smallRad.length := by rw [smallRad_length]; exact h
  rw [preRad, preRad, List.take_add_one, List.getElem?_eq_getElem h', Option.toList_some, List.prod_append, List.prod_singleton,
    List.getD_eq_getElem _ _ h']

theorem dig_next (N : Nat) {i : Nat} (h : i < 185) : N / preRad i / smallRad.getD i 0 = N / preRad (i + 1) := by
  rw [preRad_succ h, Nat.div_div_eq_div_mul]

theorem triRad_eq : ∀ k < 56, smallRad.getD (17 + 3 * k) 0 = 135 ∧ smallRad.getD (17 + 3 * k + 1) 0 = 135 ∧ smallRad.getD (17 + 3 * k + 2) 0 = 135 := by
  decide +kernel
theorem headRad_pos : ∀ k < 17, 0 < smallRad.getD k 0 ∧ smallRad.getD k 0 < 2 ^ 32 := by decide +kernel
theorem smallRad_big : 2 ^ 1264 < 2 ^ 32 * smallRad.prod := by decide +kernel
theorem preRad_all : preRad 185 = smallRad.prod := by
  rw [preRad, List.take_of_length_le (by rw [smallRad_length])]

/-- The three digits of one division by `135 ^ 3`. -/
theorem tri_math (N k : Nat) (hk : k < 56) :
    let q := N / preRad (17 + 3 * k) % 2460375
    q % 135 = dig N (17 + 3 * k) ∧ q / 135 % 135 = dig N (17 + 3 * k + 1) ∧ q / 135 / 135 = dig N (17 + 3 * k + 2) ∧
      N / preRad (17 + 3 * k) / 2460375 = N / preRad (17 + 3 * (k + 1)) := by
  intro q
  obtain ⟨e0, e1, e2⟩ := triRad_eq k hk
  have n0 := dig_next N (i := 17 + 3 * k) (by omega)
  have n1 := dig_next N (i := 17 + 3 * k + 1) (by omega)
  have n2 := dig_next N (i := 17 + 3 * k + 2) (by omega)
  rw [e0] at n0; rw [e1] at n1; rw [e2] at n2
  have n3 : preRad (17 + 3 * (k + 1)) = preRad (17 + 3 * k + 2 + 1) := rfl
  rw [dig, dig, dig, e0, e1, e2, n3, ← n2, ← n1, ← n0]
  simp only [q]
  generalize N / preRad (17 + 3 * k) = x
  omega

/-- The program rejects exactly the numbers that the definition rejects: the last quotient fits one limb. -/
theorem reject_iff {N : Nat} (hN : N < 2 ^ 1264) : N / preRad 185 % 2 ^ 32 = 0 ↔ N < smallRad.prod := by
  have hb := smallRad_big
  rw [preRad_all]
  have hp : 0 < smallRad.prod := by omega
  have h2 : N / smallRad.prod < 2 ^ 32 := (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
  rw [Nat.mod_eq_of_lt (by omega), Nat.div_eq_zero_iff]
  omega

/-! ### The triples: 25 to 36 -/

/-- Digits `0 .. k - 1` in memory. -/
def Digs (t : MachineState) (N k : Nat) : Prop := ∀ i < k, t.getMem (BitVec.ofNat 64 (0x1a00 + 8 * i)) = BitVec.ofNat 64 (dig N i)

theorem Digs.keep {t u : MachineState} {N k : Nat} (h : Digs t N k) (hk : k ≤ 185) {rs : List (Nat × Nat)} (hm : MemEqOutside rs t u)
    (hrs : ∀ r ∈ rs, r.2 ≤ 0x1a00 ∨ 0x1a00 + 8 * k ≤ r.1) : Digs u N k := fun i hi => by
  rw [← h i hi]
  refine hm _ fun r hr => ?_
  have := hrs r hr
  rw [bv_ofNat_toNat_of_lt (by omega)]; omega

shrincs_block tC := symRun {} (ucut 24 3) (PU 24) 9
shrincs_block tD := symRun {} (ucut 27 9) (PU 27) 19

shrincs_block tStart := symRun {} (CODE_divmod_limbs32.take 3) VF_PC_divmod_limbs32 6

/-- Starting limb after subtracting five address units per triple (at most
20 bits removed from the budget for every three base-135 digits). -/
def triTop (k : Nat) : Nat := (312 - 5 * (k + 1)) / 8

private theorem triTop_ok : ∀ k < 56,
    triTop k < 40 ∧
    (BitVec.ofNat 64 (0x1b38 - 5 * (k + 1)) &&& 18446744073709551608#64) =
      ADDR_DML_END + BitVec.ofNat 64 (8 * triTop k) ∧
    (2 ^ 1264 - 1) / preRad (17 + 3 * k) < 2 ^ (32 * (triTop k + 1)) := by
  decide +kernel

def triCost (k : Nat) : Nat := 29 + 14 * (triTop k + 1)
def triCostSum : Nat → Nat
  | 0 => 0
  | k + 1 => triCostSum k + triCost k

structure TriI (s0 : MachineState) (sp : Nat) (sig : Sig) (N k : Nat) (t : MachineState) : Prop where
  fr : Fr s0 sp sig t
  pc : t.pc = PU (if k < 56 then 24 else 36)
  s1 : t.getReg .x9 = 0x1fc8#64
  width : t.getReg .x18 = BitVec.ofNat 64 (0x1b38 - 5 * k)
  s3 : t.getReg .x19 = 0x1a00#64
  s4 : t.getReg .x20 = 135#64
  s5 : t.getReg .x21 = BitVec.ofNat 64 (0x1a00 + 8 * (17 + 3 * k))
  limbs : LimbsInMem t 40 (N / preRad (17 + 3 * k))
  digs : Digs t N (17 + 3 * k)

theorem tri_post (a p k : Nat) (ha : a < 2 ^ 64) (hk : k < 56) (hp : p = 0x1a00 + 8 * (17 + 3 * k)) (r : Nat) (hr : 0 < r ∧ r < 2 ^ 64) (s : MachineState)
    (hpc : s.pc = PU 27) (h9 : s.getReg .x9 = 0x1fc8#64) (h10 : s.getReg .x10 = BitVec.ofNat 64 a)
    (h20 : s.getReg .x20 = BitVec.ofNat 64 r) (h21 : s.getReg .x21 = BitVec.ofNat 64 p) :
    ∃ t, Go 21 s t ∧ t.pc = PU (if k + 1 < 56 then 24 else 36) ∧ t.getReg .x21 = BitVec.ofNat 64 (p + 24) ∧
      RegsPreserved [.x6, .x10, .x21] s t ∧ MemEqOutside [(p, p + 24)] s t ∧ t.getMem (BitVec.ofNat 64 p) = BitVec.ofNat 64 (a % r) ∧
      t.getMem (BitVec.ofNat 64 (p + 8)) = BitVec.ofNat 64 (a / r % r) ∧ t.getMem (BitVec.ofNat 64 (p + 16)) = BitVec.ofNat 64 (a / r / r) := by
  have hq : a / r < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) ha
  have g := go_sym tD 21 (by decide) (by decide) s hpc (by
    simp only [Result.obligs, tD.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h21, bv_ofNat_add, and_true, BitVec.add_zero]
    refine ⟨valid8 ?_ ?_, valid8 ?_ ?_, valid8 ?_ ?_⟩ <;> omega)
  have hu : (BitVec.ofNat 64 (p + 24)).ult 0x1fc8#64 = decide (p + 24 < 0x1fc8) := onat_ult (by omega) (by decide)
  have hmem : ∀ x, (tD.res.toState s).getMem x = if x = BitVec.ofNat 64 (p + 16) then BitVec.ofNat 64 (a / r / r) else
      if x = BitVec.ofNat 64 (p + 8) then BitVec.ofNat 64 (a / r % r) else if x = BitVec.ofNat 64 p then BitVec.ofNat 64 (a % r) else s.getMem x := fun x => by
    simp only [Result.toState_getMem, tD.res, memEval, Addr.eval, E.eval, BinOp.eval, h21, h20, h10, bv_ofNat_add, BitVec.add_zero,
      rv64_divu_ofNat a r ha hr.1 hr.2, rv64_remu_ofNat a r ha hr.1 hr.2, rv64_remu_ofNat (a / r) r hq hr.1 hr.2, rv64_divu_ofNat (a / r) r hq hr.1 hr.2]
  refine ⟨_, g, ?_, ?_, SymState.regsPreserved (by decide) s _, fun x hx => ?_, ?_, ?_, ?_⟩
  · simp only [Result.toState_pc, tD.res, E.eval, CmpOp.eval, BinOp.eval, h21, h9, bv_ofNat_add, hu]
    by_cases h : k + 1 < 56
    · rw [if_pos h, decide_eq_true (by omega)]; rfl
    · rw [if_neg h, decide_eq_false (by omega)]; rfl
  · simp only [Result.toState_getReg, tD.res, RegFile.get, E.eval, BinOp.eval, h21, bv_ofNat_add]
  · have := hx _ List.mem_cons_self
    have hne : ∀ j < 24, x ≠ BitVec.ofNat 64 (p + j) := by
      rintro j hj rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega
    rw [hmem, if_neg (hne 16 (by decide)), if_neg (hne 8 (by decide)), if_neg (by simpa using hne 0 (by decide))]
  · rw [hmem, if_neg (by rw [onat_inj] <;> omega), if_neg (by rw [onat_inj] <;> omega), if_pos rfl]
  · rw [hmem, if_neg (by rw [onat_inj] <;> omega), if_pos rfl]
  · rw [hmem, if_pos rfl]

theorem tri_step {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} {N k : Nat} (hN : N < 2 ^ 1264) (hk : k < 56) (s : MachineState)
    (h : TriI s0 sp sig N k s) : ∃ t, Go (triCost k) s t ∧ TriI s0 sp sig N (k + 1) t := by
  have hpc := h.pc
  rw [if_pos hk] at hpc
  have g2 := go_sym tC 3 (by decide) (by decide) s hpc (by simp [Result.obligs, tC.res, Oblig.all])
  have k2 : RegsPreserved [.x1, .x10] s (tC.res.toState s) := SymState.regsPreserved (by decide) s _
  have m2 : ∀ a, (tC.res.toState s).getMem a = s.getMem a := fun a => rfl
  have e1 : (tC.res.toState s).getReg .x1 = PU 27 := rfl
  have e10 : (tC.res.toState s).getReg .x10 = BitVec.ofNat 64 2460375 := rfl
  have p2 : (tC.res.toState s).pc = VF_PC_divmod_limbs32 := rfl
  generalize tC.res.toState s = t2 at *
  let u := tStart.res.toState t2
  have gInit : Go 3 t2 u :=
    ⟨_, _, by decide, by decide, symRun_sound tStart
      (by simpa using CodeAt.sub codeAt_VF_divmod_limbs32 0 3 (by decide)) t2 p2
      (by simp [tStart.res, Result.obligs, Oblig.all])⟩
  have ur : RegsPreserved [.x5, .x7, .x18] t2 u := SymState.regsPreserved (by decide) t2 _
  have g2' : Go 6 s u := g2.trans gInit
  have r2 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x18] s u := k2.trans ur (by decide) (by decide)
  have m2' (a : Word) : u.getMem a = s.getMem a := m2 a
  obtain ⟨hi, hmask, hwidth⟩ := triTop_ok k hk
  have h18 : t2.getReg .x18 = BitVec.ofNat 64 (0x1b38 - 5 * k) := (k2 _ (by decide)).trans h.width
  have h19 : t2.getReg .x19 = 0x1a00#64 := (k2 _ (by decide)).trans h.s3
  have newWidth : BitVec.ofNat 64 (0x1b38 - 5 * k) + 18446744073709551611#64 =
      BitVec.ofNat 64 (0x1b38 - 5 * (k + 1)) := by
    have minus : 18446744073709551611#64 = -BitVec.ofNat 64 5 := by decide
    rw [minus, ← BitVec.sub_eq_add_neg, BitVec.ofNat_sub_ofNat_of_le _ _ (by decide) (by omega)]
    congr 1
  have u18 : u.getReg .x18 = BitVec.ofNat 64 (0x1b38 - 5 * (k + 1)) := by
    change (tStart.res.toState t2).getReg .x18 = _
    simp only [Result.toState_getReg, tStart.res, RegFile.get, E.eval, BinOp.eval, h18, newWidth]
  have u5 : u.getReg .x5 = ADDR_DML_END + BitVec.ofNat 64 (8 * triTop k) := by
    change (tStart.res.toState t2).getReg .x5 = _
    simp only [Result.toState_getReg, tStart.res, RegFile.get, E.eval, BinOp.eval, h18, newWidth, hmask]
  have u19 : u.getReg .x19 = ADDR_DML_END := (ur _ (by decide)).trans h19
  have u10 : u.getReg .x10 = BitVec.ofNat 64 2460375 := (ur _ (by decide)).trans e10
  have hn : N / preRad (17 + 3 * k) < 2 ^ (32 * (triTop k + 1)) :=
    lt_of_le_of_lt (Nat.div_le_div_right (by omega)) hwidth
  obtain ⟨t3, g3, p3, v3, l3, k3, m3⟩ := dml_prefix u rfl (N / preRad (17 + 3 * k)) _
    (triTop k) (by decide) (by decide) hi hn
    ⟨h.limbs.1, fun i hlim => by rw [m2']; exact h.limbs.2 i hlim⟩ u5 u19 rfl u10
  rw [ur .x1 (by decide), e1] at p3
  obtain ⟨t4, g4, p4, v21, k4, m4, d0, d1, d2⟩ := tri_post _ _ k (lt_trans (Nat.mod_lt _ (by decide)) (by decide)) hk rfl 135 (by decide) t3 p3
    (by rw [k3 _ (by decide), r2 _ (by decide), h.s1]) v3
    (by rw [k3 _ (by decide), r2 _ (by decide), h.s4]) (by rw [k3 _ (by decide), r2 _ (by decide), h.s5])
  obtain ⟨q0, q1, q2, q3⟩ := tri_math N k hk
  have m13 : MemEqOutside [(0x1800, 0x1940)] s t3 := fun a ha => by rw [m3 a ha, m2']
  have k13 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x18, .x28, .x29] s t3 := r2.trans k3 (by decide) (by decide)
  have f3 := h.fr.next hsp k13 (by decide) m13 (by simp)
  refine ⟨t4, ((g2'.trans g3).trans g4).mono (by unfold triCost; omega), ?_, p4, ?_,
    (k4 .x18 (by decide)).trans ((k3 .x18 (by decide)).trans u18), ?_, ?_, ?_, ?_, ?_⟩
  · refine f3.next hsp k4 (by decide) m4 ?_
    simp only [List.mem_singleton, forall_eq]; omega
  · rw [k4 _ (by decide), k13 _ (by decide), h.s1]
  · rw [k4 _ (by decide), k13 _ (by decide), h.s3]
  · rw [k4 _ (by decide), k13 _ (by decide), h.s4]
  · rw [v21]; congr 1
  · rw [← q3]
    refine l3.of_memEqOutside (by decide) m4 ?_
    simp only [List.mem_singleton, forall_eq]; omega
  · have hd : Digs t4 N (17 + 3 * k) := (h.digs.keep (by omega) m13 (by simp)).keep (by omega) m4 (by simp)
    intro i hi
    rcases (show i < 17 + 3 * k ∨ i = 17 + 3 * k ∨ i = 17 + 3 * k + 1 ∨ i = 17 + 3 * k + 2 by omega) with h | rfl | rfl | rfl
    · exact hd i h
    · rw [d0, q0]
    · rw [← q1, ← d1]; congr 2
    · rw [← q2, ← d2]; congr 2

theorem tri_loop {s0 : MachineState} {sp : Nat}
    (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} {N : Nat} (hN : N < 2 ^ 1264)
    (s : MachineState) (h : TriI s0 sp sig N 0 s) :
    ∃ t, Go 18676 s t ∧ TriI s0 sp sig N 56 t := by
  have run : ∀ k ≤ 56, ∃ t, Go (triCostSum k) s t ∧ TriI s0 sp sig N k t := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨s, Go.refl s, h⟩
    | succ k ih =>
      intro hk
      obtain ⟨u, g, hu⟩ := ih (by omega)
      obtain ⟨v, gv, hv⟩ := tri_step hsp hN (by omega) u hu
      exact ⟨v, g.trans gv, hv⟩
  exact run 56 (by decide)

end ShrincsGolfCandidate.S2769.Machine.UnpackU

end -- UnpackTri

section -- UnpackHead
/-! # Lane U: prologue, limbs and the first 17 digits (instructions 0 to 37) -/

namespace ShrincsGolfCandidate.S2769.Machine.UnpackU

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2795 (FracCodec.decode FracCodec.decode_cons FracCodec.decodeChecked)
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafByteSpecs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.DivLimbs

set_option maxRecDepth 8000

/-- Part of a run of bytes. -/
theorem byt_sub (sig : Sig) (j m a n : Nat) (h : a + n ≤ m) : byt sig (j + a) n = byt sig j m / 2 ^ (8 * a) % 2 ^ (8 * n) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [byt, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases hi : i < 8 * n
  · rw [decide_eq_true hi, decide_eq_true (by omega : i + 8 * a < 8 * m), Bool.true_and, Bool.true_and, Bool.true_and]
    congr 1; ring
  · simp [hi]

/-- The mixed-radix number. -/
def smallN (sig : Sig) : Nat := byt sig 2599 158
theorem smallN_lt (sig : Sig) : smallN sig < 2 ^ 1264 := byt_lt sig 2599 158

theorem limb_at (sig : Sig) (k : Nat) (hk : k < 39) : byt sig (2599 + 4 * k) 4 = smallN sig / 2 ^ (32 * k) % 2 ^ 32 := by
  rw [byt_sub sig 2599 158 (4 * k) 4 (by omega), smallN, show 8 * (4 * k) = 32 * k by ring]
theorem limb_last (sig : Sig) : byt sig 2755 2 = smallN sig / 2 ^ (32 * 39) % 2 ^ 32 := by
  have h := byt_sub sig 2599 158 156 2 (by decide)
  have hlt : smallN sig / 2 ^ 1248 < 2 ^ 16 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]; exact smallN_lt sig
  rw [show 2755 = 2599 + 156 from rfl, h]
  change smallN sig / 2 ^ 1248 % 2 ^ 16 = smallN sig / 2 ^ 1248 % 2 ^ 32
  rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]

/-! ### Prologue and limbs: 0 to 16 -/

shrincs_block hA := symRun {} (ucut 0 4) (PU 0) 19
shrincs_block hB := symRun {} (ucut 4 2) (PU 4) 19
shrincs_block hC := symRun {} (ucut 6 3) (PU 6) 19
shrincs_block hD := symRun {} (ucut 9 2) (PU 9) 19
shrincs_block hE := symRun {} (ucut 11 5) (PU 11) 19

/-- The first `k` limbs are in memory. -/
def Lims (t : MachineState) (N k : Nat) : Prop := ∀ i < k, t.getMem (BitVec.ofNat 64 (0x1800 + 8 * i)) = BitVec.ofNat 64 (N / 2 ^ (32 * i) % 2 ^ 32)

structure LimI (s0 : MachineState) (sp : Nat) (sig : Sig) (k : Nat) (t : MachineState) : Prop where
  fr : Fr s0 sp sig t
  pc : t.pc = PU (if k < 39 then 4 else 9)
  s0 : t.getReg .x8 = BitVec.ofNat 64 (2679 + 4 * k)
  s1 : t.getReg .x9 = BitVec.ofNat 64 (0x1a00 + 8 * k)
  s2 : t.getReg .x18 = 0x1b38#64
  lims : Lims t (smallN sig) k

/-- A store of one limb extends `Lims`. -/
theorem Lims.store {t u : MachineState} {N k : Nat} (h : Lims t N k) (hk : k < 41)
    (hm : ∀ x, u.getMem x = if x = BitVec.ofNat 64 (0x1800 + 8 * k) then BitVec.ofNat 64 (N / 2 ^ (32 * k) % 2 ^ 32) else t.getMem x) : Lims u N (k + 1) := fun i hi => by
  rw [hm]
  by_cases hik : i = k
  · subst hik; rw [if_pos rfl]
  · rw [if_neg (by rw [onat_inj] <;> omega), h i (by omega)]

theorem store_frame {t u : MachineState} {p : Nat} {v : Word} (hm : ∀ x, u.getMem x = if x = BitVec.ofNat 64 p then v else t.getMem x) (hp : p < 2 ^ 63) :
    MemEqOutside [(p, p + 8)] t u := fun x hx => by
  have := hx _ List.mem_cons_self
  rw [hm, if_neg (by rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega)]

theorem prologue (s : MachineState) (hpc : s.pc = VF_PC_unpack_sig) (hgp : s.getReg .x3 = 0x1000#64) (htp : s.getReg .x4 = 0x1000000#64) (sig : Sig) (hro : RodataAt s) (hsig : readBuffer s 80 S_BYTES = sig)
    (hsp : StackOK s 80) (hhi : (s.getReg .x2).toNat ≤ RO_R0) :
    ∃ t, Go 4 s t ∧ LimI s (s.getReg .x2).toNat sig 0 t := by
  obtain ⟨h8, hlo, -⟩ := hsp
  have hhi' : (s.getReg .x2).toNat ≤ 0xfffa70 := by unfold RO_R0 at hhi; omega
  have e2 : s.getReg .x2 = BitVec.ofNat 64 (s.getReg .x2).toNat := by simp
  generalize hS : (s.getReg .x2).toNat = sp at *
  have g := go_sym hA 4 (by decide) (by decide) s hpc (by simp [Result.obligs, hA.res, Oblig.all])
  have hm : ∀ x, (hA.res.toState s).getMem x = s.getMem x := fun _ => rfl
  have hk : RegsPreserved [.x8, .x9, .x18] s (hA.res.toState s) := SymState.regsPreserved (by decide) s _
  refine ⟨_, g, ⟨?_, ?_, ?_, ?_, (hk _ (by decide)).trans hgp, (hk _ (by decide)).trans htp, fun a _ => hm a⟩, rfl, ?_, ?_, ?_, fun i hi => absurd hi (by omega)⟩
  · rw [← hsig]
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    rw [readBuffer_getLsbD _ 80 S_BYTES b hb, readBuffer_getLsbD s 80 S_BYTES b hb]
    unfold MachineState.getByte
    rw [hm]
  · intro k hk
    have e : (roWords.drop 72 |>.take 17).getD k 0 = ((smallRad.take 17).map (BitVec.ofNat 64)).getD k 0 := by rw [roWords_head]
    have e' : ∀ k < 17, (roWords.drop 72 |>.take 17).getD k 0 = roWords.getD (72 + k) 0 ∧
        ((smallRad.take 17).map (BitVec.ofNat 64)).getD k 0 = BitVec.ofNat 64 (smallRad.getD k 0) := by decide +kernel
    rw [(e' k hk).1, (e' k hk).2, ← hro (72 + k) (by omega)] at e
    rw [← e, show RODATA_LO + 8 * (72 + k) = RO_HEAD + 8 * k by unfold RODATA_LO RO_HEAD; omega, hm]
  · exact (hk .x2 (by decide)).trans e2
  · exact hm _
  · simp only [Result.toState_getReg, hA.res, RegFile.get, E.eval, BinOp.eval, hgp]; rfl
  · rfl
  · rfl

theorem lim_step {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} {k : Nat} (hk : k < 39) (s : MachineState)
    (h : LimI s0 sp sig k s) : ∃ t, Go 33 s t ∧ LimI s0 sp sig (k + 1) t := by
  have hpc := h.pc
  rw [if_pos hk] at hpc
  have g1 := go_sym hB 2 (by decide) (by decide) s hpc (by simp [Result.obligs, hB.res, Oblig.all])
  have k1 : RegsPreserved [.x1, .x11] s (hB.res.toState s) := SymState.regsPreserved (by decide) s _
  have m1 : ∀ a, (hB.res.toState s).getMem a = s.getMem a := fun a => rfl
  have f1 := h.fr.next hsp k1 (by decide) (rs := []) (fun a _ => m1 a) (by simp)
  have e1 : (hB.res.toState s).getReg .x1 = PU 6 := rfl
  have e8 : (hB.res.toState s).getReg .x8 = BitVec.ofNat 64 (2679 + 4 * k) := h.s0
  have e11 : (hB.res.toState s).getReg .x11 = BitVec.ofNat 64 4 := rfl
  have p1 : (hB.res.toState s).pc = VF_PC_load_le_bytes + 4#64 := rfl
  generalize hB.res.toState s = t1 at *
  obtain ⟨t2, g2, p2, v2, w8, k2, m2⟩ := call_llb_r3 t1 p1 sig f1.raw _ 4 (by decide) (by decide) (by omega) e8 e11
  rw [e1] at p2
  rw [show 2679 + 4 * k - 80 = 2599 + 4 * k by omega, limb_at sig k hk] at v2
  have k12 : RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x28] s t2 := k1.trans k2 (by decide) (by decide)
  have m12 : ∀ a, t2.getMem a = s.getMem a := fun a => (m2 a).trans (m1 a)
  have h9 := (k12 .x9 (by decide)).trans h.s1
  have h18 := (k12 .x18 (by decide)).trans h.s2
  have cursor : BitVec.ofNat 64 (0x1a00 + 8 * k) + 18446744073709551104#64 =
      BitVec.ofNat 64 (0x1800 + 8 * k) := by
    rw [show 18446744073709551104#64 = -BitVec.ofNat 64 512 by decide, ← BitVec.sub_eq_add_neg,
      BitVec.ofNat_sub_ofNat_of_le _ _ (by decide) (by omega)]
    congr 1
    omega
  have g3 := go_sym hC 3 (by decide) (by decide) t2 p2 (by
    simp only [Result.obligs, hC.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h9, cursor, and_true]
    exact valid8 (by omega) (by omega))
  have hm : ∀ x, (hC.res.toState t2).getMem x = if x = BitVec.ofNat 64 (0x1800 + 8 * k) then BitVec.ofNat 64 (smallN sig / 2 ^ (32 * k) % 2 ^ 32) else t2.getMem x :=
    fun x => by simp only [Result.toState_getMem, hC.res, memEval, Addr.eval, E.eval, h9, v2, cursor]
  have k3 : RegsPreserved [.x9] t2 (hC.res.toState t2) := SymState.regsPreserved (by decide) t2 _
  have hu : (BitVec.ofNat 64 (0x1a00 + 8 * k + 8)).ult 0x1b38#64 = decide (0x1a00 + 8 * k + 8 < 0x1b38) := onat_ult (by omega) (by decide)
  refine ⟨_, ((g1.trans g2).trans g3).mono (by decide), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (h.fr.next hsp k12 (by decide) (rs := []) (fun a _ => m12 a) (by simp)).next hsp k3 (by decide) (store_frame hm (by omega)) ?_
    simp only [List.mem_singleton, forall_eq]; omega
  · simp only [Result.toState_pc, hC.res, E.eval, CmpOp.eval, BinOp.eval, h9, h18, bv_ofNat_add, hu]
    by_cases h : k + 1 < 39
    · rw [if_pos h, decide_eq_true (by omega)]; rfl
    · rw [if_neg h, decide_eq_false (by omega)]; rfl
  · rw [(k3 _ (by decide)).trans w8]; congr 1
  · simp only [Result.toState_getReg, hC.res, RegFile.get, E.eval, BinOp.eval, h9, bv_ofNat_add]; congr 1
  · exact (k3 _ (by decide)).trans h18
  · exact Lims.store (fun i hi => (m12 _).trans (h.lims i hi)) (by omega) hm

/-! ### The first 17 digits: 17 to 24 -/

shrincs_block hF := symRun {} (ucut 16 2) (PU 16) 19
shrincs_block hG := symRun {} (ucut 18 4) (PU 18) 19
shrincs_block hH := symRun {} (ucut 22 2) (PU 22) 19

structure HeadI (s0 : MachineState) (sp : Nat) (sig : Sig) (N k : Nat) (t : MachineState) : Prop where
  fr : Fr s0 sp sig t
  pc : t.pc = PU (if k < 17 then 16 else 22)
  s1 : t.getReg .x9 = 0x1a88#64
  s2 : t.getReg .x11 = BitVec.ofNat 64 (RO_HEAD + 8 * k)
  width : t.getReg .x18 = 0x1b38#64
  s3 : t.getReg .x19 = 0x1a00#64
  s5 : t.getReg .x21 = BitVec.ofNat 64 (0x1a00 + 8 * k)
  limbs : LimbsInMem t 40 (N / preRad k)
  digs : Digs t N k

/-- Last limb, constants of the next loop. -/
theorem lim_end {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} (s : MachineState)
    (h : LimI s0 sp sig 39 s) : ∃ t, Go 30 s t ∧ HeadI s0 sp sig (smallN sig) 0 t := by
  have hpc : s.pc = PU 9 := h.pc
  have g1 := go_sym hD 2 (by decide) (by decide) s hpc (by simp [Result.obligs, hD.res, Oblig.all])
  have k1 : RegsPreserved [.x1, .x11] s (hD.res.toState s) := SymState.regsPreserved (by decide) s _
  have m1 : ∀ a, (hD.res.toState s).getMem a = s.getMem a := fun a => rfl
  have f1 := h.fr.next hsp k1 (by decide) (rs := []) (fun a _ => m1 a) (by simp)
  have e1 : (hD.res.toState s).getReg .x1 = PU 11 := rfl
  have e8 : (hD.res.toState s).getReg .x8 = BitVec.ofNat 64 2835 := h.s0
  have e11 : (hD.res.toState s).getReg .x11 = BitVec.ofNat 64 2 := rfl
  have p1 : (hD.res.toState s).pc = VF_PC_load_le_bytes + 4#64 := rfl
  generalize hD.res.toState s = t1 at *
  obtain ⟨t2, g2, p2, v2, _, k2, m2⟩ := call_llb_r3 t1 p1 sig f1.raw _ 2 (by decide) (by decide) (by omega) e8 e11
  rw [e1] at p2
  rw [show 2835 - 80 = 2755 from rfl, limb_last sig] at v2
  have k12 : RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x28] s t2 := k1.trans k2 (by decide) (by decide)
  have m12 : ∀ a, t2.getMem a = s.getMem a := fun a => (m2 a).trans (m1 a)
  have h9 : t2.getReg .x9 = 6968#64 := (k12 .x9 (by decide)).trans h.s1
  have h4 : t2.getReg .x4 = 0x1000000#64 := (k12 .x4 (by decide)).trans h.fr.tp
  have g3 := go_sym hE 5 (by decide) (by decide) t2 p2 (by
    simp only [Result.obligs, hE.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h9, and_true]; decide)
  have hm : ∀ x, (hE.res.toState t2).getMem x = if x = BitVec.ofNat 64 (0x1800 + 8 * 39) then BitVec.ofNat 64 (smallN sig / 2 ^ (32 * 39) % 2 ^ 32) else t2.getMem x :=
    fun x => by
      simp only [Result.toState_getMem, hE.res, memEval, Addr.eval, E.eval, h9, v2]
      rfl
  have k3 : RegsPreserved [.x9, .x11, .x19, .x21] t2 (hE.res.toState t2) := SymState.regsPreserved (by decide) t2 _
  have hL : Lims (hE.res.toState t2) (smallN sig) 40 := Lims.store (k := 39) (fun i hi => (m12 _).trans (h.lims i hi)) (by decide) hm
  refine ⟨_, ((g1.trans g2).trans g3).mono (by decide), ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, fun i hi => absurd hi (by omega)⟩
  · refine (h.fr.next hsp k12 (by decide) (rs := []) (fun a _ => m12 a) (by simp)).next hsp k3 (by decide) (store_frame hm (by decide)) ?_
    simp only [List.mem_singleton, forall_eq]; decide
  · simp only [Result.toState_getReg, hE.res, RegFile.get, E.eval, BinOp.eval, h9]; rfl
  · simp only [Result.toState_getReg, hE.res, RegFile.get, E.eval, BinOp.eval, h4]; rfl
  · exact (k3 .x18 (by decide)).trans ((k12 .x18 (by decide)).trans h.s2)
  · simp only [Result.toState_getReg, hE.res, RegFile.get, E.eval, BinOp.eval, h9]; rfl
  · simp only [Result.toState_getReg, hE.res, RegFile.get, E.eval, BinOp.eval, h9]; rfl
  · rw [show preRad 0 = 1 from rfl, Nat.div_one]
    refine ⟨lt_trans (smallN_lt sig) (Nat.pow_lt_pow_right (by decide) (by decide)), fun i hi => ?_⟩
    rw [← hL i hi]; congr 1; exact bv_ofNat_add _ _

theorem shl3 (k : Nat) : BitVec.ofNat 64 k <<< ((3#64 : Word).toNat % 64) = BitVec.ofNat 64 (8 * k) := by
  rw [show (3#64 : Word).toNat % 64 = 3 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega

theorem head_step {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} {N k : Nat} (hk : k < 17) (s : MachineState)
    (h : HeadI s0 sp sig N k s) : ∃ t, Go 570 s t ∧ HeadI s0 sp sig N (k + 1) t := by
  have hpc := h.pc
  rw [if_pos hk] at hpc
  have hro := h.fr.ro k hk
  have g1 := go_sym hF 2 (by decide) (by decide) s hpc (by
    simp only [Result.obligs, hF.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h.s2, BitVec.add_zero, and_true]
    exact valid8 (by unfold RO_HEAD; omega) (by unfold RO_HEAD; omega))
  have k1 : RegsPreserved [.x1, .x10] s (hF.res.toState s) := SymState.regsPreserved (by decide) s _
  have m1 : ∀ a, (hF.res.toState s).getMem a = s.getMem a := fun a => rfl
  have e1 : (hF.res.toState s).getReg .x1 = PU 18 := rfl
  have e10 : (hF.res.toState s).getReg .x10 = BitVec.ofNat 64 (smallRad.getD k 0) := by
    simp only [Result.toState_getReg, hF.res, RegFile.get, E.eval, h.s2, hro]
  have p1 : (hF.res.toState s).pc = VF_PC_divmod_limbs32 + 4#64 := rfl
  generalize hF.res.toState s = t1 at *
  obtain ⟨t2, g2, p2, v2, l2, k2, m2⟩ := call_dml_r3 t1 p1 (N / preRad k) _ (headRad_pos k hk).1 (headRad_pos k hk).2
    ⟨h.limbs.1, fun i hi => by rw [m1]; exact h.limbs.2 i hi⟩ e10
    ((k1 .x18 (by decide)).trans h.width) ((k1 .x19 (by decide)).trans h.s3)
  rw [e1] at p2
  rw [dig_next N (by omega)] at l2
  have k12 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x28, .x29] s t2 := k1.trans k2 (by decide) (by decide)
  have m12 : MemEqOutside [(0x1800, 0x1940)] s t2 := fun a ha => (m2 a ha).trans (m1 a)
  have h9 := (k12 .x9 (by decide)).trans h.s1
  have h11 := (k12 .x11 (by decide)).trans h.s2
  have h19 := (k12 .x19 (by decide)).trans h.s3
  have h21 := (k12 .x21 (by decide)).trans h.s5
  have g3 := go_sym hG 4 (by decide) (by decide) t2 p2 (by
    simp only [Result.obligs, hG.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h21, BitVec.add_zero, and_true]
    exact valid8 (by omega) (by omega))
  have hm : ∀ x, (hG.res.toState t2).getMem x = if x = BitVec.ofNat 64 (0x1a00 + 8 * k) then BitVec.ofNat 64 (dig N k) else t2.getMem x :=
    fun x => by simp only [Result.toState_getMem, hG.res, memEval, Addr.eval, E.eval, h21, v2, BitVec.add_zero, dig]
  have k3 : RegsPreserved [.x11, .x21] t2 (hG.res.toState t2) := SymState.regsPreserved (by decide) t2 _
  have m3 := store_frame hm (by omega)
  have hu : (BitVec.ofNat 64 (0x1a00 + 8 * k + 8)).ult 0x1a88#64 = decide (0x1a00 + 8 * k + 8 < 0x1a88) := onat_ult (by omega) (by decide)
  refine ⟨_, ((g1.trans g2).trans g3).mono (by decide), ?_, ?_, (k3 _ (by decide)).trans h9, ?_, (k3 .x18 (by decide)).trans ((k12 .x18 (by decide)).trans h.width), (k3 _ (by decide)).trans h19, ?_, ?_, fun i hi => ?_⟩
  · refine (h.fr.next hsp k12 (by decide) m12 (by simp)).next hsp k3 (by decide) m3 ?_
    simp only [List.mem_singleton, forall_eq]; omega
  · simp only [Result.toState_pc, hG.res, E.eval, CmpOp.eval, BinOp.eval, h21, h9, bv_ofNat_add, hu]
    by_cases h : k + 1 < 17
    · rw [if_pos h, decide_eq_true (by omega)]; rfl
    · rw [if_neg h, decide_eq_false (by omega)]; rfl
  · simp only [Result.toState_getReg, hG.res, RegFile.get, E.eval, BinOp.eval, h11, bv_ofNat_add]; congr 1
  · simp only [Result.toState_getReg, hG.res, RegFile.get, E.eval, BinOp.eval, h21, bv_ofNat_add]; congr 1
  · refine l2.of_memEqOutside (by decide) m3 ?_
    simp only [List.mem_singleton, forall_eq]; omega
  · rw [hm]
    by_cases hik : i = k
    · subst hik; rw [if_pos rfl]
    · rw [if_neg (by rw [onat_inj] <;> omega)]
      exact (h.digs.keep (by omega) m12 (by simp)) i (by omega)

theorem head_end {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} {N : Nat} (s : MachineState)
    (h : HeadI s0 sp sig N 17 s) : ∃ t, Go 2 s t ∧ TriI s0 sp sig N 0 t := by
  have hpc : s.pc = PU 22 := h.pc
  have g := go_sym hH 2 (by decide) (by decide) s hpc (by simp [Result.obligs, hH.res, Oblig.all])
  have k1 : RegsPreserved [.x9, .x20] s (hH.res.toState s) := SymState.regsPreserved (by decide) s _
  have m1 : ∀ a, (hH.res.toState s).getMem a = s.getMem a := fun a => rfl
  refine ⟨_, g, h.fr.next hsp k1 (by decide) (rs := []) (fun a _ => m1 a) (by simp), rfl, ?_, (k1 _ (by decide)).trans h.width, (k1 _ (by decide)).trans h.s3, rfl,
    (k1 _ (by decide)).trans h.s5, h.limbs, h.digs⟩
  simp only [Result.toState_getReg, hH.res, RegFile.get, E.eval, BinOp.eval, h.s5]; rfl

/-- From the entry to the rejection test. -/
theorem digits_run (s : MachineState) (hpc : s.pc = VF_PC_unpack_sig) (hgp : s.getReg .x3 = 0x1000#64) (htp : s.getReg .x4 = 0x1000000#64) (sig : Sig) (hro : RodataAt s) (hsig : readBuffer s 80 S_BYTES = sig)
    (hsp : StackOK s 80) (hhi : (s.getReg .x2).toNat ≤ RO_R0) :
    ∃ t, Go 29689 s t ∧ TriI s (s.getReg .x2).toNat sig (smallN sig) 56 t := by
  have hsp' : 0x200000 ≤ (s.getReg .x2).toNat ∧ (s.getReg .x2).toNat < 2 ^ 64 := by
    have := hsp.2.1; have := (s.getReg .x2).isLt; omega
  obtain ⟨t1, g1, i1⟩ := prologue s hpc hgp htp sig hro hsig hsp hhi
  obtain ⟨t2, g2, i2⟩ := Go.loop (n := 39) (a := 33) (fun _ hi s hs => lim_step hsp' hi s hs) i1
  obtain ⟨t3, g3, i3⟩ := lim_end hsp' t2 i2
  obtain ⟨t4, g4, i4⟩ := Go.loop (n := 17) (a := 570) (fun _ hi s hs => head_step hsp' hi s hs) i3
  obtain ⟨t5, g5, i5⟩ := head_end hsp' t4 i4
  obtain ⟨t6, g6, i6⟩ := tri_loop hsp' (smallN_lt sig) t5 i5
  exact ⟨t6, ((((g1.trans g2).trans g3).trans g4).trans g5 |>.trans g6).mono (by decide), i6⟩

end ShrincsGolfCandidate.S2769.Machine.UnpackU

end -- UnpackHead

section -- UnpackSlots
/-! # Lane U: chain values (instructions 101 to 131) -/

namespace ShrincsGolfCandidate.S2769.Machine.UnpackU

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2795 (FracCodec.decode FracCodec.decode_cons FracCodec.decodeChecked)
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafByteSpecs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.DivLimbs

set_option maxRecDepth 8000

/-! ### Digit bounds -/

theorem smallRad_le : ∀ i < 185, 0 < smallRad.getD i 0 ∧ (14 ≤ i → smallRad.getD i 0 ≤ 512) ∧ (16 ≤ i → smallRad.getD i 0 ≤ 155) ∧ smallRad.getD i 0 < 2 ^ 24 := by decide +kernel
theorem dig_lt (N : Nat) {i : Nat} (h : i < 185) : dig N i < smallRad.getD i 0 := Nat.mod_lt _ (smallRad_le i h).1

/-! ### Expected words -/

/-- Bits 120 of slots 128 through 132, starting with two bits from the end of the stream and then digit 14. -/
def bitT (sig : Sig) (N : Nat) : Nat := dig N 14 * 4 + byt sig 2509 1 / 2 ^ 6
theorem bitT_lt (sig : Sig) (N : Nat) : bitT sig N < 2 ^ 64 := by
  have h2 := dig_lt N (i := 14) (by decide)
  have h3 := (smallRad_le 14 (by decide)).2.1 (by decide)
  have hb := byt_lt sig 2509 1
  unfold bitT; omega
/-- Word that holds bit 120 of slot `i` as its lowest bit. -/
def bitW (sig : Sig) (N i : Nat) : Nat := if i < 64 then byt sig 2583 8 / 2 ^ i else if i < 128 then byt sig 2591 8 / 2 ^ (i - 64) else bitT sig N / 2 ^ (i - 128)
/-- Second word of slot `i`. -/
def slot1 (sig : Sig) (N i : Nat) : Nat := byt sig (15 * i) 15 / 2 ^ 64 + bitW sig N i % 2 * 2 ^ 56 + dig N (16 + i) * 2 ^ 57
/-- Third word of slot `i`. -/
def slot2 (N i : Nat) : Nat := dig N (16 + i) / 2 ^ 7

/-- Slots `0 .. k - 1` are in memory. -/
def Slots (t : MachineState) (sig : Sig) (N k : Nat) : Prop := ∀ i < k,
  t.getMem (BitVec.ofNat 64 (0x2000 + 32 * i)) = BitVec.ofNat 64 (byt sig (15 * i) 15 % 2 ^ 64) ∧
  t.getMem (BitVec.ofNat 64 (0x2000 + 32 * i + 8)) = BitVec.ofNat 64 (slot1 sig N i) ∧ t.getMem (BitVec.ofNat 64 (0x2000 + 32 * i + 16)) = BitVec.ofNat 64 (slot2 N i)

theorem Slots.keep {t u : MachineState} {sig : Sig} {N k : Nat} (h : Slots t sig N k) (hk : k ≤ 133) {rs : List (Nat × Nat)} (hm : MemEqOutside rs t u)
    (hrs : ∀ r ∈ rs, r.2 ≤ 0x2000 ∨ 0x2000 + 32 * k ≤ r.1) : Slots u sig N k := fun i hi => by
  have key : ∀ j < 24, u.getMem (BitVec.ofNat 64 (0x2000 + 32 * i + j)) = t.getMem (BitVec.ofNat 64 (0x2000 + 32 * i + j)) := fun j hj =>
    hm _ fun r hr => by have := hrs r hr; rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  have h0 := key 0 (by decide)
  rw [Nat.add_zero] at h0
  rw [h0, key 8 (by decide), key 16 (by decide)]
  exact h i hi

/-- Salt and counters are in memory. -/
structure Hd (t : MachineState) (sig : Sig) (N : Nat) : Prop where
  r0 : t.getMem 0x1060#64 = BitVec.ofNat 64 (byt sig 2572 8)
  r1 : t.getMem 0x1068#64 = BitVec.ofNat 64 (byt sig 2580 3 + dig N 15 * 2 ^ 24)
  ctr : ∀ l < 4, t.getMem (BitVec.ofNat 64 (0x1070 + 8 * l)) = BitVec.ofNat 64 (dig N l)

theorem Hd.keep {t u : MachineState} {sig : Sig} {N : Nat} (h : Hd t sig N) {rs : List (Nat × Nat)} (hm : MemEqOutside rs t u)
    (hrs : ∀ r ∈ rs, 0x1090 ≤ r.1) : Hd u sig N where
  r0 := (hm _ fun r hr => .inl (lt_of_lt_of_le (by decide) (hrs r hr))).trans h.r0
  r1 := (hm _ fun r hr => .inl (lt_of_lt_of_le (by decide) (hrs r hr))).trans h.r1
  ctr l hl := (hm _ fun r hr => by have := hrs r hr; rw [bv_ofNat_toNat_of_lt (by omega)]; omega).trans (h.ctr l hl)

/-! ### One slot -/

structure SlotI (s0 : MachineState) (sp : Nat) (sig : Sig) (N k : Nat) (t : MachineState) : Prop where
  fr : Fr s0 sp sig t
  s0 : t.getReg .x8 = BitVec.ofNat 64 (80 + 15 * k)
  s3 : t.getReg .x19 = 0x1a00#64
  s4 : t.getReg .x20 = BitVec.ofNat 64 (0x2000 + 32 * k)
  digs : Digs t N 185
  slots : Slots t sig N k
  hd : Hd t sig N

theorem SlotI.next {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} {N k : Nat} {s t : MachineState} (h : SlotI s0 sp sig N k s)
    (hk : k < 133) {clob : List Reg} (hr : RegsPreserved clob s t) (hc : (Reg.x2 ∉ clob ∧ Reg.x3 ∉ clob ∧ Reg.x4 ∉ clob) ∧ Reg.x19 ∉ clob)
    (h8 : t.getReg .x8 = BitVec.ofNat 64 (80 + 15 * k + 15)) (h20 : t.getReg .x20 = BitVec.ofNat 64 (0x2000 + 32 * k + 32))
    (hm : MemEqOutside [(0x2000 + 32 * k, 0x2000 + 32 * k + 24)] s t)
    (h0 : t.getMem (BitVec.ofNat 64 (0x2000 + 32 * k)) = BitVec.ofNat 64 (byt sig (15 * k) 15 % 2 ^ 64))
    (h1 : t.getMem (BitVec.ofNat 64 (0x2000 + 32 * k + 8)) = BitVec.ofNat 64 (slot1 sig N k))
    (h2 : t.getMem (BitVec.ofNat 64 (0x2000 + 32 * k + 16)) = BitVec.ofNat 64 (slot2 N k)) : SlotI s0 sp sig N (k + 1) t where
  fr := h.fr.next hsp hr hc.1 hm (by simp only [List.mem_singleton, forall_eq]; omega)
  s0 := by rw [h8]; congr 1
  s3 := (hr _ hc.2).trans h.s3
  s4 := by rw [h20]; congr 1
  digs := h.digs.keep le_rfl hm (by simp only [List.mem_singleton, forall_eq]; omega)
  slots i hi := by
    by_cases hik : i = k
    · subst hik; exact ⟨h0, h1, h2⟩
    · exact (h.slots.keep (by omega) hm (by simp)) i (by omega)
  hd := h.hd.keep hm (by simp only [List.mem_singleton, forall_eq]; omega)

/-- Three stores of one slot. -/
theorem slot_stores {t u : MachineState} {p : Nat} {a b c : Word} (hp : p < 2 ^ 63) (hm : ∀ x, u.getMem x =
      if x = BitVec.ofNat 64 (p + 16) then c else if x = BitVec.ofNat 64 (p + 8) then b else if x = BitVec.ofNat 64 p then a else t.getMem x) :
    MemEqOutside [(p, p + 24)] t u ∧ u.getMem (BitVec.ofNat 64 p) = a ∧ u.getMem (BitVec.ofNat 64 (p + 8)) = b ∧ u.getMem (BitVec.ofNat 64 (p + 16)) = c := by
  refine ⟨fun x hx => ?_, ?_, ?_, ?_⟩
  · have := hx _ List.mem_cons_self
    have hne : ∀ j < 24, x ≠ BitVec.ofNat 64 (p + j) := by
      rintro j hj rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega
    rw [hm, if_neg (hne 16 (by decide)), if_neg (hne 8 (by decide)), if_neg (by simpa using hne 0 (by decide))]
  · rw [hm, if_neg (by rw [onat_inj] <;> omega), if_neg (by rw [onat_inj] <;> omega), if_pos rfl]
  · rw [hm, if_neg (by rw [onat_inj] <;> omega), if_pos rfl]
  · rw [hm, if_pos rfl]

/-! ### Long signature rows -/

shrincs_block cA := symRun {} (ucut 55 1) (PU 55) 1
shrincs_block cC := symRun {} (ucut 56 3) (PU 56) 3
shrincs_block cD := symRun {} (ucut 59 2) (PU 59) 2
shrincs_block cG := symRun {} (ucut 62 12) (PU 62) 12

structure ChainI (s0 : MachineState) (sp : Nat) (sig : Sig) (N k : Nat) (t : MachineState) : Prop extends SlotI s0 sp sig N k t where
  pc : t.pc = PU (if k < 133 then 55 else 74)
  s1 : t.getReg .x9 = BitVec.ofNat 64 k
  s2 : t.getReg .x18 = 133#64
  s5 : t.getReg .x21 = BitVec.ofNat 64 (bitT sig N)
  s6 : t.getReg .x22 = 2663#64
  s7 : t.getReg .x23 = BitVec.ofNat 64 (0x1a00 + 8 * (16 + k))
  width : t.getReg .x26 = 57#64

theorem sub_imm (a k : Nat) (hk : k ≤ a) (ha : a < 2 ^ 64) : BitVec.ofNat 64 a + BitVec.ofNat 64 (2 ^ 64 - k) = BitVec.ofNat 64 (a - k) := by
  rw [bv_add_neg_imm (by rw [bv_ofNat_toNat_of_lt ha]; exact hk), bv_ofNat_toNat_of_lt ha]

theorem srl_num (x k : Nat) (hx : x < 2 ^ 64) (hk : k < 64) : BitVec.ofNat 64 x >>> ((BitVec.ofNat 64 k).toNat % 64) = BitVec.ofNat 64 (x / 2 ^ k) := by
  rw [bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt hk, bv_shr_ofNat_eq _ _ hx]

theorem byt_lo8 (sig : Sig) (j : Nat) : byt sig j 8 = byt sig j 15 % 2 ^ 64 := by
  have h := byt_sub sig j 15 0 8 (by decide)
  simpa using h

theorem byt_hi7 (sig : Sig) (j : Nat) : byt sig (j + 8) 7 = byt sig j 15 / 2 ^ 64 := by
  have h := byt_sub sig j 15 8 7 (by decide)
  have hlt := byt_lt sig j 15
  have hq : byt sig j 15 / 2 ^ 64 < 2 ^ 56 := by omega
  rw [h, show 8 * 8 = 64 from rfl, show 8 * 7 = 56 from rfl, Nat.mod_eq_of_lt hq]

theorem mid_byte_eq {t : MachineState} {sig : Sig} (h : readBuffer t 80 S_BYTES = sig) (j : Nat) (hj : j < S_BYTES) :
    (t.getByte (BitVec.ofNat 64 (80 + j))).zeroExtend 64 = BitVec.ofNat 64 (byt sig j 1) := by
  have hb : (t.getByte (BitVec.ofNat 64 (80 + j))).toNat = byt sig j 1 := by
    rw [byt, ← rb_num h j 1 (by unfold S_BYTES at hj; omega)]
    apply Nat.eq_of_testBit_eq; intro i
    rw [BitVec.testBit_toNat, BitVec.testBit_toNat]
    by_cases hi : i < 8
    · rw [readBuffer_getLsbD t (80 + j) 1 i hi, show 80 + j + i / 8 = 80 + j by omega, Nat.mod_eq_of_lt hi]
    · rw [BitVec.getLsbD_of_ge _ _ (by omega), BitVec.getLsbD_of_ge _ _ (by omega)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.zeroExtend, BitVec.toNat_setWidth, hb, BitVec.toNat_ofNat]

theorem mid_bit_eq (sig : Sig) (N k : Nat) (hk : k < 128) :
    (byt sig (2583 + k / 8) 1 / 2 ^ (k % 8)) % 2 = bitW sig N k % 2 := by
  have hlt1 : (byt sig (2583 + k / 8) 1 / 2 ^ (k % 8)) % 2 < 2 := Nat.mod_lt _ (by decide)
  have hlt2 : bitW sig N k % 2 < 2 := Nat.mod_lt _ (by decide)
  have htb : ∀ j n i, i < 8 * n → (byt sig j n).testBit i = sig.getLsbD (8 * j + i) := fun j n i hi => by
    rw [byt, Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and, Nat.testBit_div_two_pow, ← BitVec.testBit_toNat, Nat.add_comm]
  have hd : decide ((byt sig (2583 + k / 8) 1 / 2 ^ (k % 8)) % 2 = 1) = decide (bitW sig N k % 2 = 1) := by
    rw [← Nat.testBit_eq_decide_div_mod_eq, htb (2583 + k / 8) 1 (k % 8) (by omega)]
    unfold bitW
    by_cases h64 : k < 64
    · rw [if_pos h64, ← Nat.testBit_eq_decide_div_mod_eq, htb 2583 8 k (by omega)]; congr 1; omega
    · rw [if_neg h64, if_pos hk, ← Nat.testBit_eq_decide_div_mod_eq, htb 2591 8 (k - 64) (by omega)]; congr 1; omega
  by_cases ha : (byt sig (2583 + k / 8) 1 / 2 ^ (k % 8)) % 2 = 1 <;>
    by_cases hb : bitW sig N k % 2 = 1 <;> simp_all

/-- Choice of the byte/word with bit 56. -/
theorem bit_sel (sig : Sig) (N k : Nat) (hk : k < 133) (s : MachineState) (hpc : s.pc = PU 56)
    (hraw : readBuffer s 80 S_BYTES = sig) (h9 : s.getReg .x9 = BitVec.ofNat 64 k)
    (h21 : s.getReg .x21 = BitVec.ofNat 64 (bitT sig N)) (h22 : s.getReg .x22 = 2663#64) :
    ∃ t v6, Go 6 s t ∧ t.pc = PU 62 ∧ v6 < 2 ^ 64 ∧ t.getReg .x6 = BitVec.ofNat 64 v6 ∧
      (v6 / 2 ^ (k % 8)) % 2 = bitW sig N k % 2 ∧ RegsPreserved [.x5, .x6] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  have b5 := bitT_lt sig N
  have g1 := go_sym cC 3 (by decide) (by decide) s hpc (by simp [Result.obligs, cC.res, Oblig.all])
  have hm1 : ∀ a, (cC.res.toState s).getMem a = s.getMem a := fun _ => rfl
  have k1 : RegsPreserved [.x5, .x6] s (cC.res.toState s) := SymState.regsPreserved (by decide) s _
  have v6_1 : (cC.res.toState s).getReg .x6 = BitVec.ofNat 64 (bitT sig N) := by
    simp only [Result.toState_getReg, cC.res, RegFile.get, E.eval, BinOp.eval, h21]
  have hu : (BitVec.ofNat 64 k).ult 128#64 = decide (k < 128) := onat_ult (by omega) (by decide)
  have p1 : (cC.res.toState s).pc = PU (if k < 128 then 59 else 62) := by
    simp only [Result.toState_pc, cC.res, E.eval, CmpOp.eval, h9, hu]
    by_cases h : k < 128 <;> simp only [h] <;> rfl
  generalize cC.res.toState s = t1 at *
  by_cases c1 : k < 128
  · rw [if_pos c1] at p1
    have e9 : t1.getReg .x9 = BitVec.ofNat 64 k := (k1 .x9 (by decide)).trans h9
    have e22 : t1.getReg .x22 = 2663#64 := (k1 .x22 (by decide)).trans h22
    have g2 := go_sym cD 2 (by decide) (by decide) t1 p1 (by simp [Result.obligs, cD.res, Oblig.all])
    have k2 : RegsPreserved [.x5] t1 (cD.res.toState t1) := SymState.regsPreserved (by decide) t1 _
    have hm2 : ∀ a, (cD.res.toState t1).getMem a = t1.getMem a := fun _ => rfl
    have e5 : (cD.res.toState t1).getReg .x5 = BitVec.ofNat 64 (2663 + k / 8) := by
      simp only [Result.toState_getReg, cD.res, RegFile.get, E.eval, BinOp.eval, e9, e22]
      rw [show (3#64 : Word).toNat % 64 = 3 from rfl, bv_shr_ofNat_eq k 3 (by omega), show 2 ^ 3 = 8 from rfl,
          show (2663#64 : Word) = BitVec.ofNat 64 2663 from rfl, bv_ofNat_add]
    have p2 : (cD.res.toState t1).pc = PU 61 := rfl
    generalize cD.res.toState t1 = t2 at *
    have hf : fetch verifyImage t2 = some (.base (.LBU .x6 .x5 0#12)) := by
      have hp2 : t2.pc = VF_PC_unpack_sig + BitVec.ofNat 64 (4 * 61) := by rw [p2]; rfl
      rw [CodeAt.fetch_at codeAt_VF_unpack_sig 61 0x0002c303#32 rfl t2 hp2]; rfl
    have haddr : t2.getReg .x5 + signExtend12 0#12 = BitVec.ofNat 64 (2663 + k / 8) := by rw [e5]; simp [signExtend12]
    have hval : accessValid (t2.getReg .x5 + signExtend12 0#12) 1 = true := by
      rw [haddr]; exact accessValid_of_nat _ 1 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega) (Nat.mod_one _)
    have hstLbu := Steps.of_lbu hf hval
    have g3 : Go 1 t2 _ := ⟨1, 1, le_rfl, le_rfl, hstLbu⟩
    have hm12 : ∀ a, t2.getMem a = s.getMem a := fun a => (hm2 a).trans (hm1 a)
    have hraw2 : readBuffer t2 80 S_BYTES = sig := by
      rw [← hraw]; apply BitVec.eq_of_getLsbD_eq; intro b hb
      rw [readBuffer_getLsbD t2 80 S_BYTES b hb, readBuffer_getLsbD s 80 S_BYTES b hb]; unfold MachineState.getByte; rw [hm12]
    refine ⟨_, byt sig (2583 + k / 8) 1, ((g1.trans g2).trans g3).mono (by decide), ?_, lt_trans (byt_lt sig _ 1) (by decide), ?_,
      mid_bit_eq sig N k c1, (k1.trans k2 (fun _ h => h) (by decide)).trans (fun r hr => by
        rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (fun h => hr (by subst h; decide))]) (fun _ h => h) (fun _ h => h),
      fun a => by rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hm12]⟩
    · change t2.pc + 4#64 = PU 62; rw [p2]; rfl
    · rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr,
          show 2663 + k / 8 = 80 + (2583 + k / 8) by omega]
      exact mid_byte_eq hraw2 (2583 + k / 8) (by unfold S_BYTES; omega)
  · rw [if_neg c1] at p1
    refine ⟨t1, bitT sig N, g1.mono (by decide), p1, b5, v6_1, ?_, k1, hm1⟩
    unfold bitW
    rw [if_neg (by omega), if_neg c1, show k % 8 = k - 128 by omega]

set_option maxHeartbeats 800000 in
theorem chain_step {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} {N k : Nat} (hk : k < 133) (s : MachineState)
    (h : ChainI s0 sp sig N k s) : ∃ t, Go 127 s t ∧ ChainI s0 sp sig N (k + 1) t := by
  have hpc := h.pc
  rw [if_pos hk] at hpc
  let j := cA.res.toState s
  have g1 := go_sym cA 1 (by decide) (by decide) s hpc trivial
  have kj : RegsPreserved [.x25] s j := SymState.regsPreserved rfl s _
  have j20 : j.getReg .x20 = BitVec.ofNat 64 (0x2000 + 32 * k) := h.s4
  have j23 : j.getReg .x23 = BitVec.ofNat 64 (0x1a00 + 8 * (16 + k)) := h.s7
  have j8 : j.getReg .x8 = BitVec.ofNat 64 (80 + 15 * k) := h.s0
  have jraw : readBuffer j 80 S_BYTES = sig := h.fr.raw
  have validRead : accessValid (j.getReg .x23) 8 = true := by
    rw [j23]; exact valid8 (by omega) (by omega)
  have validLow : accessValid (j.getReg .x20) 8 = true := by
    rw [j20]; exact valid8 (by omega) (by omega)
  have validHigh : accessValid (j.getReg .x20 + 8#64) 8 = true := by
    rw [j20, show (8#64 : Word) = BitVec.ofNat 64 8 by rfl, bv_ofNat_add]
    exact valid8 (by omega) (by omega)
  obtain ⟨t4, g4, p4, w8_4, k4, spill4, high4, m4⟩ :=
    rowRecipe_run j rfl sig jraw (80 + 15 * k) 57 (by omega) (by decide)
      j8 h.width validRead validLow validHigh
      (by rw [j20, bv_ofNat_toNat_of_lt (by omega)]; omega)
      (by rw [j20, j23]; intro he; have hh := (onat_inj (by omega) (by omega)).mp he; omega)
  have p4' : t4.pc = PU 56 := by
    rw [p4]; simp [j, Result.toState_getReg, cA.res, RegFile.get, E.eval]
  have hd : j.getMem (j.getReg .x23) = BitVec.ofNat 64 (dig N (16 + k)) := by
    rw [j23]; exact h.digs _ (by omega)
  have frame4 : MemEqOutside [(0x2000 + 32 * k, 0x2000 + 32 * k + 16)] s t4 := by
    intro x haway
    rw [m4, j20, show (8#64 : Word) = BitVec.ofNat 64 8 by rfl, bv_ofNat_add]
    have away (i : Nat) (hi : i < 16) : x ≠ BitVec.ofNat 64 (0x2000 + 32 * k + i) := by
      intro hx
      have hout := haway (0x2000 + 32 * k, 0x2000 + 32 * k + 16) List.mem_cons_self
      rw [hx, bv_ofNat_toNat_of_lt (by omega)] at hout
      omega
    rw [if_neg (away 8 (by decide)), if_neg (by simpa using away 0 (by decide))]
    rfl
  have k14 := kj.trans k4  (c := .x25 :: recipeClob) (by decide) (by decide)
  have f4 := h.fr.next hsp k14 (by decide) frame4 (by simp only [List.mem_singleton, forall_eq]; omega)
  obtain ⟨t5, v6, g5, p5, hv6lt, h6_5, hbit5, k5, m5⟩ := bit_sel sig N k hk t4 p4' f4.raw
    ((k14 _ (by decide)).trans h.s1) ((k14 _ (by decide)).trans h.s5) ((k14 _ (by decide)).trans h.s6)
  have k15 := k14.trans k5  (c := [.x5, .x6, .x25] ++ recipeClob) (by decide) (by decide)
  have h8 := (k5 .x8 (by decide)).trans w8_4
  have h9 := (k15 .x9 (by decide)).trans h.s1
  have h10 := (k5 .x10 (by decide)).trans high4
  rw [hd, show 80 + 15 * k + 8 - 80 = 15 * k + 8 by omega, show 57 / 8 = 7 by decide, byt_hi7] at h10
  have h18 := (k15 .x18 (by decide)).trans h.s2
  have h20 := (k15 .x20 (by decide)).trans h.s4
  have h23 := (k15 .x23 (by decide)).trans h.s7
  have h28 := (k5 .x28 (by decide)).trans (spill4.trans hd)
  have g6 := go_sym cG 12 (by decide) (by decide) t5 p5 (by
    simp only [Result.obligs, cG.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h20, bv_ofNat_add, and_true]
    exact ⟨valid8 (by omega) (by omega), valid8 (by omega) (by omega)⟩)
  have hL := byt_lt sig (15 * k) 15
  have hD := dig_lt N (i := 16 + k) (by omega)
  have hD' := (smallRad_le (16 + k) (by omega)).2.2.1 (by omega)
  have hA : byt sig (15 * k) 15 / 2 ^ 64 < 2 ^ 56 := by omega
  have h7_eq : BitVec.ofNat 64 k &&& 7#64 = BitVec.ofNat 64 (k % 8) := by
    rw [show (7#64 : Word) = BitVec.ofNat 64 (2 ^ 3 - 1) from rfl, bv_and_mask_eq _ 3 (by decide), bv_ofNat_toNat_of_lt (by omega)]; rfl
  have eb : (BitVec.ofNat 64 v6 >>> ((BitVec.ofNat 64 k &&& 7#64).toNat % 64)) &&& 1#64 = BitVec.ofNat 64 (bitW sig N k % 2) := by
    rw [h7_eq, srl_num _ _ hv6lt (by omega), show (1#64 : Word) = BitVec.ofNat 64 (2 ^ 1 - 1) from rfl, bv_and_mask_eq _ 1 (by decide),
      bv_ofNat_toNat_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) hv6lt), pow_one, hbit5]
  have e2 : (BitVec.ofNat 64 (byt sig (15 * k) 15 / 2 ^ 64) ||| BitVec.ofNat 64 (bitW sig N k % 2) <<< 56) ||| BitVec.ofNat 64 (dig N (16 + k)) <<< 57 =
      BitVec.ofNat 64 (slot1 sig N k) := by
    rw [or_glue hA (by decide), or_glue (by omega) (by decide), slot1]
  have e3 : BitVec.ofNat 64 (dig N (16 + k)) >>> 7 = BitVec.ofNat 64 (slot2 N k) := by
    rw [bv_shr_ofNat_eq _ _ (by omega), slot2]
  have m6 : ∀ x, (cG.res.toState t5).getMem x = if x = BitVec.ofNat 64 (0x2000 + 32 * k + 16) then BitVec.ofNat 64 (slot2 N k) else
      if x = BitVec.ofNat 64 (0x2000 + 32 * k + 8) then BitVec.ofNat 64 (slot1 sig N k) else
      if x = BitVec.ofNat 64 (0x2000 + 32 * k) then BitVec.ofNat 64 (byt sig (15 * k) 15 % 2 ^ 64) else s.getMem x := fun x => by
    rw [← e2, ← e3, ← eb]
    simp only [Result.toState_getMem, cG.res, memEval, Addr.eval, E.eval, BinOp.eval, h20, h28, h6_5, h9, h10, bv_ofNat_add]
    by_cases second : x = BitVec.ofNat 64 (0x2000 + 32 * k + 16)
    · rw [if_pos second, if_pos second]; rfl
    rw [if_neg second, if_neg second]
    by_cases first : x = BitVec.ofNat 64 (0x2000 + 32 * k + 8)
    · rw [if_pos first, if_pos first]
      change (_ ||| _) ||| _ = (_ ||| _) ||| _
      rw [BitVec.or_assoc, BitVec.or_assoc, BitVec.or_comm (BitVec.ofNat 64 (dig N (16 + k)) <<< 57)]
      rfl
    rw [if_neg first, if_neg first, m5, m4, j20, hd, show (8#64 : Word) = BitVec.ofNat 64 8 by rfl,
      bv_ofNat_add, if_neg first, show 80 + 15 * k - 80 = 15 * k by omega, byt_lo8]
    rfl
  obtain ⟨m, q0, q1, q2⟩ := slot_stores (by omega) m6
  have k6 : RegsPreserved [.x6, .x7, .x9, .x10, .x20, .x23, .x29] t5 (cG.res.toState t5) := SymState.regsPreserved (by decide) t5 _
  have k16 := k15.trans k6 (c := [.x5, .x6, .x7, .x9, .x10, .x20, .x23, .x25, .x29] ++ recipeClob) (by decide) (by decide)
  have hu : (BitVec.ofNat 64 (k + 1)).ult 133#64 = decide (k + 1 < 133) := onat_ult (by omega) (by decide)
  refine ⟨_, (((g1.trans g4).trans g5).trans g6).mono (by decide), h.toSlotI.next hsp (by omega) k16 (by decide) ?_ ?_ m q0 q1 q2, ?_, ?_,
    (k16 _ (by decide)).trans h.s2, (k16 _ (by decide)).trans h.s5, (k16 _ (by decide)).trans h.s6, ?_, (k16 _ (by decide)).trans h.width⟩
  · rw [(k6 .x8 (by decide)).trans h8]
  · simp only [Result.toState_getReg, cG.res, RegFile.get, E.eval, BinOp.eval, h20, bv_ofNat_add]
  · simp only [Result.toState_pc, cG.res, E.eval, CmpOp.eval, BinOp.eval, h9, h18, bv_ofNat_add, hu]
    by_cases h : k + 1 < 133 <;> simp only [h] <;> rfl
  · simp only [Result.toState_getReg, cG.res, RegFile.get, E.eval, BinOp.eval, h9, bv_ofNat_add]
  · simp only [Result.toState_getReg, cG.res, RegFile.get, E.eval, BinOp.eval, h23, bv_ofNat_add]; congr 1

/-- The loop. -/
theorem slots_run {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} {N : Nat} (s : MachineState)
    (h : ChainI s0 sp sig N 0 s) : ∃ t, Go 16891 s t ∧ ChainI s0 sp sig N 133 t :=
  Go.loop (n := 133) (a := 127) (fun _ hi s hs => chain_step hsp hi s hs) h

end ShrincsGolfCandidate.S2769.Machine.UnpackU

end -- UnpackSlots

section -- UnpackTail
/-! # Lane U: counters, salt, bit setup (39 to 63), carried remainders (89 to 111), test & epilogue -/

namespace ShrincsGolfCandidate.S2769.Machine.UnpackU

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2795 (FracCodec.decode FracCodec.decode_cons FracCodec.decodeChecked)
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafByteSpecs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.DivLimbs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### 39 to 58 -/

shrincs_block eP := symRun {} (ucut 38 5) (PU 38) 29
shrincs_block eE := symRun {} (ucut 43 5) (PU 43) 5
shrincs_block eG := symRun {} (ucut 48 7) (PU 48) 7

/-- Digits, constants and frame between the loops. -/
structure MidI (s0 : MachineState) (sp : Nat) (sig : Sig) (N : Nat) (t : MachineState) : Prop where
  fr : Fr s0 sp sig t
  s3 : t.getReg .x19 = 0x1a00#64
  digs : Digs t N 185

theorem MidI.next {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} {N : Nat} {s t : MachineState} (h : MidI s0 sp sig N s)
    {clob : List Reg} (hr : RegsPreserved clob s t) (hc : (Reg.x2 ∉ clob ∧ Reg.x3 ∉ clob ∧ Reg.x4 ∉ clob) ∧ Reg.x19 ∉ clob)
    {rs : List (Nat × Nat)} (hm : MemEqOutside rs s t) (hrs : ∀ r ∈ rs, 0x1060 ≤ r.1 ∧ r.2 ≤ 0x1070 ∨ 0x1090 ≤ r.1 ∧ r.2 ≤ 0x10e0) : MidI s0 sp sig N t where
  fr := h.fr.next hsp hr hc.1 hm fun r hr => .inl (hrs r hr)
  s3 := (hr _ hc.2).trans h.s3
  digs := h.digs.keep le_rfl hm fun r hr => by have := hrs r hr; omega

/-- Digit `i` loaded at a fixed offset from `s3`. -/
theorem MidI.at {s0 : MachineState} {sp : Nat} {sig : Sig} {N : Nat} {t : MachineState} (h : MidI s0 sp sig N t) (i : Nat) (hi : i < 185) :
    t.getMem (t.getReg .x19 + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 (dig N i) := by
  rw [h.s3, show (0x1a00#64 : Word) = BitVec.ofNat 64 0x1a00 from rfl, bv_ofNat_add, h.digs i hi]

theorem dig_zero_lt4 (N l : Nat) (hl : l < 4) : dig N l = 0 := by
  have hr : smallRad.getD l 0 = 1 := by interval_cases l <;> decide
  rw [dig, hr, Nat.mod_one]

/-- The final partial stream byte, as `lbu` reads it, contains six stream bits followed by two chain bits. -/
theorem last_byte {t : MachineState} {sig : Sig} (h : readBuffer t 80 S_BYTES = sig) : (extractByte (t.getMem 2584#64) 5).zeroExtend 64 = BitVec.ofNat 64 (byt sig 2509 1) := by
  have e : (extractByte (t.getMem 2584#64) 5) = t.getByte 2589#64 := rfl
  have hb : (t.getByte 2589#64).toNat = byt sig 2509 1 := by
    rw [byt, ← rb_num h 2509 1 (by decide)]
    apply Nat.eq_of_testBit_eq; intro i
    rw [BitVec.testBit_toNat, BitVec.testBit_toNat]
    by_cases hi : i < 8
    · rw [readBuffer_getLsbD t (80 + 2509) 1 i hi, show 80 + 2509 + i / 8 = 2589 by omega, Nat.mod_eq_of_lt hi]
    · rw [BitVec.getLsbD_of_ge _ _ (by omega), BitVec.getLsbD_of_ge _ _ (by omega)]
  rw [e]
  apply BitVec.eq_of_toNat_eq
  have := byt_lt sig 2509 1
  rw [BitVec.zeroExtend, BitVec.toNat_setWidth, hb, BitVec.toNat_ofNat]

/-- The high bits of chain-like values 128 through 132, in `s5`, start with the two chain bits from the partial stream byte and continue with digit 14. -/
theorem bit_load {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} {N : Nat} (s : MachineState) (h : MidI s0 sp sig N s)
    (hpc : s.pc = PU 38) : ∃ t, Go 5 s t ∧ t.pc = PU 43 ∧ MidI s0 sp sig N t ∧ t.getReg .x21 = BitVec.ofNat 64 (bitT sig N) ∧ ∀ a, t.getMem a = s.getMem a := by
  have v := h.at 14 (by decide)
  have w := last_byte h.fr.raw
  have hB := byt_lt sig 2509 1
  have g1 := go_sym eP 5 (by decide) (by decide) s hpc (by
    simp only [Result.obligs, eP.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h.s3, h.fr.gp, and_true]; decide)
  have i1 := h.next hsp (SymState.regsPreserved (clob := [.x6, .x21]) (by decide) s _) (by decide) (t := eP.res.toState s) (rs := []) (fun a _ => rfl) (by simp)
  refine ⟨_, g1, rfl, i1, ?_, fun a => rfl⟩
  have e : (eP.res.toState s).getReg .x21 = s.getMem (s.getReg .x19 + BitVec.ofNat 64 (8 * 14)) <<< 2 ||| (extractByte (s.getMem 2584#64) 5).zeroExtend 64 >>> 6 := by
    simp only [Result.toState_getReg, eP.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h.fr.gp]; rfl
  rw [e, v, w, bv_shr_ofNat_eq _ _ (by omega), BitVec.or_comm, or_glue (show byt sig 2509 1 / 2 ^ 6 < 2 ^ 2 by omega) (by decide), bitT]
  exact congrArg _ (by omega)

/-- The stores affect only the two words of the destination row. -/
theorem row_store_frame {s t : MachineState} {p : Nat} {lo hi : Word} (hp : p + 16 < 2 ^ 64)
    (hm : ∀ a, t.getMem a = if a = BitVec.ofNat 64 (p + 8) then hi
      else if a = BitVec.ofNat 64 p then lo else s.getMem a) :
    MemEqOutside [(p, p + 16)] s t := by
  intro a ha
  have away (i : Nat) (hi : i < 16) : a ≠ BitVec.ofNat 64 (p + i) := by
    intro e
    have := ha _ List.mem_cons_self
    rw [e, bv_ofNat_toNat_of_lt (by omega)] at this
    omega
  rw [hm, if_neg (away 8 (by decide)), if_neg (by simpa using away 0 (by decide))]

theorem mid_run {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} {N : Nat} (s : MachineState) (h : MidI s0 sp sig N s)
    (hctr0 : ∀ l < 4, s0.getMem (BitVec.ofNat 64 (0x1070 + 8 * l)) = 0#64)
    (hpc : s.pc = PU 38) : ∃ t, Go 101 s t ∧ ChainI s0 sp sig N 0 t := by
  obtain ⟨t0, g0, p0, i0, a0, m0⟩ := bit_load hsp s h hpc
  have hc : ∀ l < 4, t0.getMem (BitVec.ofNat 64 (0x1070 + 8 * l)) = BitVec.ofNat 64 (dig N l) := fun l hl => by
    rw [dig_zero_lt4 N l hl, m0, h.fr.mem _ (by
      intro r hr
      simp only [wrk, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rw [bv_ofNat_toNat_of_lt (by omega)]
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega), hctr0 l hl]
  let j := eE.res.toState t0
  have gj := go_sym eE 5 (by decide) (by decide) t0 p0 trivial
  have rj : RegsPreserved [.x8, .x20, .x23, .x25, .x26] t0 j := SymState.regsPreserved rfl t0 _
  have j20 : j.getReg .x20 = 0x1060#64 := by
    simp [j, Result.toState_getReg, eE.res, RegFile.get, E.eval, BinOp.eval, i0.fr.gp]
  have j23 : j.getReg .x23 = 0x1a78#64 := by
    simp [j, Result.toState_getReg, eE.res, RegFile.get, E.eval, BinOp.eval, i0.s3]
  have j8 : j.getReg .x8 = 2652#64 := by
    simp [j, Result.toState_getReg, eE.res, RegFile.get, E.eval, BinOp.eval, i0.fr.gp]
  obtain ⟨t, gt, ret, cursor, rt, _, _, stores⟩ :=
    rowRecipe_run j rfl sig i0.fr.raw 2652 24 (by decide) (by decide) j8 rfl
      (by rw [j23]; decide) (by rw [j20]; decide) (by rw [j20]; decide) (by rw [j20]; decide) (by rw [j20, j23]; decide)
  have spill : j.getMem 0x1a78#64 = BitVec.ofNat 64 (dig N 15) := i0.digs 15 (by decide)
  have joined := or_glue (byt_lt sig 2580 3) (b := dig N 15) (by decide : 24 < 64)
  have hm : ∀ a, t.getMem a = if a = 0x1068#64 then BitVec.ofNat 64 (byt sig 2580 3 + dig N 15 * 2 ^ 24)
      else if a = 0x1060#64 then BitVec.ofNat 64 (byt sig 2572 8) else t0.getMem a := by
    intro a; rw [stores, j20, j23, spill]; exact congrArg (fun w => if a = 0x1068#64 then w else _) joined
  have kept := rj.trans rt (c := [.x20, .x23, .x25, .x26] ++ recipeClob) (by decide) (by decide)
  have mt := i0.next hsp kept (by decide) (row_store_frame (p := 0x1060) (by decide) hm) (by simp)
  have ht : t.pc = PU 48 := by
    rw [ret]; simp [j, Result.toState_getReg, eE.res, RegFile.get, E.eval]
  let u := eG.res.toState t
  have gu := go_sym eG 7 (by decide) (by decide) t ht trivial
  have ru : RegsPreserved [.x8, .x9, .x18, .x20, .x22, .x23, .x26] t u := SymState.regsPreserved rfl t _
  have mu := mt.next hsp ru (by decide) (rs := []) (fun a _ => rfl) (by simp)
  refine ⟨u, (((g0.trans gj).trans gt).trans gu).mono (by decide),
    ⟨mu.fr, rfl, mu.s3, rfl, mu.digs, fun i hi => absurd hi (by omega), ⟨?_, ?_, fun l hl => ?_⟩⟩, rfl, rfl, rfl,
    (ru _ (by decide)).trans ((kept _ (by decide)).trans a0), ?_, ?_, rfl⟩
  · change t.getMem 0x1060#64 = _; rw [hm, if_neg (by decide), if_pos rfl]
  · change t.getMem 0x1068#64 = _; rw [hm, if_pos rfl]
  · change t.getMem _ = _; rw [hm, if_neg (by rw [onat_inj] <;> omega), if_neg (by rw [onat_inj] <;> omega), hc l hl]
  · simp [u, Result.toState_getReg, eG.res, RegFile.get, E.eval, cursor]
  · simp [u, Result.toState_getReg, eG.res, RegFile.get, E.eval, BinOp.eval, mt.s3]

/-! ### Carried remainders -/

shrincs_block rA := symRun {} (ucut 74 5) (PU 74) 5
shrincs_block carryRowCall := symRun {} (ucut 79 1) (PU 79) 1
shrincs_block carryRowNext := symRun {} (ucut 80 3) (PU 80) 3

/-- Remainders `0 .. k - 1` are in memory. -/
def Cars (t : MachineState) (sig : Sig) (N k : Nat) : Prop := ∀ c < k,
  t.getMem (BitVec.ofNat 64 (0x10a0 + 16 * c)) = BitVec.ofNat 64 (byt sig (2510 + 13 * c) 8) ∧
  t.getMem (BitVec.ofNat 64 (0x10a0 + 16 * c + 8)) = BitVec.ofNat 64 (byt sig (2510 + 13 * c + 8) 5 + dig N (10 + c) * 2 ^ 40)

structure CarI (s0 : MachineState) (sp : Nat) (sig : Sig) (N k : Nat) (t : MachineState) : Prop extends MidI s0 sp sig N t where
  slots : Slots t sig N 133
  hd : Hd t sig N
  pc : t.pc = PU (if k < 4 then 79 else 83)
  s0 : t.getReg .x8 = BitVec.ofNat 64 (2590 + 13 * k)
  s2 : t.getReg .x18 = 0x10e0#64
  s4 : t.getReg .x20 = BitVec.ofNat 64 (0x10a0 + 16 * k)
  s7 : t.getReg .x23 = BitVec.ofNat 64 (0x1a00 + 8 * (10 + k))
  width : t.getReg .x26 = 40#64
  cars : Cars t sig N k

theorem car_start {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} {N : Nat} (s : MachineState)
    (h : ChainI s0 sp sig N 133 s) : ∃ t, Go 5 s t ∧ CarI s0 sp sig N 0 t := by
  have g := go_sym rA 5 (by decide) (by decide) s h.pc (by simp [Result.obligs, rA.res, Oblig.all])
  have k1 : RegsPreserved [.x8, .x18, .x20, .x23, .x26] s (rA.res.toState s) := SymState.regsPreserved (by decide) s _
  refine ⟨_, g, ⟨h.fr.next hsp k1 (by decide) (rs := []) (fun a _ => rfl) (by simp), h.s3, h.digs⟩, h.slots, ⟨h.hd.r0, h.hd.r1, h.hd.ctr⟩, rfl, ?_, ?_, ?_, ?_, rfl,
    fun c hc => absurd hc (by omega)⟩
  · simp only [Result.toState_getReg, rA.res, RegFile.get, E.eval, BinOp.eval, h.fr.gp]; rfl
  · simp only [Result.toState_getReg, rA.res, RegFile.get, E.eval, BinOp.eval, h.fr.gp]; rfl
  · simp only [Result.toState_getReg, rA.res, RegFile.get, E.eval, BinOp.eval, h.fr.gp]; rfl
  · simp only [Result.toState_getReg, rA.res, RegFile.get, E.eval, BinOp.eval, h.s3]; rfl

/-- One complete carried-row iteration, including the loop back edge. -/
theorem rowRecipeCarry_run (s : MachineState) (pc : s.pc = 0x123c#64)
    (sig : Sig) (raw : readBuffer s 80 S_BYTES = sig) (p : Nat)
    (fit : 80 ≤ p ∧ p + 13 ≤ 2837) (cursor : s.getReg .x8 = BitVec.ofNat 64 p)
    (shift : s.getReg .x26 = 40#64) (readOk : accessValid (s.getReg .x23) 8 = true)
    (lowOk : accessValid (s.getReg .x20) 8 = true) (highOk : accessValid (s.getReg .x20 + 8#64) 8 = true)
    (disjoint : 2856 ≤ (s.getReg .x20).toNat) (separate : s.getReg .x23 ≠ s.getReg .x20) :
    ∃ t, Go 100 s t ∧
      t.pc = (if (s.getReg .x20 + 16#64).ult (s.getReg .x18) then 0x123c#64 else 0x124c#64) ∧
      t.getReg .x8 = BitVec.ofNat 64 (p + 13) ∧ t.getReg .x20 = s.getReg .x20 + 16#64 ∧
      t.getReg .x23 = s.getReg .x23 + 8#64 ∧ t.getReg .x26 = 40#64 ∧
      RegsPreserved ([.x20, .x23, .x25] ++ recipeClob) s t ∧
      ∀ a, t.getMem a =
        if a = s.getReg .x20 + 8#64 then
          BitVec.ofNat 64 (byt sig (p + 8 - 80) 5) ||| (s.getMem (s.getReg .x23) <<< 40)
        else if a = s.getReg .x20 then BitVec.ofNat 64 (byt sig (p - 80) 8)
        else s.getMem a := by
  let j := carryRowCall.res.toState s
  have call := go_sym carryRowCall 1 (by decide) (by decide) s pc trivial
  have x20 : j.getReg .x20 = s.getReg .x20 := rfl
  have x23 : j.getReg .x23 = s.getReg .x23 := rfl
  obtain ⟨u, ⟨k, c, hk, hc, row⟩, upc, ucur, kept, _, _, rowMem⟩ :=
    rowRecipe_run j rfl sig raw p 40 (by omega) (by decide) cursor shift
      (by rw [x23]; exact readOk) (by rw [x20]; exact lowOk)
      (by rw [x20]; exact highOk) (by rw [x20]; exact disjoint)
      (by rw [x23, x20]; exact separate)
  have nextPC : u.pc = 0x1240#64 := by
    rw [upc]
    simp [j, Result.toState_getReg, carryRowCall.res, RegFile.get, E.eval]
  let t := carryRowNext.res.toState u
  have back := go_sym carryRowNext 3 (by decide) (by decide) u nextPC trivial
  have tkeep : RegsPreserved [.x20, .x23] u t := SymState.regsPreserved rfl u _
  have keep18 : u.getReg .x18 = s.getReg .x18 := kept _ (by decide)
  have keep20 : u.getReg .x20 = s.getReg .x20 := (kept _ (by decide)).trans x20
  have keep23 : u.getReg .x23 = s.getReg .x23 := (kept _ (by decide)).trans x23
  have callKeep : RegsPreserved [.x25] s j := SymState.regsPreserved rfl s _
  have firstKeep := callKeep.trans kept (c := .x25 :: recipeClob) (by decide) (by decide)
  have keep := firstKeep.trans tkeep (c := [.x20, .x23, .x25] ++ recipeClob) (by decide) (by decide)
  refine ⟨t, ((call.trans (show Go 96 j u from ⟨k, c, hk, hc, row⟩)).trans back).mono (by decide),
    ?_, (tkeep _ (by decide)).trans ucur, ?_, ?_, (tkeep _ (by decide)).trans ((kept _ (by decide)).trans shift), keep, ?_⟩
  · change (if (u.getReg .x20 + 16#64).ult (u.getReg .x18) then 0x123c#64 else 0x124c#64) = _
    rw [keep20, keep18]
  · change u.getReg .x20 + 16#64 = _
    rw [keep20]
  · change u.getReg .x23 + 8#64 = _
    rw [keep23]
  · intro a
    change u.getMem a = _
    rw [rowMem, x20, x23]
    rfl


theorem car_step {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} {N k : Nat} (hk : k < 4) (s : MachineState)
    (h : CarI s0 sp sig N k s) : ∃ t, Go 100 s t ∧ CarI s0 sp sig N (k + 1) t := by
  have hpc := h.pc
  rw [if_pos hk] at hpc
  have validRead : accessValid (s.getReg .x23) 8 = true := by
    rw [h.s7]; exact valid8 (by omega) (by omega)
  have validLow : accessValid (s.getReg .x20) 8 = true := by
    rw [h.s4]; exact valid8 (by omega) (by omega)
  have validHigh : accessValid (s.getReg .x20 + 8#64) 8 = true := by
    rw [h.s4, show (8#64 : Word) = BitVec.ofNat 64 8 by rfl, bv_ofNat_add]
    exact valid8 (by omega) (by omega)
  obtain ⟨t, g, pc, cursor, dest, spill, width, kept, stores⟩ := rowRecipeCarry_run s hpc sig h.fr.raw (2590 + 13 * k)
    (by omega) h.s0 h.width validRead validLow validHigh
    (by rw [h.s4, bv_ofNat_toNat_of_lt (by omega)]; omega)
    (by rw [h.s4, h.s7]; intro e; have he := (onat_inj (by omega) (by omega)).mp e; omega)
  have hm : ∀ x, t.getMem x = if x = BitVec.ofNat 64 (0x10a0 + 16 * k + 8) then
      BitVec.ofNat 64 (byt sig (2510 + 13 * k + 8) 5 + dig N (10 + k) * 2 ^ 40) else
      if x = BitVec.ofNat 64 (0x10a0 + 16 * k) then BitVec.ofNat 64 (byt sig (2510 + 13 * k) 8) else s.getMem x := by
    intro x
    rw [stores, h.s4, h.s7, h.digs _ (by omega), show (8#64 : Word) = BitVec.ofNat 64 8 by rfl, bv_ofNat_add,
      show 2590 + 13 * k + 8 - 80 = 2510 + 13 * k + 8 by omega, show 2590 + 13 * k - 80 = 2510 + 13 * k by omega,
      or_glue (byt_lt sig _ 5) (by decide)]
  have hf := row_store_frame (by omega) hm
  have mt := h.toMidI.next hsp kept (by decide) hf (by simp only [List.mem_singleton, forall_eq]; omega)
  have hu : (BitVec.ofNat 64 (0x10a0 + 16 * k + 16)).ult 0x10e0#64 = decide (0x10a0 + 16 * k + 16 < 0x10e0) := onat_ult (by omega) (by decide)
  refine ⟨t, g, mt, h.slots.keep le_rfl hf (by simp only [List.mem_singleton, forall_eq]; omega),
    h.hd.keep hf (by simp only [List.mem_singleton, forall_eq]; omega), ?_, ?_, (kept _ (by decide)).trans h.s2, ?_, ?_, width, fun c hc => ?_⟩
  · rw [pc, h.s4, h.s2, show (16#64 : Word) = BitVec.ofNat 64 16 by rfl, bv_ofNat_add, hu]
    by_cases h : k + 1 < 4
    · rw [if_pos h, decide_eq_true (by omega)]; rfl
    · rw [if_neg h, decide_eq_false (by omega)]; rfl
  · rw [cursor]; congr 1
  · rw [dest, h.s4, show (16#64 : Word) = BitVec.ofNat 64 16 by rfl, bv_ofNat_add]; congr 1
  · rw [spill, h.s7, show (8#64 : Word) = BitVec.ofNat 64 8 by rfl, bv_ofNat_add]; congr 1
  · rw [hm, hm]
    by_cases hck : c = k
    · subst hck
      exact ⟨by rw [if_neg (by rw [onat_inj] <;> omega), if_pos rfl], by rw [if_pos rfl]⟩
    · rw [if_neg (by rw [onat_inj] <;> omega), if_neg (by rw [onat_inj] <;> omega), if_neg (by rw [onat_inj] <;> omega), if_neg (by rw [onat_inj] <;> omega)]
      exact h.cars c (by omega)

/-! ### Top remainder and fallthrough to the verifier -/

shrincs_block uA := symRun {} (ucut 83 4) (PU 83) 4

theorem top_run {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} {N : Nat} (s : MachineState)
    (h : CarI s0 sp sig N 4 s) : ∃ t, Go 82 s t ∧ t.pc = VF_PC_vf_start + 4#64 ∧ MidI s0 sp sig N t ∧ Slots t sig N 133 ∧ Hd t sig N ∧ Cars t sig N 4 ∧
      t.getMem (BitVec.ofNat 64 0x1090) = BitVec.ofNat 64 (byt sig 2562 8) ∧ t.getMem (BitVec.ofNat 64 0x1098) = BitVec.ofNat 64 (byt sig 2570 2 + dig N 9 * 2 ^ 16) := by
  let j := uA.res.toState s
  have gj := go_sym uA 4 (by decide) (by decide) s h.pc trivial
  have rj : RegsPreserved [.x20, .x23, .x25, .x26] s j := SymState.regsPreserved rfl s _
  have j20 : j.getReg .x20 = 0x1090#64 := by
    simp [j, Result.toState_getReg, uA.res, RegFile.get, E.eval, BinOp.eval, h.s4]
  have j23 : j.getReg .x23 = 0x1a48#64 := by
    simp [j, Result.toState_getReg, uA.res, RegFile.get, E.eval, BinOp.eval, h.s3]
  obtain ⟨t, g, pc, _, rt, _, _, stores⟩ := rowRecipe_run j rfl sig h.fr.raw 2642 16 (by decide) (by decide) h.s0 rfl
    (by rw [j23]; decide) (by rw [j20]; decide) (by rw [j20]; decide) (by rw [j20]; decide) (by rw [j20, j23]; decide)
  have dig9 : j.getMem 0x1a48#64 = BitVec.ofNat 64 (dig N 9) := h.digs 9 (by decide)
  have hm : ∀ a, t.getMem a = if a = 0x1098#64 then BitVec.ofNat 64 (byt sig 2570 2 + dig N 9 * 2 ^ 16)
      else if a = 0x1090#64 then BitVec.ofNat 64 (byt sig 2562 8) else s.getMem a := by
    intro a; rw [stores, j20, j23, dig9]
    exact congrArg (fun w => if a = 0x1098#64 then w else _) (or_glue (byt_lt sig _ 2) (by decide))
  have hf := row_store_frame (p := 0x1090) (by decide) hm
  have kept := rj.trans rt (c := [.x20, .x23, .x25, .x26] ++ recipeClob) (by decide) (by decide)
  have mt := h.toMidI.next hsp kept (by decide) hf (by simp)
  refine ⟨t, (gj.trans g).mono (by decide), ?_, mt, h.slots.keep le_rfl hf (by simp), h.hd.keep hf (by simp), fun c hc => ?_, ?_, ?_⟩
  · rw [pc]; simp [j, Result.toState_getReg, uA.res, RegFile.get, E.eval, VF_PC_vf_start]
  · rw [hm, hm, if_neg (by rw [onat_inj] <;> omega), if_neg (by rw [onat_inj] <;> omega),
      if_neg (by rw [onat_inj] <;> omega), if_neg (by rw [onat_inj] <;> omega)]
    exact h.cars c hc
  · rw [hm, if_neg (by decide), if_pos rfl]
  · rw [hm, if_pos rfl]

/-! ### Test and epilogue -/

shrincs_block zA := symRun {} (ucut 36 2) (PU 36) 29

/-- The test reads limb 0, which is 0 exactly when the number is below the product of the radices. -/
theorem test_run {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} (s : MachineState) (h : TriI s0 sp sig (smallN sig) 56 s) :
    ∃ t, Go 2 s t ∧ t.pc = (if smallN sig < smallRad.prod then PU 38 else 0xffc#64) ∧ MidI s0 sp sig (smallN sig) t := by
  have g := go_sym zA 2 (by decide) (by decide) s h.pc (by
    simp only [Result.obligs, zA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h.s3, and_true]; decide)
  have k1 : RegsPreserved [.x6] s (zA.res.toState s) := SymState.regsPreserved (by decide) s _
  have hl : s.getMem 0x1800#64 = BitVec.ofNat 64 (smallN sig / preRad 185 % 2 ^ 32) := by simpa using h.limbs.2 0 (by decide)
  refine ⟨_, g, ?_, h.fr.next hsp k1 (by decide) (rs := []) (fun a _ => rfl) (by simp), (k1 _ (by decide)).trans h.s3, h.digs⟩
  simp only [Result.toState_pc, zA.res, E.eval, BinOp.eval, CmpOp.eval, h.s3,
    show (0x1a00#64 : Word) + 18446744073709551104#64 = 0x1800#64 from rfl, hl]
  have hz : (BitVec.ofNat 64 (smallN sig / preRad 185 % 2 ^ 32) = 0#64) ↔ smallN sig < smallRad.prod := by
    rw [← reject_iff (smallN_lt sig)]
    exact onat_inj (lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (by decide)
  by_cases hc : smallN sig < smallRad.prod
  · rw [if_pos hc, hz.2 hc]; rfl
  · rw [if_neg hc, if_pos (by simpa [bne_iff_ne] using fun e => hc (hz.1 e))]; try rfl

/-- The decoder frame is valid at the main-program fallthrough. -/
theorem unpack_frame {s : MachineState} (hgp : s.getReg .x3 = 0x1000#64) (htp : s.getReg .x4 = 0x1000000#64)
    {sig : Sig} {t : MachineState} (h : Fr s (s.getReg .x2).toNat sig t) :
    RegsPreserved allClob s t ∧ MemEqOutside [(0x1060, 0x10e0), (0x1800, 0x1fc8), (0x2000, 0x30a0), stk s 80] s t := by
  refine ⟨fun r hr => ?_, fun a ha => ?_⟩
  · have e2 : t.getReg .x2 = s.getReg .x2 := by rw [h.spv, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    cases r <;> first | exact absurd (by decide) hr | exact e2 | exact h.gp.trans hgp.symm | exact h.tp.trans htp.symm | rfl
  · refine h.mem a fun r hr => ?_
    simp only [wrk, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · have h1 := ha (0x1060, 0x10e0) (by simp); dsimp only at h1 ⊢; omega
    · have h1 := ha (0x1060, 0x10e0) (by simp); dsimp only at h1 ⊢; omega
    · exact ha _ (by simp)
    · exact ha _ (by simp)
    · exact ha (stk s 80) (by simp)

end ShrincsGolfCandidate.S2769.Machine.UnpackU

end -- UnpackTail

section -- UnpackSig
/-! # Lane U: the words in memory are the decoded signature -/

namespace ShrincsGolfCandidate.S2769.Machine.UnpackU

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2795 (FracCodec.decode FracCodec.decode_cons FracCodec.decodeChecked)
open ShrincsGolfCandidate.S2769.Bind2 (offs off_bit chainN bitN carryN topN saltN asm chainLike_succ asm_carried)
open ShrincsGolfCandidate.S2795.Machine.Img (ADDR_CARRY)
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafByteSpecs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.DivLimbs

set_option maxRecDepth 8000

/-! ### Fields as runs of bytes -/

theorem ext_num (sig : Sig) (s w : Nat) : (sig.extractLsb' s w).toNat = sig.toNat / 2 ^ s % 2 ^ w := by
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

theorem small_ext (sig : Sig) : (sig.extractLsb' OFF_SMALL (8 * SMALL_BYTES)).toNat = smallN sig := ext_num _ _ _
theorem lo_ext (sig : Sig) (i : Nat) : (sig.extractLsb' (120 * i) 120).toNat = byt sig (15 * i) 15 := by
  rw [ext_num, byt, show 8 * (15 * i) = 120 * i by ring]
theorem carry_ext (sig : Sig) (c : Nat) : (sig.extractLsb' (OFF_CARRY + 104 * c) 104).toNat = byt sig (2510 + 13 * c) 13 := by
  rw [ext_num, byt, show OFF_CARRY + 104 * c = 8 * (2510 + 13 * c) by rw [offs.2.2.1]; ring]
theorem top_ext (sig : Sig) : (sig.extractLsb' OFF_TOP 80).toNat = byt sig 2562 10 := ext_num _ _ _
theorem salt_ext (sig : Sig) : (sig.extractLsb' OFF_SALT 88).toNat = byt sig 2572 11 := ext_num _ _ _

/-- A signature bit in a run of bytes. -/
theorem byt_bit (sig : Sig) (j n i : Nat) (hi : i < 8 * n) : (byt sig j n).testBit i = sig.getLsbD (8 * j + i) := by
  rw [byt, Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and, Nat.testBit_div_two_pow, ← BitVec.testBit_toNat, Nat.add_comm]

theorem bit_ext (sig : Sig) (N i : Nat) (hi : i < 133) : bitN sig (FracCodec.decode smallRad N) i = decide (bitW sig N i % 2 = 1) := by
  have o := offs.2.2.2.2.2.1
  unfold bitN bitW
  by_cases h1 : i < 64
  · rw [if_pos (by omega), if_pos h1, ← Nat.testBit_eq_decide_div_mod_eq, byt_bit _ _ _ _ (by omega), o]
  by_cases h2 : i < 128
  · rw [if_pos h2, if_neg h1, if_pos h2, ← Nat.testBit_eq_decide_div_mod_eq, byt_bit _ _ _ _ (by omega), o]
    congr 1; omega
  rw [if_neg h2, if_neg h1, if_neg h2, ← Nat.testBit_eq_decide_div_mod_eq, bitT, dig_eq N (by decide)]
  have hx : byt sig 2509 1 / 2 ^ 6 < 4 := by have := byt_lt sig 2509 1; omega
  by_cases h3 : i < 130
  · have hm : ∀ j < 2, (dig N 14 * 4 + byt sig 2509 1 / 2 ^ 6).testBit j = (byt sig 2509 1 / 2 ^ 6).testBit j := by
      intro j hj
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      interval_cases j <;> exact decide_eq_decide.2 ⟨fun _ => by omega, fun _ => by omega⟩
    rw [if_pos h3, hm _ (by omega), Nat.testBit_div_two_pow, byt_bit _ _ _ _ (by omega)]
    have := off_bit
    congr 1; omega
  · rw [if_neg h3, show i - 128 = (i - 130) + 2 by omega, ← Nat.testBit_div_two_pow,
      show (dig N 14 * 4 + byt sig 2509 1 / 2 ^ 6) / 2 ^ 2 = dig N 14 by omega]

/-! ### Nodes -/

theorem node_words {x : Nat} (hx : x < 2 ^ 129) : nodeLo0 (BitVec.ofNat 129 x) = BitVec.ofNat 64 (x % 2 ^ 64) ∧
    nodeLo1 (BitVec.ofNat 129 x) = BitVec.ofNat 64 (x / 2 ^ 64) ∧ nodeHiBit (BitVec.ofNat 129 x) = x / 2 ^ 128 := by
  have e : (BitVec.ofNat 129 x).toNat = x := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [nodeLo0, BitVec.extractLsb'_toNat, e, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
  · apply BitVec.eq_of_toNat_eq
    rw [nodeLo1, BitVec.extractLsb'_toNat, e, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  · rw [nodeHiBit, ← BitVec.testBit_toNat, e, Nat.testBit_eq_decide_div_mod_eq]
    simp only [decide_eq_true_eq]
    split <;> omega

theorem slot_addr (i : Nat) : BitVec.ofNat 64 (slotA i) = BitVec.ofNat 64 (0x2000 + 32 * i) := rfl

/-- Slot `i` holds the number `x`. -/
theorem node_of_slot {t : MachineState} {sig : Sig} {N i x : Nat} (h : Slots t sig N 133) (hi : i < 133) (hx : x < 2 ^ 129)
    (h0 : x % 2 ^ 64 = byt sig (15 * i) 15 % 2 ^ 64) (h1 : x / 2 ^ 64 % 2 ^ 64 = slot1 sig N i % 2 ^ 64) (h2 : x / 2 ^ 128 = slot2 N i) :
    NodeAt t (BitVec.ofNat 64 (0x2000 + 32 * i)) (BitVec.ofNat 129 x) := by
  obtain ⟨w0, w1, w2⟩ := h i hi
  obtain ⟨n0, n1, n2⟩ := node_words hx
  refine ⟨by rw [w0, n0, h0], ?_, ?_⟩
  · rw [bv_ofNat_add, w1, n1]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, h1]
  · rw [bv_ofNat_add, w2, n2, h2]

theorem chain_at {t : MachineState} {sig : Sig} {N i : Nat} (h : Slots t sig N 133) (hi : i < 133) :
    NodeAt t (BitVec.ofNat 64 (slotA i)) (chainN sig (FracCodec.decode smallRad N) i) := by
  have hD := dig_lt N (i := 16 + i) (by omega)
  have hD' := (smallRad_le (16 + i) (by omega)).2.2.1 (by omega)
  have hL := byt_lt sig (15 * i) 15
  have e : (if bitN sig (FracCodec.decode smallRad N) i then 2 ^ 120 else 0) = bitW sig N i % 2 * 2 ^ 120 := by
    rw [bit_ext sig N i hi]
    simp only [decide_eq_true_eq]
    split <;> omega
  rw [chainN, e, lo_ext, dig_eq N (by omega)]
  have hB : bitW sig N i % 2 < 2 := Nat.mod_lt _ (by decide)
  refine node_of_slot h (by omega) ?_ ?_ ?_ ?_
  all_goals try simp only [slot1, slot2]
  all_goals generalize bitW sig N i % 2 = B at *
  all_goals omega

/-! ### The parsed signature -/

theorem asm_chain (sig : Sig) (ds : List Nat) {i : Nat} (h : i < 133) : (asm sig ds).chainLike i = chainN sig ds i := by
  rcases i with _ | i
  · rfl
  · have := chainLike_succ (asm sig ds) ⟨i, by show i < 132; omega⟩
    rw [Nat.add_comm i 1]; exact this

theorem sig_in_mem {t : MachineState} {sig : Sig} {N : Nat} (hd : Digs t N 185) (hs : Slots t sig N 133) (hh : Hd t sig N) (hc : Cars t sig N 4)
    (u0 : t.getMem (BitVec.ofNat 64 0x1090) = BitVec.ofNat 64 (byt sig 2562 8))
    (u1 : t.getMem (BitVec.ofNat 64 0x1098) = BitVec.ofNat 64 (byt sig 2570 2 + dig N 9 * 2 ^ 16)) : SigInMem t (asm sig (FracCodec.decode smallRad N)) := by
  have b88 := byt_lt sig 2572 11
  have d10 := dig_lt N (i := 15) (by decide)
  have d10' := (smallRad_le 15 (by decide)).2.1 (by decide)
  have d15 : smallRad.getD 15 0 = 2 ^ (SALT_BITS - SALT_LO) := rfl
  have er : (asm sig (FracCodec.decode smallRad N)).r.toNat = byt sig 2572 11 + dig N 15 * 2 ^ 88 := by
    show (saltN sig (FracCodec.decode smallRad N)).toNat = _
    rw [saltN, salt_ext, dig_eq N (by decide), BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    show _ < 2 ^ SALT_BITS; simp only [SALT_BITS, SALT_LO] at *; omega
  have s0 := byt_sub sig 2572 11 0 8 (by decide)
  have s1 := byt_sub sig 2572 11 8 3 (by decide)
  refine ⟨?_, ?_, fun l => ?_, ?_, fun c hc4 => ?_, fun i hi => ?_, fun i hi => ?_, fun j => ?_⟩
  · refine hh.r0.trans (BitVec.eq_of_toNat_eq ?_)
    rw [BitVec.extractLsb'_toNat, er, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, s0]; omega
  · refine hh.r1.trans (BitVec.eq_of_toNat_eq ?_)
    rw [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, er, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, s1]; simp only [SALT_BITS, SALT_HI, SALT_SH] at *; omega
  · have e : (asm sig (FracCodec.decode smallRad N)).ctr l = dig N l.val := dig_eq N (by omega)
    rw [e, ← hh.ctr l.val l.isLt]; congr 1; exact bv_ofNat_add _ _
  · have b := byt_lt sig 2562 10
    have t0 := byt_sub sig 2562 10 0 8 (by decide)
    have t1 := byt_sub sig 2562 10 8 2 (by decide)
    have e : (asm sig (FracCodec.decode smallRad N)).authTopRem = byt sig 2562 10 + dig N 9 * 2 ^ 80 := by
      show topN sig (FracCodec.decode smallRad N) = _
      rw [topN, top_ext, dig_eq N (by decide)]
    rw [e]
    refine ⟨u0.trans (BitVec.eq_of_toNat_eq ?_), u1.trans ?_⟩
    · rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, t0]; omega
    · rw [t1]; congr 1; omega
  · have e : ADDR_CARRY + BitVec.ofNat 64 (16 * (c + 1)) = BitVec.ofNat 64 (0x10a0 + 16 * c) := by
      rw [show ADDR_CARRY = BitVec.ofNat 64 0x1090 from rfl, bv_ofNat_add]; congr 1; omega
    obtain ⟨h0, h1⟩ := hc c hc4
    have b := byt_lt sig (2510 + 13 * c) 13
    have t0 := byt_sub sig (2510 + 13 * c) 13 0 8 (by decide)
    have t1 := byt_sub sig (2510 + 13 * c) 13 8 5 (by decide)
    rw [Nat.add_zero] at t0
    rw [asm_carried hc4, carryN, carry_ext, dig_eq N (by omega), e]
    refine ⟨h0.trans (BitVec.eq_of_toNat_eq ?_), ?_⟩
    · rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, t0]; omega
    · rw [bv_ofNat_add, h1, t1]; congr 1; omega
  · rw [asm_chain _ _ hi]; exact chain_at hs hi
  · have e : (asm sig (FracCodec.decode smallRad N)).non i = dig N (4 + i) := (dif_pos hi).trans (dig_eq N (by omega))
    rw [e, ← hd _ (by omega)]; congr 1; exact bv_ofNat_add _ _
  · have hj : j.val < 36 := j.isLt
    have e : (asm sig (FracCodec.decode smallRad N)).hi j = dig N (149 + j.val) := dig_eq N (i := 149 + j.val) (by omega)
    rw [e, ← hd _ (by omega)]; congr 1; exact bv_ofNat_add _ _

end ShrincsGolfCandidate.S2769.Machine.UnpackU

end -- UnpackSig

