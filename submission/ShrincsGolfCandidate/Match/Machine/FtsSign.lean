import ShrincsGolfCandidate.Match.Machine.TreeLeafFieldCoef
import ShrincsGolfCandidate.Match.Machine.FtsSignAll

section FoldFtsSignPath

/-! # `bgs_sign`: the path in the chosen tree, and the cold guest loop that copies it -/

namespace ShrincsGolfCandidate.S2769.Machine.FtsSignP

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.SgVm ShrincsGolfCandidate.S2769.Machine.SgNat ShrincsGolfCandidate.S2769.Machine.VmSafe
open ShrincsGolfCandidate.S2769.Machine.HybridSafe ShrincsGolfCandidate.S2769.Machine.SgNatWrap ShrincsGolfCandidate.S2769.Machine.Open3

set_option maxRecDepth 8000

/-! ### Opening a chosen tree in the heap -/

/-- All paths down the tree have `n` steps. -/
def full : Tr → Nat → Bool
  | .tip _, 0 => true
  | .join _ _ a b, n + 1 => full a n && full b n
  | _, _ => false
theorem full_fts : full (ftsShape 4) 4 = true ∧ full (ftsShape 5) 5 = true ∧ full (ftsShape 6) 6 = true := by decide +kernel

theorem fit_val : ∀ {t : Tr} {x : VT}, Fit t x → InMerkle x.val
  | .tip _, .low _ _, h => h.1
  | .join _ _ _ _, .up _ _ _, h => h.1
  | .tip _, .up _ _ _, h => h.elim
  | .join _ _ _ _, .low _ _, h => h.elim
theorem vt_node {s : MachineState} {heap : Word} {x : VT} {i : Nat} (h : VTAt s heap x i) : NodeAt s (heap + BitVec.ofNat 64 (32 * i)) x.val := by
  cases x <;> exact h.1

theorem route_succ (n j : Nat) : route (n + 1) j = j.testBit n :: route n j := by
  unfold route; rw [List.range_succ, List.reverse_append, List.map_append]; rfl

/-- The path `o` ends at node `j` of the heap, `n` levels down: its nonce, and the siblings on the way. -/
def Opens (s : MachineState) (heap : Word) (n j : Nat) (o : List Node × Nat) : Prop :=
  s.getMem (heap + BitVec.ofNat 64 (32 * j + 24)) = BitVec.ofNat 64 o.2 ∧ o.1.length = n ∧
    ∀ k < n, NodeAt s (heap + BitVec.ofNat 64 (32 * (j / 2 ^ k ^^^ 1))) (o.1.getD k 0) ∧ InMerkle (o.1.getD k 0)

theorem Opens.snoc {s : MachineState} {heap : Word} {n j : Nat} {o : List Node × Nat} {z : Node} (h : Opens s heap n j o)
    (hz : NodeAt s (heap + BitVec.ofNat 64 (32 * (j / 2 ^ n ^^^ 1))) z) (hm : InMerkle z) : Opens s heap (n + 1) j (o.1 ++ [z], o.2) := by
  refine ⟨h.1, by rw [List.length_append, h.2.1]; rfl, fun k hk => ?_⟩
  by_cases hk' : k < n
  · have e : (o.1 ++ [z]).getD k 0 = o.1.getD k 0 := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [h.2.1]; exact hk')]
    dsimp only; rw [e]; exact h.2.2 k hk'
  · obtain rfl : k = n := by omega
    have e : (o.1 ++ [z]).getD k 0 = z := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [h.2.1]), h.2.1, Nat.sub_self]; rfl
    dsimp only; rw [e]; exact ⟨hz, hm⟩

theorem half (j n : Nat) : j / 2 ^ n = 2 * (j / 2 ^ (n + 1)) + (if j.testBit n then 1 else 0) := by
  rw [pow_succ, ← Nat.div_div_eq_div_mul, Nat.testBit_eq_decide_div_mod_eq]
  simp only [decide_eq_true_eq]
  split_ifs <;> omega
theorem flip (m : Nat) : (2 * m) ^^^ 1 = 2 * m + 1 ∧ (2 * m + 1) ^^^ 1 = 2 * m := by
  have a : (2 * m ^^^ 1) / 2 = m := by rw [Nat.xor_div_two]; simp
  have b : ((2 * m + 1) ^^^ 1) / 2 = m := by rw [Nat.xor_div_two]; simp; omega
  have c : (2 * m ^^^ 1) % 2 = 1 := by rw [Nat.xor_mod_two_eq]; omega
  have d : ((2 * m + 1) ^^^ 1) % 2 = 0 := by rw [Nat.xor_mod_two_eq]; omega
  omega

/-- One step down, from node `j / 2 ^ (n + 1)` with the children `x` and `y`. -/
theorem opens_step {s : MachineState} {heap : Word} {n j : Nat} {a b : Tr} {x y : VT} (hx : Fit a x) (hy : Fit b y)
    (h1 : VTAt s heap x (2 * (j / 2 ^ (n + 1)))) (h2 : VTAt s heap y (2 * (j / 2 ^ (n + 1)) + 1))
    (ix : j / 2 ^ n = 2 * (j / 2 ^ (n + 1)) → Opens s heap n j (x.path (route n j)))
    (iy : j / 2 ^ n = 2 * (j / 2 ^ (n + 1)) + 1 → Opens s heap n j (y.path (route n j))) :
    Opens s heap (n + 1) j (((if j.testBit n then y else x).path (route n j)).1 ++ [(if j.testBit n then x else y).val], ((if j.testBit n then y else x).path (route n j)).2) := by
  have e := half j n
  have f := flip (j / 2 ^ (n + 1))
  by_cases hb : j.testBit n = true
  · rw [if_pos hb] at e
    rw [if_pos hb, if_pos hb]
    exact (iy e).snoc (by rw [e, f.2]; exact vt_node h1) (fit_val hx)
  · rw [if_neg hb, Nat.add_zero] at e
    rw [if_neg hb, if_neg hb]
    exact (ix e).snoc (by rw [e, f.1]; exact vt_node h2) (fit_val hy)

theorem opens_vt {s : MachineState} {heap : Word} {j : Nat} : ∀ {n : Nat} {t : Tr} {x : VT}, full t n = true → Fit t x → VTAt s heap x (j / 2 ^ n) →
    Opens s heap n j (x.path (route n j))
  | 0, .tip _, .low _ _, _, _, h => ⟨by have := h.2; rw [pow_zero, Nat.div_one] at this; exact this, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1, .join _ _ a b, .up v x y, hf, hx, h => by
    have hf := Bool.and_eq_true_iff.1 hf
    rw [route_succ]
    exact opens_step hx.2.1 hx.2.2 h.2.1 h.2.2 (fun e => opens_vt hf.1 hx.2.1 (by rw [e]; exact h.2.1)) fun e => opens_vt hf.2 hx.2.2 (by rw [e]; exact h.2.2)
  | 0, .tip _, .up _ _ _, _, h, _ => h.elim
  | 0, .join _ _ _ _, _, h, _, _ => by cases h
  | _ + 1, .tip _, _, h, _, _ => by cases h
  | _ + 1, .join _ _ _ _, .low _ _, _, h, _ => h.elim

/-- **The opened path**, for node `j` in the lowest row of a tree of height `n`. -/
theorem opens_pair {s : MachineState} {heap : Word} {j n : Nat} {t : Tr} {p : VT × VT} (hf : full t (n + 1) = true) (h : PairAt s heap t p) (hj : j / 2 ^ (n + 1) = 1) :
    Opens s heap (n + 1) j (openPair p (route (n + 1) j)) := by
  obtain ⟨h1, h2, h3⟩ := h
  cases t with
  | tip _ => exact h1.elim
  | join b c tl tr =>
    have hf := Bool.and_eq_true_iff.1 hf
    rw [route_succ]
    exact opens_step h1.1 h1.2 (by rw [hj]; exact h2) (by rw [hj]; exact h3) (fun e => opens_vt hf.1 h1.1 (by rw [e, hj]; exact h2))
      fun e => opens_vt hf.2 h1.2 (by rw [e, hj]; exact h3)

/-! ### The copy loop (cold guest steps) -/

shrincs_block bL := symRun {} ((CODE_bgs_sign.drop 76).take 12) 0x2fe0#64 40

/-- Words written at `a`, `a + 8`, `a + 16`, as the symbolic blocks do it. -/
theorem sto3 {s t : MachineState} {a : Nat} {x y z : Word} (ha : a + 24 < 2 ^ 64)
    (h : ∀ b, t.getMem b = if b = BitVec.ofNat 64 a + 16#64 then z else if b = BitVec.ofNat 64 a + 8#64 then y else if b = BitVec.ofNat 64 a then x else s.getMem b) :
    t.getMem (BitVec.ofNat 64 a) = x ∧ t.getMem (BitVec.ofNat 64 a + 8#64) = y ∧ t.getMem (BitVec.ofNat 64 a + 16#64) = z ∧
      MemEqOutside [(a, a + 32)] s t := by
  have e8 : BitVec.ofNat 64 a + 8#64 = BitVec.ofNat 64 (a + 8) := bv_ofNat_add a 8
  have e16 : BitVec.ofNat 64 a + 16#64 = BitVec.ofNat 64 (a + 16) := bv_ofNat_add a 16
  rw [e8, e16] at h ⊢
  have ne : ∀ i j, i < 2 ^ 64 → j < 2 ^ 64 → i ≠ j → BitVec.ofNat 64 i ≠ BitVec.ofNat 64 j := fun i j hi hj hn c => hn (by
    have := congrArg BitVec.toNat c; rwa [bv_ofNat_toNat_of_lt hi, bv_ofNat_toNat_of_lt hj] at this)
  refine ⟨?_, ?_, ?_, fun b hb => ?_⟩
  · rw [h, if_neg (ne _ _ (by omega) (by omega) (by omega)), if_neg (ne _ _ (by omega) (by omega) (by omega)), if_pos rfl]
  · rw [h, if_neg (ne _ _ (by omega) (by omega) (by omega)), if_pos rfl]
  · rw [h, if_pos rfl]
  · have hb := hb _ List.mem_cons_self
    have n0 : b ≠ BitVec.ofNat 64 a := fun c => by
      rw [c, bv_ofNat_toNat_of_lt (by omega)] at hb; simp only at hb; omega
    have ne' : ∀ i, i ≤ 16 → b ≠ BitVec.ofNat 64 (a + i) := fun i hi c => by
      rw [c, bv_ofNat_toNat_of_lt (by omega)] at hb; simp only at hb; omega
    rw [h, if_neg (ne' 16 (by omega)), if_neg (ne' 8 (by omega)), if_neg n0]

theorem hiBit_zero {x : Node} (h : InMerkle x) : nodeHiBit x = 0 := by
  have h' : x.toNat < 2 ^ 128 := lt_of_lt_of_le h (by decide)
  unfold nodeHiBit
  rw [if_neg]
  rw [← BitVec.testBit_toNat, Nat.testBit_lt_two_pow h']; decide

theorem idx_arith : ∀ x < 128, (BitVec.ofNat 64 x ^^^ 1#64) <<< 5 = BitVec.ofNat 64 (32 * (x ^^^ 1)) ∧ BitVec.ofNat 64 x >>> 1 = BitVec.ofNat 64 (x / 2) ∧
    (BitVec.ofNat 64 x >>> 1 != 1#64) = decide (x / 2 ≠ 1) ∧ x ^^^ 1 < 128 := by decide +kernel

theorem pathStep (s : MachineState) (hpc : s.pc = 0x2fe0#64) (hp i k : Nat) (hi : i < 128) (hk : k < 37) (h8 : hp % 8 = 0) (hh : hp + 0x1000 ≤ MS_STATE) (nd : Node)
    (h18 : s.getReg .x18 = BitVec.ofNat 64 i) (h23 : s.getReg .x23 = BitVec.ofNat 64 hp) (h30 : s.getReg .x30 = BitVec.ofNat 64 (mnodeA k))
    (hn : NodeAt s (BitVec.ofNat 64 hp + BitVec.ofNat 64 (32 * (i ^^^ 1))) nd) (hm : InMerkle nd) :
    ∃ t, ColdSteps s 12 12 t ∧ t.pc = (if i / 2 ≠ 1 then 0x2fe0#64 else 0x3010#64) ∧ t.getReg .x18 = BitVec.ofNat 64 (i / 2) ∧
      t.getReg .x30 = BitVec.ofNat 64 (mnodeA (k + 1)) ∧ RegsPreserved [.x5, .x6, .x7, .x18, .x30] s t ∧ MemEqOutside [(mnodeA k, mnodeA k + 32)] s t ∧
      NodeAt t (BitVec.ofNat 64 (mnodeA k)) nd := by
  obtain ⟨a1, a2, a3, a4⟩ := idx_arith i hi
  have hM : mnodeA k + 32 ≤ 0x4000 ∧ mnodeA k % 8 = 0 := by unfold mnodeA; omega
  have hb : bL.res.obligsSafe s := by
    simp only [Result.obligsSafe, bL.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, h18, h23, h30]
    change safeAccessValid (BitVec.ofNat 64 (mnodeA k) + BitVec.ofNat 64 16) 8 = true ∧ safeAccessValid (BitVec.ofNat 64 (mnodeA k) + BitVec.ofNat 64 8) 8 = true ∧
      safeAccessValid (BitVec.ofNat 64 (mnodeA k) + BitVec.ofNat 64 0) 8 = true ∧ safeAccessValid (BitVec.ofNat 64 hp + (BitVec.ofNat 64 i ^^^ 1#64) <<< 5 + BitVec.ofNat 64 8) 8 = true ∧
      safeAccessValid (BitVec.ofNat 64 hp + (BitVec.ofNat 64 i ^^^ 1#64) <<< 5 + BitVec.ofNat 64 0) 8 = true
    rw [a1]; simp only [bv_ofNat_add]
    simp only [MS_STATE] at hh
    refine ⟨safe8 (by omega) (by omega) (Or.inl (by omega)), safe8 (by omega) (by omega) (Or.inl (by omega)),
      safe8 (by omega) (by omega) (Or.inl (by omega)), safe8 (by omega) (by omega) (Or.inl (by omega)),
      safe8 (by omega) (by omega) (Or.inl (by omega))⟩
  have e0 : s.getReg .x23 + (s.getReg .x18 ^^^ 1#64) <<< 5 = BitVec.ofNat 64 hp + BitVec.ofNat 64 (32 * (i ^^^ 1)) := by rw [h23, h18, a1]
  have hst := sto3 (s := s) (t := bL.res.toState s) (a := mnodeA k) (x := nodeLo0 nd) (y := nodeLo1 nd) (z := 0#64) (by omega) (fun b => by
    have z : s.getReg .x30 + 0#64 = BitVec.ofNat 64 (mnodeA k) := (BitVec.add_zero _).trans h30
    refine Eq.trans ?_ (congrArg (fun z => if b = BitVec.ofNat 64 (mnodeA k) + 16#64 then 0#64 else
      if b = BitVec.ofNat 64 (mnodeA k) + 8#64 then nodeLo1 nd else if b = z then nodeLo0 nd else s.getMem b) z)
    rw [← h30, ← hn.1, ← hn.2.1, ← e0]; rfl)
  refine ⟨_, symRun_cold_sound bL (bsAt 76 12 (by decide)) s hpc hb, ?_, ?_, ?_, SymState.regsPreserved rfl s _, hst.2.2.2, hst.1, hst.2.1, ?_⟩
  · change (if s.getReg .x18 >>> 1 != 1#64 then 0x2fe0#64 else 0x3010#64) = _
    rw [h18, a3]; simp only [decide_eq_true_eq]
  · change s.getReg .x18 >>> 1 = _
    rw [h18, a2]
  · change s.getReg .x30 + 32#64 = _
    rw [h30, bv_ofNat_add _ 32]; unfold mnodeA; congr 1
  · rw [hst.2.2.1, hiBit_zero hm]

theorem pathLoop {hp j u : Nat} (hj : j / 2 ^ u = 1) (hu : u ≤ 6) (h8 : hp % 8 = 0) (hh : hp + 0x1000 ≤ MS_STATE) (h5 : 0x5000 ≤ hp) (P : Nat → Node) (hP : ∀ k < u, InMerkle (P k)) :
    ∀ (m k : Nat) (s : MachineState), k + (m + 1) = u → s.pc = 0x2fe0#64 → s.getReg .x18 = BitVec.ofNat 64 (j / 2 ^ k) → s.getReg .x23 = BitVec.ofNat 64 hp →
      s.getReg .x30 = BitVec.ofNat 64 (mnodeA k) → (∀ i < u, NodeAt s (BitVec.ofNat 64 hp + BitVec.ofNat 64 (32 * (j / 2 ^ i ^^^ 1))) (P i)) →
      ∃ t, ColdSteps s (12 * (m + 1)) (12 * (m + 1)) t ∧ t.pc = 0x3010#64 ∧ RegsPreserved [.x5, .x6, .x7, .x18, .x30] s t ∧
        MemEqOutside [(mnodeA k, mnodeA u)] s t ∧ ∀ i, k ≤ i → i < u → NodeAt t (BitVec.ofNat 64 (mnodeA i)) (P i) := by
  have hj2 : j < 128 := by
    have h := Nat.lt_mul_div_succ j (Nat.two_pow_pos u)
    rw [hj] at h
    have := Nat.pow_le_pow_right (n := 2) (by decide) hu
    omega
  have hlt : ∀ k, j / 2 ^ k < 128 := fun k => (Nat.div_le_self _ _).trans_lt hj2
  have hdiv : ∀ k, j / 2 ^ k / 2 = j / 2 ^ (k + 1) := fun k => by rw [Nat.div_div_eq_div_mul, ← pow_succ]
  intro m
  induction m with
  | zero =>
    intro k s hk hpc h18 h23 h30 hn
    obtain ⟨t, s1, p1, _, _, r1, m1, n1⟩ := pathStep s hpc hp _ k (hlt k) (by omega) h8 hh (P k) h18 h23 h30 (hn k (by omega)) (hP k (by omega))
    obtain rfl : u = k + 1 := by omega
    rw [hdiv, hj, if_neg (by simp)] at p1
    refine ⟨t, s1, p1, r1, m1, fun i h1 h2 => ?_⟩
    obtain rfl : i = k := by omega
    exact n1
  | succ m ih =>
    intro k s hk hpc h18 h23 h30 hn
    obtain ⟨t, s1, p1, a18, a30, r1, m1, n1⟩ := pathStep s hpc hp _ k (hlt k) (by omega) h8 hh (P k) h18 h23 h30 (hn k (by omega)) (hP k (by omega))
    have hne : j / 2 ^ k / 2 ≠ 1 := by
      rw [hdiv]
      intro h
      have e : j / 2 ^ u = j / 2 ^ (k + 1) / 2 ^ (m + 1) := by rw [Nat.div_div_eq_div_mul, ← pow_add]; congr 2; omega
      rw [h, hj, Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega))] at e
      exact absurd e (by decide)
    rw [if_pos hne] at p1
    rw [hdiv] at a18
    have keep : ∀ i < u, NodeAt t (BitVec.ofNat 64 hp + BitVec.ofNat 64 (32 * (j / 2 ^ i ^^^ 1))) (P i) := fun i hi => by
      have := (idx_arith _ (hlt i)).2.2.2
      have h0 := hn i hi
      rw [bv_ofNat_add] at h0 ⊢
      simp only [MS_STATE] at hh
      exact node_frame m1 (by omega) (by simp only [List.forall_mem_singleton]; unfold mnodeA; omega) h0
    obtain ⟨v, s2, p2, r2, m2, n2⟩ := ih (k + 1) t (by omega) p1 a18 ((r1 _ (by decide)).trans h23) a30 keep
    refine ⟨v, by rw [show 12 * (m + 1 + 1) = 12 + 12 * (m + 1) by omega]; exact s1.trans s2, p2, r1.trans r2 (fun _ h => h) (fun _ h => h), ?_, fun i h1 h2 => ?_⟩
    · refine (frame_sub m1 fun n hn => ?_).trans (frame_sub m2 fun n hn => ?_) <;>
      · simp only [List.forall_mem_singleton] at hn ⊢
        unfold mnodeA at *; omega
    · by_cases c : i = k
      · subst c
        exact node_frame m2 (by unfold mnodeA; omega) (by simp only [List.forall_mem_singleton]; unfold mnodeA; omega) n1
      · exact n2 i (by omega) h2

end ShrincsGolfCandidate.S2769.Machine.FtsSignP
end FoldFtsSignPath

section FoldFtsSignTop

/-! # `bgs_sign`: cold guest prologue, epilogue (`CODE_restore.drop 3`), found path -/

namespace ShrincsGolfCandidate.S2769.Machine.FtsSignP

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.SgVm ShrincsGolfCandidate.S2769.Machine.SgNat ShrincsGolfCandidate.S2769.Machine.VmSafe
open ShrincsGolfCandidate.S2769.Machine.HybridSafe ShrincsGolfCandidate.S2769.Machine.SgNatWrap ShrincsGolfCandidate.S2769.Machine.Open3

set_option maxRecDepth 8000

shrincs_block bP    := symRun {} (CODE_bgs_sign.take 14) 0x2eb0#64 40
shrincs_block bI    := symRun {} ((CODE_bgs_sign.drop 54).take 13) 0x2f88#64 40
shrincs_block bQ    := symRun {} ((CODE_bgs_sign.drop 67).take 2) 0x2fbc#64 40
shrincs_block bN    := symRun {} ((CODE_bgs_sign.drop 69).take 7) 0x2fc4#64 40
shrincs_block bE    := symRun {} ((CODE_bgs_sign.drop 88).take 8) 0x3010#64 40
shrincs_block bF    := symRun {} ((CODE_bgs_sign.drop 94).take 2) 0x3028#64 40
shrincs_block bRest := symRun {} ((CODE_restore.drop 3).take 12) 0x3140#64 40

/-! ### Saved registers -/

/-- Writes at number addresses, the last one first. -/
def chain (d : Word) (b : Word) : List (Nat × Word) → Word
  | [] => d
  | (a, v) :: l => if b = BitVec.ofNat 64 a then v else chain d b l

theorem chain_out {d b : Word} : ∀ {l : List (Nat × Word)}, (∀ x ∈ l, b ≠ BitVec.ofNat 64 x.1) → chain d b l = d
  | [], _ => rfl
  | (a, v) :: l, h => by rw [chain, if_neg (h _ List.mem_cons_self)]; exact chain_out fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem chain_get {d : Word} {a : Nat} {v : Word} (ha : a < 2 ^ 64) : ∀ {l : List (Nat × Word)}, (∀ x ∈ l, x.1 < 2 ^ 64 ∧ (x.1 = a → x.2 = v)) →
    (a, v) ∈ l → chain d (BitVec.ofNat 64 a) l = v
  | (a', v') :: l, h, hm => by
    have h0 := h _ List.mem_cons_self
    rw [chain]
    by_cases c : a' = a
    · rw [if_pos (by rw [c])]; exact h0.2 c
    · rw [if_neg]
      · refine chain_get ha (fun x hx => h x (List.mem_cons_of_mem _ hx)) ?_
        rcases List.mem_cons.1 hm with e | e
        · exact absurd (congrArg Prod.fst e).symm c
        · exact e
      · intro e; have := congrArg BitVec.toNat e
        rw [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt h0.1] at this; exact c this.symm

theorem sub_imm (x : Word) (j : Nat) (hj : 0 < j) (h : j ≤ x.toNat) : x + BitVec.ofNat 64 (2 ^ 64 - j) = BitVec.ofNat 64 (x.toNat - j) := by
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega

/-- The frame at `q` and the registers it keeps. -/
def saves (q : Nat) (s : MachineState) : List (Nat × Word) :=
  [(q + 72, s.getReg .x24), (q + 64, s.getReg .x23), (q + 56, s.getReg .x22), (q + 48, s.getReg .x21), (q + 40, s.getReg .x20), (q + 32, s.getReg .x19),
    (q + 24, s.getReg .x18), (q + 16, s.getReg .x9), (q + 8, s.getReg .x8), (q, s.getReg .x1)]

theorem runP (s : MachineState) (hpc : s.pc = SG_PC_bgs_sign) (hsp : StackOK s 224) (hvm : VM_HI + 80 ≤ (s.getReg .x2).toNat) :
    ∃ t, ColdSteps s 14 14 t ∧ t.pc = 0x2ee8#64 ∧ t.getReg .x2 = BitVec.ofNat 64 ((s.getReg .x2).toNat - 80) ∧ t.getReg .x8 = BitVec.ofNat 64 0xa0000 ∧
      t.getReg .x9 = BitVec.ofNat 64 0xa8000 ∧ t.getReg .x22 = BitVec.ofNat 64 14 ∧ RegsPreserved [.x2, .x5, .x8, .x9, .x22] s t ∧
      MemEqOutside [((s.getReg .x2).toNat - 80, (s.getReg .x2).toNat)] s t ∧
      ∀ x ∈ saves ((s.getReg .x2).toNat - 80) s, t.getMem (BitVec.ofNat 64 x.1) = x.2 := by
  obtain ⟨h1, h2, h3⟩ := hsp
  have hM : MEMORY_BYTES < 2 ^ 64 := by decide
  have hMB : MEMORY_BYTES = 2 ^ 24 := rfl
  have hvmhi : VM_HI = 0xfe0000 := rfl
  obtain ⟨q, hq⟩ : ∃ q, q + 80 = (s.getReg .x2).toNat := ⟨_, Nat.sub_add_cancel (by omega)⟩
  have eq : (s.getReg .x2).toNat - 80 = q := by omega
  have e : ∀ j, 0 < j → j ≤ 80 → s.getReg .x2 + BitVec.ofNat 64 (2 ^ 64 - j) = BitVec.ofNat 64 (q + (80 - j)) := fun j h0 hj => by
    rw [sub_imm _ j h0 (by omega)]; congr 1; omega
  have h80 : s.getReg .x2 + 18446744073709551536#64 = BitVec.ofNat 64 q := e 80 (by decide) (by decide)
  have h72 : s.getReg .x2 + 18446744073709551544#64 = BitVec.ofNat 64 (q + 8) := e 72 (by decide) (by decide)
  have h64 : s.getReg .x2 + 18446744073709551552#64 = BitVec.ofNat 64 (q + 16) := e 64 (by decide) (by decide)
  have h56 : s.getReg .x2 + 18446744073709551560#64 = BitVec.ofNat 64 (q + 24) := e 56 (by decide) (by decide)
  have h48 : s.getReg .x2 + 18446744073709551568#64 = BitVec.ofNat 64 (q + 32) := e 48 (by decide) (by decide)
  have h40 : s.getReg .x2 + 18446744073709551576#64 = BitVec.ofNat 64 (q + 40) := e 40 (by decide) (by decide)
  have h32 : s.getReg .x2 + 18446744073709551584#64 = BitVec.ofNat 64 (q + 48) := e 32 (by decide) (by decide)
  have h24 : s.getReg .x2 + 18446744073709551592#64 = BitVec.ofNat 64 (q + 56) := e 24 (by decide) (by decide)
  have h16 : s.getReg .x2 + 18446744073709551600#64 = BitVec.ofNat 64 (q + 64) := e 16 (by decide) (by decide)
  have h8  : s.getReg .x2 + 18446744073709551608#64 = BitVec.ofNat 64 (q + 72) := e 8 (by decide) (by decide)
  have stP := symRun_cold_sound bP (bsAt 0 14 (by decide)) s hpc (by
    simp only [Result.obligsSafe, bP.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval,
      h80, h72, h64, h56, h48, h40, h32, h24, h16, h8]
    repeat' apply And.intro
    all_goals exact safe8 (by omega) (by omega) (Or.inr (by omega)))
  have hm : ∀ b, (bP.res.toState s).getMem b = chain (s.getMem b) b (saves q s) := fun b => by
    simp only [Result.toState_getMem, bP.res, memEval, Addr.eval, E.eval,
      h80, h72, h64, h56, h48, h40, h32, h24, h16, h8, saves, chain]
  refine ⟨_, stP, rfl, ?_, rfl, rfl, rfl, SymState.regsPreserved rfl s _, fun b hb => ?_, fun x hx => ?_⟩
  · rw [eq]; exact h80
  · rw [hm]
    have hb := hb _ List.mem_cons_self
    simp only [eq] at hb
    refine chain_out fun x hx c => ?_
    have hx' : q ≤ x.1 ∧ x.1 < q + 80 := by
      simp only [saves, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega
    rw [c, bv_ofNat_toNat_of_lt (by omega)] at hb; omega
  · rw [eq] at hx
    rw [hm]
    have hr : ∀ y ∈ saves q s, q ≤ y.1 ∧ y.1 < q + 80 := fun y hy => by
      simp only [saves, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega
    refine chain_get (by have := hr x hx; omega) (fun y hy => ⟨by have := hr y hy; omega, fun c => ?_⟩) hx
    simp only [saves, List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | (simp only at c; omega)

/-- Registers that `CODE_restore.drop 3` loads. -/
def backR : List Reg := .x5 :: .x1 :: .x2 :: [.x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24]

theorem runX (u : MachineState) (hpc : u.pc = 0x3140#64) (q : Nat) (s : MachineState) (hq : q + 80 = (s.getReg .x2).toNat)
    (stk80 : StackOK s 80) (hvm : VM_HI ≤ q) (u2 : u.getReg .x2 = BitVec.ofNat 64 q) (u5 : u.getReg .x5 = BitVec.ofNat 64 (q + 80))
    (hs : ∀ x ∈ saves q s, u.getMem (BitVec.ofNat 64 x.1) = x.2) (hk : RegsPreserved (.x2 :: rdClob ++ [.x24]) s u) :
    ∃ v, ColdSteps u 12 12 v ∧ v.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved callerClob s v ∧ (∀ x, v.getMem x = u.getMem x) ∧ RegsPreserved backR u v := by
  obtain ⟨h1, h2, h3⟩ := stk80
  have hMB : MEMORY_BYTES = 2 ^ 24 := rfl
  have hvmhi : VM_HI = 0xfe0000 := rfl
  have hcode : CodeAt signImage 0x3140#64 ((CODE_restore.drop 3).take 12) :=
    CodeAt.sub codeAt_SG_restore 3 12 (by decide)
  have st := symRun_cold_sound bRest hcode u hpc (by
    simp only [Result.obligsSafe, bRest.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, u2, bv_ofNat_add]
    repeat' apply And.intro
    all_goals exact safe8 (by omega) (by omega) (Or.inr (by omega)))
  have hmem_s : ∀ j r, (q + j, s.getReg r) ∈ saves q s → u.getMem (BitVec.ofNat 64 q + BitVec.ofNat 64 j) = s.getReg r := fun j r hm => by
    rw [bv_ofNat_add]; exact hs _ hm
  have hmem_0 : u.getMem (BitVec.ofNat 64 q) = s.getReg .x1 := hs (q, s.getReg .x1) (by simp [saves])
  have hq80 : BitVec.ofNat 64 (q + 80) = s.getReg .x2 := by
    apply BitVec.eq_of_toNat_eq; rw [bv_ofNat_toNat_of_lt (by omega)]; exact hq
  have rv : RegsPreserved backR u (bRest.res.toState u) := SymState.regsPreserved rfl u _
  refine ⟨bRest.res.toState u, st, ?_, ?_, fun _ => rfl, rv⟩
  · change u.getMem (u.getReg .x2) &&& ~~~1#64 = _
    rw [u2, hmem_0]
  · intro r hr
    by_cases hsaved : r ∈ ([.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24] : List Reg)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hsaved
      rcases hsaved with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · change u.getMem (u.getReg .x2) = _; rw [u2, hmem_0]
      · change u.getReg .x5 = _; rw [u5, hq80]
      · change u.getMem (u.getReg .x2 + 8#64) = _; rw [u2]; exact hmem_s 8 .x8 (by simp [saves])
      · change u.getMem (u.getReg .x2 + 16#64) = _; rw [u2]; exact hmem_s 16 .x9 (by simp [saves])
      · change u.getMem (u.getReg .x2 + 24#64) = _; rw [u2]; exact hmem_s 24 .x18 (by simp [saves])
      · change u.getMem (u.getReg .x2 + 32#64) = _; rw [u2]; exact hmem_s 32 .x19 (by simp [saves])
      · change u.getMem (u.getReg .x2 + 40#64) = _; rw [u2]; exact hmem_s 40 .x20 (by simp [saves])
      · change u.getMem (u.getReg .x2 + 48#64) = _; rw [u2]; exact hmem_s 48 .x21 (by simp [saves])
      · change u.getMem (u.getReg .x2 + 56#64) = _; rw [u2]; exact hmem_s 56 .x22 (by simp [saves])
      · change u.getMem (u.getReg .x2 + 64#64) = _; rw [u2]; exact hmem_s 64 .x23 (by simp [saves])
      · change u.getMem (u.getReg .x2 + 72#64) = _; rw [u2]; exact hmem_s 72 .x24 (by simp [saves])
    · rw [rv r (by revert hr hsaved; cases r <;> decide), hk r (by revert hr hsaved; cases r <;> decide)]

/-! ### A found tree -/

/-- From the return of `ms_search` (`0x2fc4`) with a tree to `0x3140`: nonce, path and the two top nodes. -/
theorem runFound (s : MachineState) (hpc : s.pc = 0x2fc4#64) {hp j n q : Nat} {t : Tr} {p : VT × VT} (hn : n < 6) (hf : full t (n + 1) = true) (hj : j / 2 ^ (n + 1) = 1)
    (h8 : hp % 8 = 0) (h5 : 0x5000 ≤ hp) (hh : hp + 0x1000 ≤ MS_STATE) (h : PairAt s (BitVec.ofNat 64 hp) t p)
    (h2 : s.getReg .x2 = BitVec.ofNat 64 q) (h18 : s.getReg .x18 = BitVec.ofNat 64 j) (h23 : s.getReg .x23 = BitVec.ofNat 64 hp) (hs16 : s.getReg .x16 = 1#64) :
    ∃ v, ColdSteps s (7 + 12 * (n + 1) + 8) (7 + 12 * (n + 1) + 8) v ∧ v.pc = 0x3140#64 ∧ v.getReg .x5 = BitVec.ofNat 64 (q + 80) ∧ v.getReg .x16 = 1#64 ∧
      NodeRegs v .x10 .x11 .x12 p.1.val ∧ NodeRegs v .x13 .x14 .x15 p.2.val ∧ RegsPreserved (.x18 :: callerClob) s v ∧
      MemEqOutside [(0x1a40, 0x1a48), (mnodeA 0, mnodeA (n + 1))] s v ∧ NonceAt v 4 (openPair p (route (n + 1) j)).2 ∧
      ∀ k < n + 1, NodeAt v (BitVec.ofNat 64 (mnodeA k)) ((openPair p (route (n + 1) j)).1.getD k 0) := by
  have ho := opens_pair hf h hj
  have hj2 : j < 128 := by
    have h := Nat.lt_mul_div_succ j (Nat.two_pow_pos (n + 1))
    rw [hj] at h
    have := Nat.pow_le_pow_right (n := 2) (by decide) (show n + 1 ≤ 6 by omega)
    omega
  have hh' : hp + 0x1000 ≤ 0x110000 := hh
  have ea : s.getReg .x23 + s.getReg .x18 <<< 5 + 24#64 = BitVec.ofNat 64 (hp + 32 * j + 24) := by
    rw [h23, h18, bv_shl_ofNat_eq j 5 (by decide) (by omega), bv_ofNat_add, bv_ofNat_add _ 24]; congr 1; omega
  have o1 : bN.res.obligsSafe s := by
    simp only [Result.obligsSafe, bN.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval]
    change safeAccessValid (s.getReg .x23 + s.getReg .x18 <<< 5 + 24#64) 8 = true
    rw [ea]; exact safe8 (by omega) (by omega) (Or.inl (by omega))
  have s1 := symRun_cold_sound bN (bsAt 69 7 (by decide)) s hpc o1
  have r1 : RegsPreserved [.x5, .x6, .x30] s (bN.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : ∀ b, (bN.res.toState s).getMem b = if b = 0x1a40#64 then s.getMem (s.getReg .x23 + s.getReg .x18 <<< 5 + 24#64) else s.getMem b := fun b => rfl
  have p1 : (bN.res.toState s).pc = 0x2fe0#64 := rfl
  have a30 : (bN.res.toState s).getReg .x30 = BitVec.ofNat 64 (mnodeA 0) := rfl
  generalize bN.res.toState s = u at *
  have f1 : MemEqOutside [(0x1a40, 0x1a48)] s u := fun b hb => by
    rw [m1, if_neg]
    rintro rfl
    have := hb _ List.mem_cons_self
    simp at this
  have nc : u.getMem 0x1a40#64 = BitVec.ofNat 64 (openPair p (route (n + 1) j)).2 := by
    rw [m1, if_pos rfl, ea, ← ho.1, bv_ofNat_add, Nat.add_assoc]
  have far : ∀ m w, m + w < 0x1a40 ∨ 0x1a48 ≤ m → ∀ x ∈ [((0x1a40 : Nat), (0x1a48 : Nat))], m + w < x.1 ∨ x.2 ≤ m := fun m w h => by simpa using h
  have kp : ∀ {k : Nat} {z : Node}, k < 128 → NodeAt s (BitVec.ofNat 64 hp + BitVec.ofNat 64 (32 * k)) z → NodeAt u (BitVec.ofNat 64 hp + BitVec.ofNat 64 (32 * k)) z := fun hk h => by
    rw [bv_ofNat_add] at h ⊢
    exact node_frame f1 (by omega) (far _ _ (by omega)) h
  obtain ⟨v, s2, p2, r2, m2, n2⟩ := pathLoop hj (by omega) h8 hh h5 (fun k => (openPair p (route (n + 1) j)).1.getD k 0) (fun k hk => (ho.2.2 k hk).2) n 0 u (by omega) p1
    (by rw [pow_zero, Nat.div_one]; exact (r1 _ (by decide)).trans h18) ((r1 _ (by decide)).trans h23) a30
    fun i hi => kp (idx_arith _ ((Nat.div_le_self _ _).trans_lt hj2)).2.2.2 (ho.2.2 i hi).1
  have v23 : v.getReg .x23 = BitVec.ofNat 64 hp := (r2 _ (by decide)).trans ((r1 _ (by decide)).trans h23)
  have v2 : v.getReg .x2 = BitVec.ofNat 64 q := (r2 _ (by decide)).trans ((r1 _ (by decide)).trans h2)
  have top : ∀ k z, k < 128 → NodeAt s (BitVec.ofNat 64 hp + BitVec.ofNat 64 (32 * k)) z → NodeAt v (BitVec.ofNat 64 (hp + 32 * k)) z := fun k z hk h => by
    have := kp hk h
    rw [bv_ofNat_add] at this
    exact node_frame m2 (by omega) (by simp only [List.forall_mem_singleton]; unfold mnodeA; omega) this
  have t1 := top 2 _ (by decide) (vt_node h.left)
  have t2 := top 3 _ (by decide) (vt_node h.right)
  have i1 : InMerkle p.1.val ∧ InMerkle p.2.val := by
    have := h.fit
    cases t with
    | tip _ => exact this.elim
    | join _ _ _ _ => exact ⟨fit_val this.1, fit_val this.2⟩
  have o3 : bE.res.obligsSafe v := by
    simp only [Result.obligsSafe, bE.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval]
    have w : ∀ j, j % 8 = 0 → j ≤ 104 → safeAccessValid (v.getReg .x23 + BitVec.ofNat 64 j) 8 = true := fun j a b => by
      rw [v23, bv_ofNat_add]; exact safe8 (by omega) (by omega) (Or.inl (by omega))
    exact ⟨w 104 rfl (by decide), w 96 rfl (by decide), w 72 rfl (by decide), w 64 rfl (by decide)⟩
  have e : ∀ j, v.getMem (v.getReg .x23 + BitVec.ofNat 64 j) = v.getMem (BitVec.ofNat 64 (hp + j)) := fun j => by rw [v23, bv_ofNat_add]
  have b1 := t1.2.1
  have b2 := t2.2.1
  rw [bv_ofNat_add _ 8] at b1 b2
  refine ⟨_, (s1.trans s2).trans (symRun_cold_sound bE (bsAt 88 8 (by decide)) v p2 o3), rfl, (congrArg (· + 80#64) v2).trans (bv_ofNat_add q 80), (r2 _ (by decide)).trans ((r1 _ (by decide)).trans hs16),
    ⟨(e 64).trans t1.1, (e 72).trans b1, ?_⟩, ⟨(e 96).trans t2.1, (e 104).trans b2, ?_⟩, ?_, ?_, ?_, fun k hk => NodeAt.same (fun _ => rfl) (n2 k (Nat.zero_le _) hk)⟩
  · rw [hiBit_zero i1.1]; rfl
  · rw [hiBit_zero i1.2]; rfl
  · exact (r1.trans r2 (c := .x18 :: callerClob) (by decide) (by decide)).trans (SymState.regsPreserved rfl v _ : RegsPreserved callerClob v _) (fun _ h => h) (by decide)
  · intro b hb
    simp only [List.forall_mem_cons] at hb
    exact (m2 b (by simpa using hb.2.1)).trans (f1 b (by simpa using hb.1))
  · exact (getMem_frame (n := 0x1a40) m2 (by decide) (by simp only [List.forall_mem_singleton]; unfold mnodeA; omega)).trans nc

end ShrincsGolfCandidate.S2769.Machine.FtsSignP
end FoldFtsSignTop

section FoldFtsSignMain

/-! # `bgs_sign`: the whole routine (`bgsSign_hyb` as cold guest VM + native hot calls) -/

namespace ShrincsGolfCandidate.S2769.Machine.FtsSignP

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.SgVm ShrincsGolfCandidate.S2769.Machine.SgNat ShrincsGolfCandidate.S2769.Machine.VmSafe
open ShrincsGolfCandidate.S2769.Machine.HybridSafe ShrincsGolfCandidate.S2769.Machine.SgNatWrap ShrincsGolfCandidate.S2769.Machine.Open3

set_option maxRecDepth 8000

def BGS_CYC : Nat := 193200000

theorem eEnd15 : eEnd 15 = 46 := by decide
theorem sums : rF ownK 15 + 4000 ≤ BGS_CYC ∧ rK ownK 15 + 4000 ≤ BGS_CYC ∧ rB ownB 15 + (mTop 4 + 95356) + 200 ≤ BG_BL := by decide +kernel
theorem hard_le : (ftsShape 4).hard ≤ 95356 ∧ (ftsShape 5).hard ≤ 95356 ∧ (ftsShape 6).hard ≤ 95356 := by decide +kernel
theorem log2_tab : ∀ u < 7, ∀ i < 128, 2 ^ u ≤ i → i < 2 * 2 ^ u → Nat.log2 i = u := by decide +kernel

theorem route_add {n o : Nat} : route n (2 ^ n + o) = route n o := by
  unfold route
  refine List.map_congr_left fun i hi => ?_
  have hi : i < n := by simpa using hi
  exact Nat.testBit_two_pow_add_gt hi o

/-- All that the routine writes (safe guest memory only). -/
abbrev outR (s : MachineState) (gd : GoodDigest) : List (Nat × Nat) :=
  [(0x1000, 0x1060), (0x1240, 0x1310), (0x1a40, 0x1a48), (slotA 0, slotA 47), (mnodeA 0, mnodeA gd.pos.uLog), (0x4500, 0x4540),
    (ADDR_UB, ADDR_UB + 0xb8), (0x5c200, 0x5c600), (0xa0000, 0xd0100), (MS_STATE, MS_TAB_END), stk s 272]
/-- What it returns. -/
abbrev outV (t : MachineState) (gd : GoodDigest) (r : Option (FtsOut × List Nat)) : Prop :=
  match r with
  | none => t.getReg .x16 = 0#64
  | some (f, d0) => t.getReg .x16 = 1#64 ∧ NodeRegs t .x10 .x11 .x12 f.top.1 ∧ NodeRegs t .x13 .x14 .x15 f.top.2 ∧ FtsInMem t gd f ∧ WDigs t d0 (htL 0) ∧
      InMerkle f.top.1 ∧ InMerkle f.top.2

/-! ### Safe-memory lifting helpers for `hyb_ms_uf` -/

theorem vtAt_safe_full {s t : MachineState} {heap : Word}
    (hm : ∀ w : Word, SafeWord w → t.getMem w = s.getMem w) (hhi : heap.toNat + 0x1000 ≤ VM_LO) :
    ∀ {n : Nat} {tr : Tr} {x : VT} {i : Nat}, full tr n = true → Fit tr x → (i + 1) * 2 ^ n ≤ 128 →
      VTAt s heap x i → VTAt t heap x i
  | 0, .tip _, .low _ _, i, _, _, hlim, ⟨hnd, hword⟩ => by
    have hi : i < 128 := by simpa using hlim
    have h1 : (heap + BitVec.ofNat 64 (32 * i)).toNat + 24 ≤ VM_LO := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]; unfold VM_LO at hhi ⊢; omega
    have h2 : SafeWord (heap + BitVec.ofNat 64 (32 * i + 24)) := Or.inl (by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]; unfold VM_LO at hhi ⊢; omega)
    exact ⟨nodeAt_safe hm h1 hnd, (hm _ h2).trans hword⟩
  | n + 1, .join _ _ l r, .up _ x y, i, hf, ⟨_, hfl, hfr⟩, hlim, ⟨hnd, hvx, hvy⟩ => by
    have hf := Bool.and_eq_true_iff.1 hf
    have hp : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hlim' : (2 * i + 2) * 2 ^ n ≤ 128 := by
      have heq : (2 * i + 2) * 2 ^ n = (i + 1) * 2 ^ (n + 1) := by rw [pow_succ]; ring
      omega
    have hlim1 : (2 * i + 1) * 2 ^ n ≤ 128 :=
      Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) hlim'
    have hi : i < 128 := by
      have : (i + 1) * 1 ≤ (i + 1) * 2 ^ (n + 1) := Nat.mul_le_mul_left _ Nat.one_le_two_pow
      omega
    have h1 : (heap + BitVec.ofNat 64 (32 * i)).toNat + 24 ≤ VM_LO := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]; unfold VM_LO at hhi ⊢; omega
    exact ⟨nodeAt_safe hm h1 hnd,
      vtAt_safe_full hm hhi hf.1 hfl hlim1 hvx,
      vtAt_safe_full hm hhi hf.2 hfr hlim' hvy⟩
  | 0, .tip _, .up .., _, _, hfit, _, _ => False.elim hfit
  | 0, .join .., _, _, hf, _, _, _ => by cases hf
  | _ + 1, .tip _, _, _, hf, _, _, _ => by cases hf
  | _ + 1, .join .., .low .., _, _, hfit, _, _ => False.elim hfit

theorem pairAt_safe_full {s t : MachineState} {heap : Word} {n : Nat} {tr : Tr} {p : VT × VT}
    (hm : ∀ w : Word, SafeWord w → t.getMem w = s.getMem w) (hhi : heap.toNat + 0x1000 ≤ VM_LO)
    (hf : full tr (n + 1) = true) (hn : n < 6) (hp : PairAt s heap tr p) : PairAt t heap tr p := by
  cases tr with
  | tip _ => exact False.elim hp.fit
  | join _ _ l r =>
    have hf := Bool.and_eq_true_iff.1 hf
    have hpow : 4 * 2 ^ n ≤ 128 := by
      have := Nat.pow_le_pow_right (n := 2) (by decide) (show n ≤ 5 by omega); omega
    exact ⟨hp.fit,
      vtAt_safe_full hm hhi hf.1 hp.fit.1 (by omega) hp.left,
      vtAt_safe_full hm hhi hf.2 hp.fit.2 (by omega) hp.right⟩

theorem hyb_ms_uf (hM : MsUFSpecNat) (g : MachineState) (pos tr lf cr u : Nat)
    (tops : List (Node × Node)) (m tab heap : Word)
    (hpc : g.pc = 0x1378#64) (hu1 : 4 ≤ u) (hu2 : u ≤ 6)
    (hpos : pos < 2 ^ 40) (htr : tr < 2 ^ 64) (hlf : lf < htN 0) (hcr : cr < htCarryT 0)
    (hub : UBFAt g tr lf cr m) (hup : Up0At g m)
    (htab : MsTabAt g tab u) (ht8 : tab.toNat % 8 = 0) (htlo : (g.getReg .x2).toNat ≤ tab.toNat) (hthi : tab.toNat + 640 ≤ MEMORY_BYTES)
    (hh8 : heap.toNat % 32 = 0) (hh5 : 0x5000 ≤ heap.toNat) (hhi : heap.toNat + 128 * tip0 u ≤ MS_STATE)
    (hlvs : ∀ i, tip0 u ≤ i → i < 2 * tip0 u →
      NodeAt g (heap + BitVec.ofNat 64 (64 * i)) (msLv (ftsCtx pos tops) u i).1 ∧
      NodeAt g (heap + BitVec.ofNat 64 (64 * i + 32)) (msLv (ftsCtx pos tops) u i).2)
    (hsp : StackMS g 192) (hvm : VM_HI + 192 ≤ (g.getReg .x2).toNat)
    (ha0 : g.getReg .x10 = tab) (ha1 : g.getReg .x11 = heap) (ha2 : g.getReg .x12 = BitVec.ofNat 64 pos) :
    HybRun g (fullUP (upCtx (ftsCtx pos tops) u 0 tr lf) (accU (skipOK 0) 0 cr) (ftsShape u) u)
      (42 + (msCyc 4 + MS_CB_EXTRA + PC_NAT * mTop 4 + (mTop 4 + (ftsShape u).hard)) + 18) (fun t r cst =>
      Ret g t callerClob (uMem ++ [(heap.toNat + 64, heap.toNat + 64 * tip0 u), (MS_STATE, MS_TAB_END), stk g 192]) ∧
      Cost cst (msCyc 4 + MS_CB_EXTRA + PC_NAT * mTop 4 + 50) (mTop 4 + (ftsShape u).hard) ∧
      match r with
      | none => t.getReg .x10 = 0#64
      | some (p, a) => t.getReg .x10 = 1#64 ∧ PairAt t heap (ftsShape u) p ∧ WDigs t ((decodeHWotsTarget 0 cr a).getD []) (htL 0)) :=
  HybRun.of_nat_sim_raw (idx := 222) (npc := NAT_PC_ms_search)
    (m := msCyc 4 + MS_CB_EXTRA + PC_NAT * mTop 4 + (mTop 4 + (ftsShape u).hard))
    (by rw [hpc]; decide) (by decide) rfl (by decide) fun h0 h_nat hm0 hnpc hx1 hs0 hs1 _ hs4 hregs hmem => by
      have hsp_eq : h_nat.getReg .x2 = g.getReg .x2 := hregs .x2 (by decide)
      have hsafe : ∀ a : Word, SafeWord a → h_nat.getMem a = g.getMem a := fun a ha => h_nat_mem_safe hm0 hmem ha
      have hsf_ub : ∀ o < 0xc0, SafeWord (ubA o) := fun o ho => Or.inl (by
        unfold ubA ADDR_UB VM_LO; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
      have hub_n : UBFAt h_nat tr lf cr m :=
        ⟨(hsafe _ (hsf_ub 0 (by decide))).trans hub.hdr,
         (hsafe _ (hsf_ub 8 (by decide))).trans hub.tree,
         (hsafe _ (hsf_ub 48 (by decide))).trans hub.z0,
         (hsafe _ (hsf_ub 56 (by decide))).trans hub.z1,
         (hsafe _ (hsf_ub 96 (by decide))).trans hub.carry,
         (hsafe _ (hsf_ub 104 (by decide))).trans hub.row,
         (hsafe _ (hsf_ub 112 (by decide))).trans hub.offers,
         (hsafe _ (hsf_ub 120 (by decide))).trans hub.refused,
         (hsafe _ (hsf_ub 144 (by decide))).trans hub.state⟩
      have hup_n : Up0At h_nat m :=
        ⟨fun i hi' => (hsafe _ (Or.inr (by
            have hmlo := hup.lo; have hmhi := hup.hi
            have : MEMORY_BYTES = 2 ^ 24 := rfl
            rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp only [Nat.reducePow]; unfold VM_HI at hvm ⊢; omega))).trans (hup.row i hi'),
         hup.al, by rw [hsp_eq]; exact hup.lo, hup.hi,
         fun k hk x hx => (hsafe _ (Or.inl (by
           have : dpA 0 = 0x28000 := rfl; have : htV 0 = 441 := rfl
           rw [bv_ofNat_toNat_of_lt (by omega)]; unfold VM_LO; omega))).trans (hup.dp k hk x hx)⟩
      have htab_n : MsTabAt h_nat tab u := fun i hi' =>
        (hsafe _ (Or.inr (by
          have : MEMORY_BYTES = 2 ^ 24 := rfl
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp only [Nat.reducePow]; unfold VM_HI at hvm ⊢; omega))).trans (htab i hi')
      have htip_val : tip0 u = 2 ^ u := if_neg (by omega)
      have htip_le : 16 ≤ tip0 u ∧ tip0 u ≤ 64 := by
        rw [htip_val]; rcases (by omega : u = 4 ∨ u = 5 ∨ u = 6) with rfl | rfl | rfl <;> decide
      have hMS : MS_STATE = 0x110000 := rfl
      have hlvs_n : ∀ i, tip0 u ≤ i → i < 2 * tip0 u →
          NodeAt h_nat (heap + BitVec.ofNat 64 (64 * i)) (msLv (ftsCtx pos tops) u i).1 ∧
          NodeAt h_nat (heap + BitVec.ofNat 64 (64 * i + 32)) (msLv (ftsCtx pos tops) u i).2 := fun i hi1 hi2 => by
        have hp_le : heap.toNat + 64 * (2 * tip0 u) ≤ 0x114000 := by omega
        exact ⟨nodeAt_safe hsafe (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp only [Nat.reducePow]; unfold VM_LO; omega) (hlvs i hi1 hi2).1,
               nodeAt_safe hsafe (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp only [Nat.reducePow]; unfold VM_LO; omega) (hlvs i hi1 hi2).2⟩
      have huops_n : UopsAt h_nat := fun i ui hi hui => (hmem _).trans (hm0.uopsH i ui hi hui)
      have hcb0_n : h_nat.getMem SG_CB_REGS = 0#64 := (hmem _).trans hm0.cbZeroH
      have hrun := hM h_nat pos tr lf cr u tops m tab heap hnpc hu1 hu2 hpos htr hlf hcr hub_n hup_n
        htab_n ht8 (by rwa [hsp_eq]) hthi hh8 hh5 hhi hlvs_n (by rwa [StackMS, hsp_eq]) (by rwa [hsp_eq])
        huops_n hcb0_n ((hregs .x10 (by decide)).trans ha0) ((hregs .x11 (by decide)).trans ha1) ((hregs .x12 (by decide)).trans ha2)
      refine hrun.conseq le_rfl fun h_ret r c ⟨hret, hcost, hres⟩ _ => ?_
      have hpc_ret : h_ret.pc = SG_PC_NAT_RET := hret.1.trans (by rw [hx1]; decide)
      obtain ⟨r8, r9, r20⟩ := vm_regs_of_ret hret.2.1 (by decide) hs0 hs1 hs4
      have hvm_lt : ∀ a : Word, VM_LO ≤ a.toNat → a.toNat < 0xfd8208 → h_ret.getMem a = h_nat.getMem a := fun a hlo hhi' => by
        apply hret.2.2 a
        intro rng hr
        have hte : MS_TAB_END = 0xdd3000 := rfl
        simp only [uMem, ADDR_UB, stk, hsp_eq, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · left; omega
        · right; unfold VM_LO at hlo; omega
        · right; unfold VM_LO at hlo; omega
        · right; unfold VM_LO at hlo; omega
        · right; unfold VM_LO at hlo; omega
        · right; unfold VM_LO at hlo; omega
        · left; unfold VM_HI at hvm; omega
      have hret_g : Ret g (natPostGuest g h_ret) callerClob
          (uMem ++ [(heap.toNat + 64, heap.toNat + 64 * tip0 u), (MS_STATE, MS_TAB_END), stk g 192]) := by
        refine ⟨natPostGuest_pc g h_ret, fun r' hr' => ?_, fun a ha => ?_⟩
        · by_cases hcl : r' ∈ natExitClob
          · rw [natPostGuest_getReg_clob hcl, hret.2.1 r' hr', hregs r' (natExitClob_sub_entry r' hcl)]
          · exact natPostGuest_getReg_keep hcl
        · by_cases hsa : SafeWord a
          · rw [natPostGuest_getMem_safe hsa, hret.2.2 a (fun rng hr => ?_), hmem a, hm0.memH a hsa]
            rcases List.mem_cons.mp hr with rfl | hr'
            · rcases hsa with h1 | h2
              · left; unfold VM_LO at h1; omega
              · right; unfold VM_HI at h2; omega
            · exact ha rng (by change rng ∈ uMem ++ _ at hr'; simpa only [stk, hsp_eq] using hr')
          · exact natPostGuest_getMem_unsafe hsa
      refine ⟨natPostGuest g h_ret, hpc_ret, r8, r9, r20, ?_, ?_, ?_, ?_, ?_, ?_, fun ke hke => ?_⟩
      · intro i ui hi hui
        rw [hvm_lt _ (by simp only [SG_VM_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat]; unfold VM_LO; omega)
                     (by simp only [SG_VM_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega),
            hmem, hm0.uopsH i ui hi hui]
      · intro r' hr'
        have hlt32 : sgSlot r' < 32 := by cases r' <;> decide
        rw [hvm_lt _ (by simp only [SG_VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat]; unfold VM_LO; omega)
                     (by simp only [SG_VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega),
            hmem, natPostGuest_getReg_keep hr', hm0.regsH r']
      · intro r' hr'; exact (natPostGuest_getReg_clob hr').symm
      · rw [natPostGuest_pc, natPostGuest_getReg_keep (by decide)]
      · intro a ha; exact (natPostGuest_getMem_safe ha).symm
      · rw [hvm_lt _ (by unfold VM_LO SG_CB_REGS; decide) (by unfold SG_CB_REGS; decide), hmem, hm0.cbZeroH]
      · refine ⟨hret_g, ⟨by simp [ExecCost.add]; have := hcost.1; omega, by simp [ExecCost.add]; exact hcost.2⟩, ?_⟩
        cases r with
        | none => exact (natPostGuest_getReg_clob (by decide)).trans hres
        | some pa =>
          obtain ⟨p, a⟩ := pa
          obtain ⟨r10, hpair, hwd⟩ := hres
          have hfull : full (ftsShape u) ((u - 1) + 1) = true := by
            rcases (by omega : u = 4 ∨ u = 5 ∨ u = 6) with rfl | rfl | rfl
            · exact full_fts.1
            · exact full_fts.2.1
            · exact full_fts.2.2
          refine ⟨(natPostGuest_getReg_clob (by decide)).trans r10,
            pairAt_safe_full (fun w hw => natPostGuest_getMem_safe hw) (by unfold VM_LO; omega) hfull (by omega) hpair,
            fun cc hcc => ?_⟩
          have hL0 : htL 0 ≤ 22 := by decide
          have hsf : SafeWord (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * cc)) := Or.inl (by
            simp only [ADDR_WOTS_DIGS, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]; unfold VM_LO; omega)
          exact (natPostGuest_getMem_safe hsf).trans (hwd cc hcc)

/-! ### What the search of the top reads besides its table and heap -/

theorem up0_frame {rs : List (Nat × Nat)} {s t : MachineState} {m : Word} (h : Up0At s m) (hm : MemEqOutside rs s t) (h2 : (t.getReg .x2).toNat ≤ m.toNat)
    (hd : ∀ n, m.toNat ≤ n ∨ 0x28000 ≤ n ∧ n < 0x40000 → ∀ r ∈ rs, n < r.1 ∨ r.2 ≤ n) : Up0At t m := by
  have hM : MEMORY_BYTES < 2 ^ 64 := by decide
  have hi := h.hi
  refine ⟨fun i hi' => ?_, h.al, h2, h.hi, fun k hk x hx => ?_⟩
  · have e : (m + BitVec.ofNat 64 (8 * i)).toNat = m.toNat + 8 * i := by
      rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; exact Nat.mod_eq_of_lt (by omega)
    rw [← h.row i hi']
    exact hm _ (by rw [e]; exact hd _ (Or.inl (by omega)))
  · have hV : htV 0 = 441 := rfl
    have hA : dpA 0 = 0x28000 := rfl
    rw [← h.dp k hk x hx]
    rw [hA] at *
    exact getMem_frame hm (by omega) (hd _ (Or.inr ⟨by omega, by omega⟩))

theorem ubf_frame {rs : List (Nat × Nat)} {s t : MachineState} {tr lf cr : Nat} {m : Word} (h : UBFAt s tr lf cr m) (hm : MemEqOutside rs s t)
    (hd : ∀ n, 0x4900 ≤ n → n < 0x49b8 → ∀ r ∈ rs, n < r.1 ∨ r.2 ≤ n) : UBFAt t tr lf cr m := by
  have hA : ADDR_UB = 0x4900 := rfl
  have q : ∀ k, k < 0xb8 → t.getMem (ubA k) = s.getMem (ubA k) := fun k hk => getMem_frame hm (by omega) (hd _ (by omega) (by omega))
  exact ⟨(q 0 (by decide)).trans h.hdr, (q 8 (by decide)).trans h.tree, (q 48 (by decide)).trans h.z0, (q 56 (by decide)).trans h.z1,
    (q 96 (by decide)).trans h.carry, (q 104 (by decide)).trans h.row, (q 112 (by decide)).trans h.offers, (q 120 (by decide)).trans h.refused,
    (q 144 (by decide)).trans h.state⟩

theorem wdigs_frame {rs : List (Nat × Nat)} {s t : MachineState} {ds : List Nat} (h : WDigs s ds (htL 0)) (hm : MemEqOutside rs s t)
    (hd : ∀ n, 0x1260 ≤ n → n < 0x1310 → ∀ r ∈ rs, n < r.1 ∨ r.2 ≤ n) : WDigs t ds (htL 0) := fun c hc => by
  have hL : htL 0 ≤ 22 := by decide
  rw [← h c hc, show ADDR_WOTS_DIGS = BitVec.ofNat 64 0x1260 from rfl, bv_ofNat_add]
  exact getMem_frame hm (by omega) (hd _ (by omega) (by omega))

/-- Arguments of the search, from the state after the rounds (`0x2f88`). -/
theorem runI (u : MachineState) (hpc : u.pc = 0x2f88#64) (gd : GoodDigest) (h8 : u.getReg .x8 = BitVec.ofNat 64 0xa8000) (h18 : u.getReg .x18 = BitVec.ofNat 64 (gd.owner 0))
    (h21 : u.getReg .x21 = BitVec.ofNat 64 gd.pos.U) (hL : u.getMem (BitVec.ofNat 64 0x1118) = BitVec.ofNat 64 gd.pos.uLog)
    (hp : u.getMem (BitVec.ofNat 64 0x10e0) = BitVec.ofNat 64 gd.pos.nat) :
    ∃ w, ColdSteps u 13 16 w ∧ w.pc = 0x1378#64 ∧ w.getReg .x1 = 0x2fbc#64 ∧ w.getReg .x10 = BitVec.ofNat 64 (RO_MS + 640 * gd.pos.uLog) ∧
      w.getReg .x11 = BitVec.ofNat 64 (0xa8000 - 64 * 2 ^ gd.pos.uLog) ∧ w.getReg .x23 = BitVec.ofNat 64 (0xa8000 - 64 * 2 ^ gd.pos.uLog) ∧
      w.getReg .x12 = BitVec.ofNat 64 gd.pos.nat ∧ w.getReg .x18 = BitVec.ofNat 64 (2 ^ gd.pos.uLog + gd.owner 0) ∧
      RegsPreserved (.x18 :: .x23 :: .x24 :: callerClob) u w ∧ ∀ a, w.getMem a = u.getMem a := by
  have hU := uLog_mem gd.pos
  have eh : u.getReg .x8 - u.getReg .x21 <<< 6 = BitVec.ofNat 64 (0xa8000 - 64 * 2 ^ gd.pos.uLog) := by
    rw [h8, h21, HTPos.U]; rcases hU with h | h | h <;> rw [h] <;> decide
  refine ⟨_, symRun_cold_sound bI (bsAt 54 13 (by decide)) u hpc trivial, rfl, rfl, ?_, eh, eh, hp, ?_, SymState.regsPreserved rfl u _, fun _ => rfl⟩
  · simp only [Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, bI.res, Addr.eval, memEval]
    rw [hL]; rcases hU with h | h | h <;> rw [h] <;> decide
  · change u.getReg .x18 + u.getReg .x21 = _
    rw [h18, h21, bv_ofNat_add, Nat.add_comm]; rfl

theorem fitPair_val {t : Tr} {p : VT × VT} (h : FitPair t p) : InMerkle p.1.val ∧ InMerkle p.2.val := by
  cases t with
  | tip _ => exact h.elim
  | join _ _ a b => exact ⟨fit_val h.1, fit_val h.2⟩

theorem pos_nat_lt (p : HTPos) : p.nat < 2 ^ 40 := by
  have h0 : p.lf0.val < 512 := p.lf0.isLt
  have h1 : p.lf1.val < 992 := p.lf1.isLt
  have h2 : p.lf2.val < 512 := p.lf2.isLt
  have h3 : p.lf3.val < 412 := p.lf3.isLt
  unfold HTPos.nat; omega
theorem cyc_eq {L : Nat} (h : L = 4 ∨ L = 5 ∨ L = 6) : msCyc L = msCyc 4 := by rcases h with rfl | rfl | rfl <;> rfl

theorem sum_fuel {A M1 M2 X : Nat} (h : A + 4000 ≤ BGS_CYC) (hx : X + 200 ≤ BG_BL) :
    25 * 14 + A + (25 * 13 + (42 + (M1 + M2 + X) + 18) + 25 * 101) ≤ 42 + (1 + (BGS_CYC + M1 + M2 + BG_BL) + 4) + 18 := by omega
theorem sum_cyc {A M1 M2 M3 : Nat} (h : A + 4000 ≤ BGS_CYC) :
    27 * 14 + A + (M1 + M2 + M3 + 3200) ≤ BGS_CYC + M1 + M2 + M3 + 65 := by omega
theorem sum_bl {A X : Nat} (h : A + X + 200 ≤ BG_BL) : 0 + A + X ≤ BG_BL := by omega

attribute [local irreducible] rF rK rB msCyc

theorem bgsSign_hyb (hM : MsUFSpecNat) (hO : OwnerSpec ownK ownB)
    (s : MachineState) (seed : BitVec 128) (gd : GoodDigest) (sib : Node) (m : Word)
    (hpc : s.pc = SG_PC_bgs_sign) (hro : RodataAt s) (htab : MsTabs s) (hgd : DigestInMem s gd)
    (hseed : SkSeedInMem s seed)
    (hub : UBFAt s (htTree 0 gd.pos.nat) (gd.pos.leafAt 0) (auth0Strip 0 sib).2 m)
    (hup : Up0At s m) (hsp : StackMS s 272) (hvm : VM_HI + 272 ≤ (s.getReg .x2).toNat)
    (hhi : (s.getReg .x2).toNat ≤ RO_MS) :
    HybRun s (ftsOfferU fullUP seed gd sib)
      (42 + (1 + (BGS_CYC + msCyc 4 + (MS_CB_EXTRA + PC_NAT * mTop 4) + BG_BL) + 4) + 18) (fun t r c =>
      Ret s t callerClob (outR s gd) ∧
      Cost c (BGS_CYC + msCyc 4 + MS_CB_EXTRA + PC_NAT * mTop 4 + 65) BG_BL ∧
      match r with
      | none => t.getReg .x16 = 0#64
      | some (f, d0) => t.getReg .x16 = 1#64 ∧ NodeRegs t .x10 .x11 .x12 f.top.1 ∧ NodeRegs t .x13 .x14 .x15 f.top.2 ∧ FtsInMem t gd f ∧ WDigs t d0 (htL 0) ∧
          InMerkle f.top.1 ∧ InMerkle f.top.2) := by
  have hB : MS_TAB_END = 14495744 := rfl
  have hvmhi : VM_HI = 0xfe0000 := rfl
  obtain ⟨e1, e2, e3⟩ : StackOK s 256 := ⟨hsp.1, by have := hsp.2.1; omega, hsp.2.2⟩
  have e4 : 14495744 + 272 ≤ (s.getReg .x2).toNat := by have := hsp.2.1; omega
  have e5 : (s.getReg .x2).toNat ≤ 0xffe7f0 := hhi
  have hM64 : MEMORY_BYTES < 2 ^ 64 := by decide
  have hMB : 0xfffa70 ≤ MEMORY_BYTES := by decide
  have hmlo := hup.lo
  have hmhi := hup.hi
  obtain ⟨t1, s1, p1, a2, a8, a9, a22, r1, m1, v1⟩ := runP s hpc ⟨e1, by omega, e3⟩ (by omega)
  obtain ⟨q, hq⟩ : ∃ q, q + 80 = (s.getReg .x2).toNat := ⟨_, Nat.sub_add_cancel (by omega)⟩
  have eqq : (s.getReg .x2).toNat - 80 = q := by omega
  rw [eqq] at a2 m1 v1
  rw [← hq] at m1
  have a2n : (t1.getReg .x2).toNat = q := by rw [a2]; exact bv_ofNat_toNat_of_lt (by omega)
  have near : ∀ n w, n + w < q ∨ q + 80 ≤ n → ∀ x ∈ [(q, q + 80)], n + w < x.1 ∨ x.2 ≤ n := fun n w h => by simpa using h
  have hlo : (0xffe7f0 : Nat) ≤ RODATA_LO := by decide
  have h2 := hyb_steps_then27 s1 (allRounds hO (seed := seed) (gd := gd) 14 (by decide) t1 0xa0000 0xa8000 [] ⟨p1,
    ro_frame m1 (fun n hn => near n 0 (by omega)) hro, dig_frame m1 (fun n a b c => near n 0 (by omega)) hgd, seed_frame m1 (near 0x10 8 (by omega)) hseed, Or.inl rfl,
    ⟨by rw [a2n]; omega, by rw [a2n]; omega, by rw [a2n]; omega⟩, by rw [a2n]; omega, by rw [a2n]; omega, a8, a9, a22⟩ (Or.inl ⟨rfl, rfl⟩))
  obtain ⟨cr, hcr⟩ : ∃ cr, cr = (auth0Strip 0 sib).2 := ⟨_, rfl⟩
  rw [← hcr] at hub
  let fin := fun (x : List (Node × Node) × Node × List Node) (y : Option ((VT × VT) × BitVec 256)) =>
    y.map fun z => let o := openPair z.1 (route gd.pos.uLog (gd.owner 0)); ((⟨nodesOf z.1, x.2.1, x.2.2, o.1, o.2⟩ : FtsOut), (decodeHWotsTarget 0 cr z.2).getD [])
  have e : ftsOfferU fullUP seed gd sib = ftsRoundsM seed gd 15 [] >>= fun x => fin x <$> fullUP (upCtx (ftsCtx gd.pos.nat x.1) gd.pos.uLog 0 (htTree 0 gd.pos.nat)
      (gd.pos.leafAt 0)) (accU (skipOK 0) 0 cr) (ftsShape gd.pos.uLog) gd.pos.uLog := by
    subst hcr
    rw [ftsOfferU]
    refine bind_congr fun x => ?_
    rcases x with ⟨tops, g, eds⟩
    rw [map_eq_bind_pure_comp]; rfl
  rw [e]
  have hown : gd.owner 0 < 2 ^ gd.pos.uLog := owner_lt gd (r := 0) (by decide)
  have hU := uLog_mem gd.pos
  have hpos : gd.pos.nat < 2 ^ 40 := pos_nat_lt gd.pos
  have htr : htTree 0 gd.pos.nat < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  have hlf : gd.pos.leafAt 0 < htN 0 := gd.pos.lf0.isLt
  have hcrT : cr < htCarryT 0 := by rw [hcr]; exact Nat.mod_lt _ (by decide)
  obtain ⟨L, hL⟩ : ∃ L, L = gd.pos.uLog := ⟨_, rfl⟩
  have hfull : full (ftsShape L) L = true := by rcases hU with h | h | h <;> rw [hL, h] <;> first | exact full_fts.1 | exact full_fts.2.1 | exact full_fts.2.2
  have hhard : (ftsShape L).hard ≤ 95356 := by rcases hU with h | h | h <;> rw [hL, h] <;> first | exact hard_le.1 | exact hard_le.2.1 | exact hard_le.2.2
  have htip : tip0 L = 2 ^ L := if_neg (by omega)
  have h64 : 16 ≤ 2 ^ L ∧ 2 ^ L ≤ 64 ∧ 2 ^ L % 16 = 0 := by rcases hU with h | h | h <;> rw [hL, h] <;> decide
  rw [← hL] at hown hU
  have h3 := h2.bind (ideal₂ := fun x => fin x <$> fullUP (upCtx (ftsCtx gd.pos.nat x.1) gd.pos.uLog 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0)) (accU (skipOK 0) 0 cr)
      (ftsShape gd.pos.uLog) gd.pos.uLog) (m₂ := 25 * 13 + (42 + (msCyc 4 + (MS_CB_EXTRA + PC_NAT * mTop 4) + (mTop 4 + 95356)) + 18) + 25 * 101)
    (P₂ := fun _ _ _ t o c => Ret s t callerClob (outR s gd) ∧ Cost c (msCyc 4 + MS_CB_EXTRA + PC_NAT * mTop 4 + 3200) (mTop 4 + 95356) ∧ outV t gd o) (by
    rintro u x c ⟨c0, c1, _, _, _, _, ⟨⟨pu, u8, nu, lu, u18, u21, ru, mu, gu, _, du⟩, _⟩, _, rfl⟩ _
    rw [if_pos (by decide)] at u8 nu
    rw [a2n, eEnd15, show gSlot (14 + 1 - 1) = 1 from rfl] at mu
    have hsa : slotA 0 = 0x2000 ∧ slotA 47 = 0x25e0 ∧ slotA (1 + 0) = 0x2020 ∧ slotA (1 + 46) = 0x25e0 ∧ slotA 1 = 0x2020 := by decide
    have mm : ∀ n, n < 2 ^ 64 → n + 0 < 0x1000 ∨ 0x1060 ≤ n → n + 0 < 0x1240 ∨ 0x1260 ≤ n → n < 0x2000 ∨ (0xd0100 ≤ n ∧ n < q - 176) ∨ q + 80 ≤ n →
        u.getMem (BitVec.ofNat 64 n) = s.getMem (BitVec.ofNat 64 n) := fun n h a b c =>
      (getMem_frame mu h (rdR_out (w := 0) a b (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))).trans (getMem_frame m1 h (near n 0 (by omega)))
    have mU : MemEqOutside (rdR 0 46 1 q ++ [(q, q + 80)]) s u := fun a ha => by
      simp only [List.forall_mem_append, List.forall_mem_singleton] at ha
      exact (mu a ha.1).trans (m1 a (by simpa using ha.2))
    have ubU : UBFAt u (htTree 0 gd.pos.nat) (gd.pos.leafAt 0) cr m := ubf_frame hub mU fun n h1 h2 => by
      simp only [List.forall_mem_append, List.forall_mem_singleton]
      exact ⟨rdR_out (w := 0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by unfold slotA; omega) (by unfold slotA; omega), by omega⟩
    have upU : Up0At u m := up0_frame hup mU (by rw [ru _ (by decide), a2n]; omega) fun n hn => by
      simp only [List.forall_mem_append, List.forall_mem_singleton]
      exact ⟨rdR_out (w := 0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by unfold slotA; omega) (by unfold slotA; omega), by omega⟩
    obtain ⟨w, s2, pw, w1, w10, w11, w23, w12, w18, r2, m2⟩ := runI u pu gd u8 u18 u21 ((mm 0x1118 (by decide) (by decide) (by decide) (Or.inl (by decide))).trans hgd.uLog)
      ((mm 0x10e0 (by decide) (by decide) (by decide) (Or.inl (by decide))).trans hgd.pos)
    rw [← hL] at w10 w11 w23 w18 ⊢
    obtain ⟨hp, ehp⟩ : ∃ hp, hp = 0xa8000 - 64 * 2 ^ L := ⟨_, rfl⟩
    rw [← ehp] at w11 w23
    have w2 : w.getReg .x2 = BitVec.ofNat 64 q := by rw [r2 _ (by decide), ru _ (by decide)]; exact a2
    have w2n : (w.getReg .x2).toNat = q := by rw [w2]; exact bv_ofNat_toNat_of_lt (by omega)
    have hpn : (BitVec.ofNat 64 hp).toNat = hp := bv_ofNat_toNat_of_lt (by omega)
    have tbn : (BitVec.ofNat 64 (RO_MS + 640 * L)).toNat = 0xffe7f0 + 640 * L := bv_ofNat_toNat_of_lt (by simp only [RO_MS]; omega)
    have hMS : MS_STATE = 0x110000 := rfl
    have ubW : UBFAt w (htTree 0 gd.pos.nat) (gd.pos.leafAt 0) cr m := ubf_frame (rs := []) ubU (fun a _ => m2 a) fun _ _ _ => by simp
    have upW : Up0At w m := up0_frame (rs := []) upU (fun a _ => m2 a) (by rw [w2n]; omega) fun _ _ => by simp
    have h4 := hyb_ms_uf hM w gd.pos.nat (htTree 0 gd.pos.nat) (gd.pos.leafAt 0) cr L x.1 m (BitVec.ofNat 64 (RO_MS + 640 * L)) (BitVec.ofNat 64 hp) pw
      (by omega) (by omega) hpos htr hlf hcrT ubW upW
      (fun i hi => by
        rw [m2, ← htab L (by omega) i hi, bv_ofNat_add]
        exact mm _ (by simp only [RO_MS]; omega) (by simp only [RO_MS]; omega) (by simp only [RO_MS]; omega) (Or.inr (Or.inr (by simp only [RO_MS]; omega))))
      (by rw [tbn]; omega) (by rw [tbn, w2n]; omega) (by rw [tbn]; omega) (by rw [hpn]; omega) (by rw [hpn]; omega) (by rw [hpn, htip, hMS]; omega)
      (fun i h1 h2 => by
        rw [htip] at h1 h2
        have hl : msLv (ftsCtx gd.pos.nat x.1) L i = x.1.getD (i - 2 ^ L) 0 := by
          change x.1.getD (i - 2 ^ Nat.log2 i) 0 = _
          rw [log2_tab L (by omega) i (by omega) h1 h2]
        have hlen : x.1.length = 2 ^ L := by rw [lu, hL]; rfl
        have := nu (i - 2 ^ L) (by rw [hlen]; omega)
        rw [hl, bv_ofNat_add, bv_ofNat_add, show hp + 64 * i = 0xa8000 + 64 * (i - 2 ^ L) by omega, show hp + (64 * i + 32) = 0xa8000 + 64 * (i - 2 ^ L) + 32 by omega]
        exact ⟨NodeAt.same m2 this.1, NodeAt.same m2 this.2⟩)
      ⟨by rw [w2n]; omega, by rw [w2n]; omega, by rw [w2n]; omega⟩ (by rw [w2n]; omega) w10 w11 w12
    refine (hyb_then_steps_var27 (M := 101) ((hyb_steps_then27 s2 h4).map (fin x)) ?_).conseq (by omega) fun _ _ _ h _ => h
    rintro v o c ⟨y, ⟨c0', c', _, hc0', hbl0', _, ⟨⟨pv, rv, mv⟩, kv, hy⟩, _, rfl⟩, rfl⟩ _
    rw [hpn, htip] at mv
    simp only [uMem, stk, w2n, MS_STATE, MS_TAB_END, List.cons_append, List.nil_append] at mv
    rw [w1] at pv
    have pv : v.pc = 0x2fbc#64 := pv
    have out : ∀ n w, n + w < 0x1000 ∨ 0x1060 ≤ n → n + w < 0x1260 ∨ 0x1310 ≤ n → n + w < 0x4900 ∨ 0x49b8 ≤ n → n + w < 0xa0000 ∨ 0xd0100 ≤ n →
        n + w < 0x110000 ∨ 14495744 ≤ n → n + w < q - 192 ∨ q ≤ n →
        ∀ x ∈ [((0x1000 : Nat), (0x1060 : Nat)), (0x1260, 0x1310), (ADDR_UB, ADDR_UB + 0xb8), (hp + 64, hp + 64 * 2 ^ L), (0x110000, 14495744), (q - 192, q)],
          n + w < x.1 ∨ x.2 ≤ n := fun n w a b c d e f => by
      simp only [List.forall_mem_cons, ADDR_UB]
      exact ⟨a, b, c, by omega, e, f, fun _ h => absurd h List.not_mem_nil⟩
    have mwv : MemEqOutside _ u v := fun a ha => (mv a ha).trans (m2 a)
    have s3 := symRun_cold_sound bQ (bsAt 67 2 (by decide)) v pv trivial
    have r3 : RegsPreserved callerClob v (bQ.res.toState v) := SymState.regsPreserved rfl v _
    have m3 : ∀ a, (bQ.res.toState v).getMem a = v.getMem a := fun _ => rfl
    have p3 : (bQ.res.toState v).pc = if v.getReg .x10 == 0#64 then 0x3028#64 else 0x2fc4#64 := rfl
    have a16 : (bQ.res.toState v).getReg .x16 = v.getReg .x10 := rfl
    generalize bQ.res.toState v = v' at *
    have rsw : RegsPreserved (.x2 :: rdClob ++ [.x24]) s v' := (((r1.trans ru (c := .x2 :: rdClob ++ [.x24]) (by decide) (by decide)).trans r2 (fun _ h => h) (by decide)).trans rv
      (fun _ h => h) (by decide)).trans r3 (fun _ h => h) (by decide)
    have muv : MemEqOutside _ u v' := fun a ha => (m3 a).trans (mwv a ha)
    have v2 : v'.getReg .x2 = BitVec.ofNat 64 q := by rw [r3 _ (by decide), rv _ (by decide)]; exact w2
    have keep : ∀ x ∈ saves q s, v'.getMem (BitVec.ofNat 64 x.1) = x.2 ∧ q ≤ x.1 ∧ x.1 < q + 80 := fun x hx => by
      have hx' : q ≤ x.1 ∧ x.1 < q + 80 := by
        simp only [saves, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega
      refine ⟨Eq.trans ?_ (v1 x hx), hx'⟩
      exact (getMem_frame muv (by omega) (out x.1 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))).trans
        (getMem_frame mu (by omega) (rdR_out (w := 0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))
    have frame : ∀ {z : MachineState}, MemEqOutside [(0x1a40, 0x1a48), (mnodeA 0, mnodeA gd.pos.uLog)] v' z → MemEqOutside (outR s gd) s z := fun {z} hz a ha => by
      simp only [List.forall_mem_cons, stk, MS_STATE, MS_TAB_END, ADDR_UB] at ha
      obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, _⟩ := ha
      rw [hz a (by simp only [List.forall_mem_cons]; exact ⟨b3, b5, fun _ h => absurd h List.not_mem_nil⟩), muv a (out a.toNat 0 b1 (by omega) b7 b9 b10 (by omega)), mu a,
        m1 a (near a.toNat 0 (by omega))]
      exact rdR_out (n := a.toNat) (w := 0) b1 (by omega) b6 b8 b9 (by omega) (by unfold slotA at *; omega) (by unfold slotA at *; omega)
    cases y with
    | none =>
      have hy : v.getReg .x10 = 0#64 := hy
      rw [hy] at p3 a16
      have s4 := symRun_cold_sound bF (bsAt 94 2 (by decide)) v' p3 trivial
      have r4 : RegsPreserved callerClob v' (bF.res.toState v') := SymState.regsPreserved rfl v' _
      have m4 : ∀ a, (bF.res.toState v').getMem a = v'.getMem a := fun _ => rfl
      have a5 : (bF.res.toState v').getReg .x5 = BitVec.ofNat 64 (q + 80) := (congrArg (· + 80#64) v2).trans (bv_ofNat_add q 80)
      have p4 : (bF.res.toState v').pc = 0x3140#64 := rfl
      have b16 : (bF.res.toState v').getReg .x16 = 0#64 := a16
      generalize bF.res.toState v' = z at *
      obtain ⟨z', s5, p5, r5, m5, k5⟩ := runX z p4 q s hq ⟨e1, by omega, e3⟩ (by omega) ((r4 _ (by decide)).trans v2) a5
        (fun x hx => (m4 _).trans (keep x hx).1) (rsw.trans r4 (fun _ h => h) (by decide))
      refine ⟨2 + 2 + 12, 2 + 2 + 12, z', by decide, (s3.trans s4).trans s5, fun hk' hc' hkle' hcle' => ?_⟩
      exact ⟨⟨p5, r5, frame fun a _ => (m5 a).trans (m4 a)⟩,
        cost_mono (cost_add (cost_add (K₁ := 351) (B₁ := 0) ⟨by simp [hbl0']; omega, by simp [hbl0']⟩ kv) (cost_steps (K := 27 * 101) (by omega))) (by omega) (by omega),
        (k5 _ (by decide)).trans b16⟩
    | some pa =>
      obtain ⟨p, a⟩ := pa
      obtain ⟨hy, hP, hW⟩ : v.getReg .x10 = 1#64 ∧ PairAt v (BitVec.ofNat 64 hp) (ftsShape L) p ∧ WDigs v ((decodeHWotsTarget 0 cr a).getD []) (htL 0) := hy
      rw [hy] at p3
      obtain ⟨n, hn⟩ : ∃ n, L = n + 1 := ⟨L - 1, by omega⟩
      have hj : (2 ^ L + gd.owner 0) / 2 ^ (n + 1) = 1 := by
        rw [← hn, Nat.add_div_left _ (Nat.two_pow_pos L), Nat.div_eq_of_lt hown]
      have hvt : ∀ (x : VT) (i : Nat), VTAt v (BitVec.ofNat 64 hp) x i → VTAt v' (BitVec.ofNat 64 hp) x i := by
        intro x
        induction x with
        | low _ _ => exact fun i h => ⟨NodeAt.same m3 h.1, (m3 _).trans h.2⟩
        | up _ _ _ ih1 ih2 => exact fun i h => ⟨NodeAt.same m3 h.1, ih1 _ h.2.1, ih2 _ h.2.2⟩
      obtain ⟨z, s4, p4, a5, b16, n1, n2, r4, m4, nc, np⟩ := runFound v' p3 (hp := hp) (j := 2 ^ L + gd.owner 0) (n := n) (q := q) (t := ftsShape L) (p := p) (by omega)
        (by rw [← hn]; exact hfull) hj (by omega) (by omega) (by rw [hMS]; omega) ⟨hP.fit, hvt _ _ hP.left, hvt _ _ hP.right⟩ v2
        (by rw [r3 _ (by decide), rv _ (by decide)]; exact w18) (by rw [r3 _ (by decide), rv _ (by decide)]; exact w23) (a16.trans hy)
      rw [← hn, route_add] at nc np
      rw [← hn] at m4
      have hmn : mnodeA 0 = 0x30a0 ∧ mnodeA L ≤ 0x3160 := by unfold mnodeA; omega
      have far : ∀ n w, n + w < 0x1a40 ∨ 0x1a48 ≤ n → n + w < 0x30a0 ∨ 0x3160 ≤ n → ∀ x ∈ [((0x1a40 : Nat), (0x1a48 : Nat)), (mnodeA 0, mnodeA L)], n + w < x.1 ∨ x.2 ≤ n :=
        fun n w a b => by
          simp only [List.forall_mem_cons]
          exact ⟨a, by omega, fun _ h => absurd h List.not_mem_nil⟩
      obtain ⟨z', s5, p5, r5, m5, k5⟩ := runX z p4 q s hq ⟨e1, by omega, e3⟩ (by omega) ((r4 _ (by decide)).trans v2) a5
        (fun x hx => by
          obtain ⟨g1, g2, g3⟩ := keep x hx
          exact (getMem_frame m4 (by omega) (far x.1 0 (by omega) (by omega))).trans g1)
        (rsw.trans r4 (fun _ h => h) (by decide))
      have sl : ∀ i < 47, ∀ nd, NodeAt u (BitVec.ofNat 64 (slotA i)) nd → NodeAt z' (BitVec.ofNat 64 (slotA i)) nd := fun i hi nd h => by
        have hs : slotA i = 0x2000 + 32 * i := rfl
        exact NodeAt.same m5 (node_frame m4 (by omega) (far _ 16 (by omega) (by omega))
          (node_frame muv (by omega) (out _ 16 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) h))
      have wz : WDigs z' ((decodeHWotsTarget 0 cr a).getD []) (htL 0) :=
        wdigs_frame (rs := []) (wdigs_frame (wdigs_frame (rs := []) hW (fun a _ => m3 a) fun _ _ _ => by simp) m4 fun n h1 h2 => far n 0 (by omega) (by omega))
          (fun a _ => m5 a) fun _ _ _ => by simp
      refine ⟨2 + (7 + 12 * (n + 1) + 8) + 12, 2 + (7 + 12 * (n + 1) + 8) + 12, z', by omega, (s3.trans s4).trans s5, fun hk' hc' hkle' hcle' => ?_⟩
      refine ⟨⟨p5, r5, frame fun a ha => (m5 a).trans (m4 a (hL ▸ ha))⟩,
        cost_mono (cost_add (cost_add (K₁ := 351) (B₁ := 0) ⟨by simp [hbl0']; omega, by simp [hbl0']⟩ kv) (cost_steps (K := 27 * 101) (by omega))) (by omega) (by omega),
        (k5 _ (by decide)).trans b16,
        ⟨(k5 _ (by decide)).trans n1.1, (k5 _ (by decide)).trans n1.2.1, (k5 _ (by decide)).trans n1.2.2⟩,
        ⟨(k5 _ (by decide)).trans n2.1, (k5 _ (by decide)).trans n2.2.1, (k5 _ (by decide)).trans n2.2.2⟩, ?_, wz, (fitPair_val hP.fit).1, (fitPair_val hP.fit).2⟩
      refine ⟨sl 0 (by decide) _ (gu rfl), fun i hi => sl (1 + i) (by omega) _ (du i (by rw [eEnd15]; exact hi)), fun k hk => ?_, ?_⟩
      · rw [← hL] at hk
        have := np k hk
        rw [hL] at this
        exact NodeAt.same m5 this
      · rw [hL] at nc
        exact (m5 _).trans nc)
  refine h3.conseq (sum_fuel sums.1 (X := mTop 4 + 95356) ((Nat.add_le_add_right (Nat.le_add_left (mTop 4 + 95356) (rB ownB 15)) 200).trans sums.2.2)) ?_
  rintro t o c ⟨u, x, c1, c2, ⟨c0, c', _, hc0, hbl0, _, ⟨_, k1⟩, _, rfl⟩, _, ⟨g1, k2, g2⟩, _, rfl⟩ _
  exact ⟨g1, cost_mono (cost_add (cost_add (K₁ := 378) (B₁ := 0) ⟨by simp [hbl0]; omega, by simp [hbl0]⟩ k1) k2) (sum_cyc sums.2.1) (sum_bl sums.2.2), g2⟩

end ShrincsGolfCandidate.S2769.Machine.FtsSignP
end FoldFtsSignMain
