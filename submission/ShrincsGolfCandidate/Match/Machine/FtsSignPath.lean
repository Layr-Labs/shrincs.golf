import ShrincsGolfCandidate.Match.Machine.FtsSignBase

/-! # `bgs_sign`: the path in the chosen tree, and the loop that copies it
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

/-! ### The copy loop -/

shrincs_block bL := symRun {} ((CODE_bgs_sign.drop 64).take 12) 0x2be0#64 40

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

theorem pathStep (s : MachineState) (hpc : s.pc = 0x2be0#64) (hp i k : Nat) (hi : i < 128) (hk : k < 37) (h8 : hp % 8 = 0) (hh : hp + 0x1000 ≤ MS_STATE) (nd : Node)
    (h18 : s.getReg .x18 = BitVec.ofNat 64 i) (h23 : s.getReg .x23 = BitVec.ofNat 64 hp) (h30 : s.getReg .x30 = BitVec.ofNat 64 (0x3000 + 32 * k))
    (hn : NodeAt s (BitVec.ofNat 64 hp + BitVec.ofNat 64 (32 * (i ^^^ 1))) nd) (hm : InMerkle nd) :
    ∃ t, Steps signImage s 12 12 t ∧ t.pc = (if i / 2 ≠ 1 then 0x2be0#64 else 0x2c10#64) ∧ t.getReg .x18 = BitVec.ofNat 64 (i / 2) ∧
      t.getReg .x30 = BitVec.ofNat 64 (0x3000 + 32 * (k + 1)) ∧ RegsPreserved [.x5, .x6, .x7, .x18, .x30] s t ∧ MemEqOutside [(mnodeA k, mnodeA k + 32)] s t ∧
      NodeAt t (BitVec.ofNat 64 (mnodeA k)) nd := by
  obtain ⟨a1, a2, a3, a4⟩ := idx_arith i hi
  have hM : mnodeA k + 32 ≤ 0x4000 ∧ mnodeA k % 8 = 0 := by unfold mnodeA; omega
  have h30_160 : BitVec.ofNat 64 (0x3000 + 32 * k) + 160#64 = BitVec.ofNat 64 (mnodeA k) := by
    rw [bv_ofNat_add]; unfold mnodeA; congr 1; omega
  have h30_168 : BitVec.ofNat 64 (0x3000 + 32 * k) + 168#64 = BitVec.ofNat 64 (mnodeA k) + 8#64 := by
    rw [bv_ofNat_add, bv_ofNat_add]; unfold mnodeA; congr 1; omega
  have h30_176 : BitVec.ofNat 64 (0x3000 + 32 * k) + 176#64 = BitVec.ofNat 64 (mnodeA k) + 16#64 := by
    rw [bv_ofNat_add, bv_ofNat_add]; unfold mnodeA; congr 1; omega
  have hb : bL.res.obligs s := by
    simp only [Result.obligs, bL.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h18, h23, h30]
    change accessValid (BitVec.ofNat 64 (0x3000 + 32 * k) + 176#64) 8 = true ∧ accessValid (BitVec.ofNat 64 (0x3000 + 32 * k) + 168#64) 8 = true ∧
      accessValid (BitVec.ofNat 64 (0x3000 + 32 * k) + 160#64) 8 = true ∧ accessValid (BitVec.ofNat 64 hp + (BitVec.ofNat 64 i ^^^ 1#64) <<< 5 + BitVec.ofNat 64 8) 8 = true ∧
      accessValid (BitVec.ofNat 64 hp + (BitVec.ofNat 64 i ^^^ 1#64) <<< 5 + BitVec.ofNat 64 0) 8 = true
    rw [h30_176, h30_168, h30_160, a1]; simp only [bv_ofNat_add]
    simp only [MS_STATE] at hh
    refine ⟨valid8 ?_ ?_, valid8 ?_ ?_, valid8 ?_ ?_, valid8 ?_ ?_, valid8 ?_ ?_⟩ <;> (try unfold MEMORY_BYTES) <;> omega
  have e0 : s.getReg .x23 + (s.getReg .x18 ^^^ 1#64) <<< 5 = BitVec.ofNat 64 hp + BitVec.ofNat 64 (32 * (i ^^^ 1)) := by rw [h23, h18, a1]
  have hst := sto3 (s := s) (t := bL.res.toState s) (a := mnodeA k) (x := nodeLo0 nd) (y := nodeLo1 nd) (z := 0#64) (by omega) (fun b => by
    simp only [Result.toState_getMem, bL.res, memEval, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero, show (5#64 : Word).toNat % 64 = 5 from rfl, h30, h30_176, h30_168, h30_160, e0, hn.1, hn.2.1])
  refine ⟨_, symRun_sound bL (bsAt 64 12 (by decide)) s hpc hb, ?_, ?_, ?_, SymState.regsPreserved rfl s _, hst.2.2.2, hst.1, hst.2.1, ?_⟩
  · change (if s.getReg .x18 >>> 1 != 1#64 then 0x2be0#64 else 0x2c10#64) = _
    rw [h18, a3]; simp only [decide_eq_true_eq]
  · change s.getReg .x18 >>> 1 = _
    rw [h18, a2]
  · change s.getReg .x30 + 32#64 = _
    rw [h30, bv_ofNat_add _ 32, show 0x3000 + 32 * k + 32 = 0x3000 + 32 * (k + 1) by omega]
  · rw [hst.2.2.1, hiBit_zero hm]

theorem pathLoop {hp j u : Nat} (hj : j / 2 ^ u = 1) (hu : u ≤ 6) (h8 : hp % 8 = 0) (hh : hp + 0x1000 ≤ MS_STATE) (h5 : 0x5000 ≤ hp) (P : Nat → Node) (hP : ∀ k < u, InMerkle (P k)) :
    ∀ (m k : Nat) (s : MachineState), k + (m + 1) = u → s.pc = 0x2be0#64 → s.getReg .x18 = BitVec.ofNat 64 (j / 2 ^ k) → s.getReg .x23 = BitVec.ofNat 64 hp →
      s.getReg .x30 = BitVec.ofNat 64 (0x3000 + 32 * k) → (∀ i < u, NodeAt s (BitVec.ofNat 64 hp + BitVec.ofNat 64 (32 * (j / 2 ^ i ^^^ 1))) (P i)) →
      ∃ t, Steps signImage s (12 * (m + 1)) (12 * (m + 1)) t ∧ t.pc = 0x2c10#64 ∧ RegsPreserved [.x5, .x6, .x7, .x18, .x30] s t ∧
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
