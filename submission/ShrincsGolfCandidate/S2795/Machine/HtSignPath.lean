import ShrincsGolfCandidate.S2795.Machine.HtSignBlk2

/-! # Lane S3: copy of the path of a layer -/

namespace ShrincsGolfCandidate.S2795.Machine.HtS

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.LeafMathSpecs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Blocks -/

theorem b14_run {s : MachineState} {l n : Nat} (hpc : s.pc = hsP 183) (hl : l < 4) (hn : n < 2 ^ 16) (h20 : s.getReg .x20 = BitVec.ofNat 64 l) (h23 : s.getReg .x23 = BitVec.ofNat 64 n)
    (h27 : s.getReg .x27 = BitVec.ofNat 64 (RODATA_LO + 128 * l)) (mv : MetaV s (BitVec.ofNat 64 (RODATA_LO + 128 * l)) l) :
    ∃ t, Steps signImage s 4 4 t ∧ t.pc = (if l % 2 = 1 then hsP 187 else hsP 202) ∧ t.getReg .x6 = BitVec.ofNat 64 (mnodeA (dblOff l)) ∧ t.getReg .x23 = BitVec.ofNat 64 (n / 2) ∧
      RegsPreserved [.x5, .x6, .x23] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hR : RODATA_LO = 16775968 := rfl
  have m3 := mv.pth
  simp only [bv_ofNat_add] at m3
  refine ⟨_, hs_steps 183 4 b14 (by decide) s hpc ?_, ?_, ?_, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · ev [b14.res, h27]; exact accN0 (by omega) (by omega)
  · ev [b14.res, h20]; interval_cases l <;> decide
  · ev [b14.res, h27, m3]
  · ev [b14.res, h23, sh1]; exact bv_shr_ofNat_eq n 1 (by omega)

theorem b15_run {s : MachineState} {sh : Nat} (hpc : s.pc = hsP 187) (hsh : sh ≤ 1) (h24 : s.getReg .x24 = BitVec.ofNat 64 sh) :
    ∃ t, Steps signImage s 1 1 t ∧ t.pc = (if sh = 0 then hsP 188 else hsP 202) ∧ RegsPreserved [] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, hs_steps 187 1 b15 (by decide) s hpc (by simp [Result.obligs, b15.res, Oblig.all]), ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  ev [b15.res, h24]; interval_cases sh <;> decide

/-- The single node. -/
theorem b16_run {s : MachineState} {l n H D : Nat} {nd : Node} (hpc : s.pc = hsP 188) (hl : l < 4) (hn : n < 2048) (hH8 : H % 8 = 0) (hH : H ≤ 0x100000) (hD8 : D % 8 = 0) (hD : D + 32 ≤ 2 ^ 24)
    (h20 : s.getReg .x20 = BitVec.ofNat 64 l) (h23 : s.getReg .x23 = BitVec.ofNat 64 n) (h25 : s.getReg .x25 = BitVec.ofNat 64 H)
    (hp : s.getMem (ADDR_SINGLE + BitVec.ofNat 64 (8 * l)) = BitVec.ofNat 64 D) (hm : NodeAt s (BitVec.ofNat 64 (H + 32 * (n ^^^ 1))) nd) :
    ∃ t, Steps signImage s 14 14 t ∧ t.pc = hsP 202 ∧ NodeAt t (BitVec.ofNat 64 D) nd ∧ t.getReg .x23 = BitVec.ofNat 64 (n / 2) ∧
      RegsPreserved [.x5, .x7, .x10, .x11, .x12, .x23] s t ∧ MemEqOutside [(D, D + 24)] s t := by
  have hx : n ^^^ 1 < 2048 := xor1_lt (k := 11) hn (by decide)
  obtain ⟨m0, m1, m2⟩ := hm
  simp only [bv_ofNat_add, ADDR_SINGLE] at m0 m1 m2 hp
  have e3 := shlN (a := l) (k := 3) (by decide) (by omega)
  have e5 := shlN (a := n ^^^ 1) (k := 5) (by decide) (by omega)
  have a0 : l * 2 ^ 3 + 5056 = 5056 + 8 * l := by omega
  have a1 : (n ^^^ 1) * 2 ^ 5 = 32 * (n ^^^ 1) := by omega
  have hs := hs_steps 188 14 b16 (by decide) s hpc (by
    ev [b16.res, h20, h23, h25, xor1N (show n < 2 ^ 16 by omega), sh3, sh5, e3, e5, a0, a1, hp]
    generalize n ^^^ 1 = y at *
    exact ⟨accN0 (by omega) (by omega), accN0 (by omega) (by omega), accN0 (by omega) (by omega), accN0 (by omega) (by omega), accN0 (by omega) (by omega), accN0 (by omega) (by omega),
      accN0 (by omega) (by omega)⟩)
  refine ⟨_, hs, by simp only [Result.toState_pc, b16.res, E.eval]; decide, ⟨?_, ?_, ?_⟩, ?_, SymState.regsPreserved rfl s _, memOne (by omega) fun a ha => ?_⟩
  all_goals ev [b16.res, h20, h23, h25, xor1N (show n < 2 ^ 16 by omega), sh1, sh3, sh5, e3, e5, a0, a1, hp, m0, m1, m2]
  · rw [if_neg (ofNat_ne (by omega) (by omega) (by omega)), if_neg (ofNat_ne (by omega) (by omega) (by omega))]; exact if_pos trivial
  · rw [if_neg (ofNat_ne (by omega) (by omega) (by omega))]; exact if_pos trivial
  · exact if_pos trivial
  · exact bv_shr_ofNat_eq n 1 (by omega)
  · rw [if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega))]

/-- One doubled node. -/
theorem b17_run {s : MachineState} {n H D : Nat} {nd : Node} (hpc : s.pc = hsP 202) (hn : n < 2048) (hH8 : H % 8 = 0) (hH : H ≤ 0x100000) (hD8 : D % 8 = 0) (hD : D + 32 ≤ 2 ^ 24)
    (h23 : s.getReg .x23 = BitVec.ofNat 64 n) (h25 : s.getReg .x25 = BitVec.ofNat 64 H) (h6 : s.getReg .x6 = BitVec.ofNat 64 D) (hm : NodeAt s (BitVec.ofNat 64 (H + 32 * (n ^^^ 1))) nd) :
    ∃ t, Steps signImage s 13 13 t ∧ t.pc = (if n / 2 = 1 then hsP 215 else hsP 202) ∧ NodeAt t (BitVec.ofNat 64 D) nd ∧ t.getReg .x23 = BitVec.ofNat 64 (n / 2) ∧
      t.getReg .x6 = BitVec.ofNat 64 (D + 32) ∧ RegsPreserved [.x5, .x6, .x10, .x11, .x12, .x23] s t ∧ MemEqOutside [(D, D + 24)] s t := by
  have hx : n ^^^ 1 < 2048 := xor1_lt (k := 11) hn (by decide)
  obtain ⟨m0, m1, m2⟩ := hm
  simp only [bv_ofNat_add] at m0 m1 m2
  have e5 := shlN (a := n ^^^ 1) (k := 5) (by decide) (by omega)
  have a1 : (n ^^^ 1) * 2 ^ 5 = 32 * (n ^^^ 1) := by omega
  have e1 : BitVec.ofNat 64 n >>> 1 = BitVec.ofNat 64 (n / 2) := bv_shr_ofNat_eq n 1 (by omega)
  have hs := hs_steps 202 13 b17 (by decide) s hpc (by
    ev [b17.res, h23, h25, h6, xor1N (show n < 2 ^ 16 by omega), sh5, e5, a1]
    generalize n ^^^ 1 = y at *
    exact ⟨accN0 (by omega) (by omega), accN0 (by omega) (by omega), accN0 (by omega) (by omega), accN0 (by omega) (by omega), accN0 (by omega) (by omega), accN0 (by omega) (by omega)⟩)
  refine ⟨_, hs, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, SymState.regsPreserved rfl s _, memOne (by omega) fun a ha => ?_⟩
  all_goals ev [b17.res, h23, h25, h6, xor1N (show n < 2 ^ 16 by omega), sh1, sh5, e5, e1, a1, m0, m1, m2, bne_iff_ne]
  · by_cases h : n / 2 = 1
    · rw [if_pos h, if_neg (by rw [h]; exact fun h => h rfl)]
    · rw [if_neg h, if_pos (ofNat_ne (by omega) (by decide) h)]
  · rw [if_neg (ofNat_ne (by omega) (by omega) (by omega)), if_neg (ofNat_ne (by omega) (by omega) (by omega))]; exact if_pos trivial
  · rw [if_neg (ofNat_ne (by omega) (by omega) (by omega))]; exact if_pos trivial
  · exact if_pos trivial
  · rw [if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega))]

theorem b18_run {s : MachineState} {l : Nat} (hpc : s.pc = hsP 215) (hl : l < 4) (h20 : s.getReg .x20 = BitVec.ofNat 64 l) :
    ∃ t, Steps signImage s 3 3 t ∧ t.pc = (if l + 1 < 4 then hsP 21 else hsP 218) ∧ t.getReg .x20 = BitVec.ofNat 64 (l + 1) ∧ RegsPreserved [.x5, .x20] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, hs_steps 215 3 b18 (by decide) s hpc (by simp [Result.obligs, b18.res, Oblig.all]), ?_, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · ev [b18.res, h20]; interval_cases l <;> decide
  · ev [b18.res, h20]

/-! ### Heap indices of a path -/

theorem xor1_eq (y : Nat) : y ^^^ 1 = if y % 2 = 0 then y + 1 else y - 1 := by
  have h1 : (y ^^^ 1) / 2 = y / 2 := by rw [Nat.xor_div_two]; simp
  have h2 : (y ^^^ 1) % 2 = (y + 1) % 2 := by
    rw [show (y ^^^ 1) % 2 = y % 2 ^^^ 1 % 2 from Nat.xor_mod_two_pow (n := 1)]
    rcases Nat.mod_two_eq_zero_or_one y with h | h <;> rw [h] <;> simp <;> omega
  split_ifs <;> omega

theorem xor_add {k x : Nat} (hk : 1 ≤ k) : (2 ^ k + x) ^^^ 1 = 2 ^ k + (x ^^^ 1) := by
  have h2 : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
  rw [xor1_eq, xor1_eq]; split_ifs <;> omega

theorem path_len (lv : List (List Node)) (l lf : Nat) : (authPath lv l lf).length = htHeight l - shallow l lf := by simp [authPath]

/-- Node `j` of the path. -/
theorem path_node {s : MachineState} {H l lf j : Nat} {lv : List (List Node)} (hl : l < 4) (hlf : lf < htN l) (h : HeapAt s (BitVec.ofNat 64 H) l lv) (hj : j < htHeight l - shallow l lf) :
    NodeAt s (BitVec.ofNat 64 (H + 32 * ((2 ^ (htHeight l - shallow l lf) + leafIdx l lf) / 2 ^ j ^^^ 1))) ((authPath lv l lf).getD j 0) ∧
      ((authPath lv l lf).getD j 0).toNat < CARRY_RADIX ∧ (2 ^ (htHeight l - shallow l lf) + leafIdx l lf) / 2 ^ j < 2048 ∧
      (2 ^ (htHeight l - shallow l lf) + leafIdx l lf) / 2 ^ j = 2 ^ (htHeight l - shallow l lf - j) + leafIdx l lf / 2 ^ j := by
  have hd := tree_full l hl
  have hle : leafIdx l lf < (lv.getD (shallow l lf) []).length ∧ leafIdx l lf ^^^ 1 < (lv.getD (shallow l lf) []).length ∧ leafIdx l lf < 2 ^ (htHeight l - shallow l lf) := by
    have hh : 9 ≤ htHeight l := by interval_cases l <;> decide
    by_cases hs : htDeep l ≤ lf
    · have e1 : shallow l lf = 1 := if_pos hs
      have e2 : leafIdx l lf = htDeep l / 2 + (lf - htDeep l) := if_pos hs
      have : leafIdx l lf < 2 ^ (htHeight l - 1) := by omega
      rw [e1, h.len 1 le_rfl (by omega)]
      exact ⟨this, xor1_lt this (by omega), this⟩
    · have e1 : shallow l lf = 0 := if_neg hs
      have e2 : leafIdx l lf = lf := if_neg hs
      rw [e1, h.deep, e2]
      have hx : lf ^^^ 1 < htDeep l := by
        rw [xor1_eq]; split_ifs <;> omega
      refine ⟨by omega, hx, lt_of_lt_of_le (by omega : lf < htDeep l) ?_⟩
      interval_cases l <;> decide
  obtain ⟨h1, h2, h3⟩ := hle
  generalize hx : leafIdx l lf = x at *
  have hsj : shallow l lf + j < htHeight l := by omega
  have hdiv : (2 ^ (htHeight l - shallow l lf) + x) / 2 ^ j = 2 ^ (htHeight l - shallow l lf - j) + x / 2 ^ j := by
    rw [show 2 ^ (htHeight l - shallow l lf) = 2 ^ (htHeight l - shallow l lf - j) * 2 ^ j by rw [← pow_add]; congr 1; omega, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), Nat.add_comm]
  have hxj : x / 2 ^ j < 2 ^ (htHeight l - shallow l lf - j) := Nat.div_lt_of_lt_mul (by rw [← pow_add]; rwa [show j + (htHeight l - shallow l lf - j) = htHeight l - shallow l lf by omega])
  have hlen : x / 2 ^ j ^^^ 1 < (lv.getD (shallow l lf + j) []).length := by
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simpa using h2
    · rw [h.len _ (by omega) hsj, show htHeight l - (shallow l lf + j) = htHeight l - shallow l lf - j by omega]; exact xor1_lt hxj (by omega)
  have e : (authPath lv l lf).getD j 0 = (lv.getD (shallow l lf + j) []).getD (x / 2 ^ j ^^^ 1) 0 := by
    rw [List.getD_eq_getElem?_getD, authPath, List.getElem?_map, List.getElem?_range hj]; simp [hx]
  have hm := h.mem _ hsj _ hlen
  rw [bv_ofNat_add, show htHeight l - (shallow l lf + j) = htHeight l - shallow l lf - j by omega] at hm
  refine ⟨?_, ?_, ?_, hdiv⟩
  · rw [hdiv, xor_add (by omega), e]; exact hm
  · rw [e, ← List.getElem_eq_getD (h := hlen)]; exact h.lt _ hsj _ (List.getElem_mem _)
  · have hh : htHeight l ≤ 10 := by interval_cases l <;> decide
    have hp : 2 ^ (htHeight l - shallow l lf) ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) (by omega)
    exact lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)

theorem idx_lt {l lf : Nat} (hl : l < 4) (hlf : lf < htN l) : leafIdx l lf < 2 ^ (htHeight l - shallow l lf) := by
  have hd := tree_full l hl
  by_cases hs : htDeep l ≤ lf
  · rw [show shallow l lf = 1 from if_pos hs, show leafIdx l lf = htDeep l / 2 + (lf - htDeep l) from if_pos hs]; omega
  · rw [show shallow l lf = 0 from if_neg hs, show leafIdx l lf = lf from if_neg hs]
    refine lt_of_lt_of_le (by omega : lf < htDeep l) ?_
    interval_cases l <;> decide

/-! ### The copy -/

/-- `r + 1` doubled nodes, from node `j` to the end of the path. -/
theorem copy_run {H l lf : Nat} {lv : List (List Node)} (hl : l < 4) (hlf : lf < htN l) (hH8 : H % 8 = 0) (hHlo : 0x50000 ≤ H) (hH : H ≤ 0x100000) : ∀ (r j D : Nat) (s : MachineState),
    j + (r + 1) = htHeight l - shallow l lf → D % 8 = 0 → D + 32 * (r + 1) ≤ 0x4000 → s.pc = hsP 202 → HeapAt s (BitVec.ofNat 64 H) l lv →
    s.getReg .x23 = BitVec.ofNat 64 ((2 ^ (htHeight l - shallow l lf) + leafIdx l lf) / 2 ^ j) → s.getReg .x25 = BitVec.ofNat 64 H → s.getReg .x6 = BitVec.ofNat 64 D →
    ∃ t, Steps signImage s (13 * (r + 1)) (13 * (r + 1)) t ∧ t.pc = hsP 215 ∧ (∀ i < r + 1, NodeAt t (BitVec.ofNat 64 (D + 32 * i)) ((authPath lv l lf).getD (j + i) 0)) ∧
      RegsPreserved [.x5, .x6, .x10, .x11, .x12, .x23] s t ∧ MemEqOutside [(D, D + 32 * (r + 1))] s t := by
  intro r
  induction r with
  | zero =>
    intro j D s hj hD8 hD hpc hh h23 h25 h6
    obtain ⟨n1, _, n3, _⟩ := path_node hl hlf hh (show j < _ by omega)
    obtain ⟨t, st, p, nd, _, _, r1, m1⟩ := b17_run hpc n3 hH8 hH hD8 (by omega) h23 h25 h6 n1
    rw [Nat.div_div_eq_div_mul, ← pow_succ, show j + 1 = htHeight l - shallow l lf by omega, Nat.add_div_left _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt (idx_lt hl hlf), if_pos rfl] at p
    refine ⟨t, st, p, fun i hi => ?_, r1, m1.mono fun a ha => ?_⟩
    · obtain rfl : i = 0 := by omega
      exact nd
    · rngat ha; omega
  | succ r ih =>
    intro j D s hj hD8 hD hpc hh h23 h25 h6
    obtain ⟨n1, _, n3, _⟩ := path_node hl hlf hh (show j < _ by omega)
    obtain ⟨_, _, _, n4⟩ := path_node hl hlf hh (show j + 1 < _ by omega)
    obtain ⟨t, st, p, nd, v23, v6, r1, m1⟩ := b17_run hpc n3 hH8 hH hD8 (by omega) h23 h25 h6 n1
    rw [Nat.div_div_eq_div_mul, ← pow_succ] at p v23
    have h2 : 2 ≤ 2 ^ (htHeight l - shallow l lf - (j + 1)) := by
      rw [show htHeight l - shallow l lf - (j + 1) = r + 1 by omega, pow_succ]; have := Nat.pow_pos (n := r) (show 0 < 2 by decide); omega
    have h3 := h2.trans (Nat.le_add_right _ (leafIdx l lf / 2 ^ (j + 1)))
    rw [← n4] at h3
    rw [if_neg (fun h => by rw [h] at h3; exact absurd h3 (by decide))] at p
    obtain ⟨t', st', p', nd', r2, m2⟩ := ih (j + 1) (D + 32) t (by omega) (by omega) (by omega) p (heap_frame (by omega) hh m1 (by rng; omega)) v23 ((r1 _ (by decide)).trans h25) v6
    refine ⟨t', (st.trans st').of_eq (by ring) (by ring), p', fun i hi => ?_, r1.trans r2 (fun _ h => h) (fun _ h => h), fun a ha => ?_⟩
    · rcases Nat.eq_zero_or_pos i with rfl | hi0
      · exact node_frame m2 nd (by omega) (by rng; omega)
      · have := nd' (i - 1) (by omega)
        rwa [show D + 32 + 32 * (i - 1) = D + 32 * i by omega, show j + 1 + (i - 1) = j + i by omega] at this
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
      rw [m2 a (by rng; omega), m1 a (by rng; omega)]

/-- The registers of a layer. -/
structure LR (t : MachineState) (F l H : Nat) (p : HTPos) : Prop where
  x2 : t.getReg .x2 = BitVec.ofNat 64 F
  x20 : t.getReg .x20 = BitVec.ofNat 64 l
  x21 : t.getReg .x21 = BitVec.ofNat 64 (htTree l p.nat)
  x22 : t.getReg .x22 = BitVec.ofNat 64 (p.leafAt l)
  x23 : t.getReg .x23 = BitVec.ofNat 64 (2 ^ (htHeight l - shallow l (p.leafAt l)) + leafIdx l (p.leafAt l))
  x24 : t.getReg .x24 = BitVec.ofNat 64 (shallow l (p.leafAt l))
  x25 : t.getReg .x25 = BitVec.ofNat 64 H
  x27 : t.getReg .x27 = BitVec.ofNat 64 (RODATA_LO + 128 * l)

/-- Registers that the layer may change while `LR` holds. -/
def pClob : List Reg := callerClob ++ [.x8, .x9, .x18, .x19, .x26]

theorem LR.keep {s t : MachineState} {F l H : Nat} {p : HTPos} (h : LR s F l H p) (hr : RegsPreserved pClob s t) : LR t F l H p :=
  ⟨(hr _ (by decide)).trans h.x2, (hr _ (by decide)).trans h.x20, (hr _ (by decide)).trans h.x21, (hr _ (by decide)).trans h.x22, (hr _ (by decide)).trans h.x23,
    (hr _ (by decide)).trans h.x24, (hr _ (by decide)).trans h.x25, (hr _ (by decide)).trans h.x27⟩

/-- The path of a layer in the signature memory. -/
def PathPost (gd : GoodDigest) (l lf : Nat) (lv : List (List Node)) (s t : MachineState) : Prop :=
  (∀ j < singleLen gd.pos l, NodeAt t (BitVec.ofNat 64 (mnodeA (singleOff gd.pos l + j))) ((authPath lv l lf).getD (1 + j) 0)) ∧
  (∀ j < htDbl l, NodeAt t (BitVec.ofNat 64 (mnodeA (dblOff l + j))) ((authPath lv l lf).getD (1 + singleLen gd.pos l + j) 0)) ∧
  RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x23] s t ∧
  MemEqOutside [(mnodeA (singleOff gd.pos l), mnodeA (singleOff gd.pos (l + 1))), (mnodeA (dblOff l), mnodeA (dblOff (l + 1)))] s t

theorem path_run {s : MachineState} {F l H : Nat} {gd : GoodDigest} {lv : List (List Node)} (hl : l < 4) (hH8 : H % 8 = 0) (hHlo : 0x50000 ≤ H) (hH : H ≤ 0x100000)
    (hpc : s.pc = hsP 183) (h : LR s F l H gd.pos) (mv : MetaV s (BitVec.ofNat 64 (RODATA_LO + 128 * l)) l) (hgd : DigestInMem s gd) (hh : HeapAt s (BitVec.ofNat 64 H) l lv) :
    ∃ t k, k ≤ 150 ∧ Steps signImage s k k t ∧ t.pc = hsP 215 ∧ PathPost gd l (gd.pos.leafAt l) lv s t := by
  obtain ⟨_, x20, _, _, x23, x24, x25, x27⟩ := h
  obtain ⟨hlf, hsh, hu, hus, hso, hso6, hsl, htot, hs1, hs3⟩ := pos_nums gd.pos hl
  obtain ⟨_, _, _, hd1, hd2, hd3⟩ := off_nums hl
  generalize gd.pos.leafAt l = lf at *
  have hdb : 7 ≤ htDbl l ∧ htDbl l ≤ 8 := by interval_cases l <;> decide
  obtain ⟨r, hr⟩ : ∃ r, htDbl l = r + 1 := ⟨htDbl l - 1, by omega⟩
  have hD8 : mnodeA (dblOff l) % 8 = 0 := by unfold mnodeA; omega
  have hP := (path_node hl hlf hh (show 0 < _ by omega)).2.2.1
  rw [pow_zero, Nat.div_one] at hP
  obtain ⟨t1, s1, p1, v6, v23, r1, m1⟩ := b14_run hpc hl (by omega) x20 x23 x27 mv
  have v23' : t1.getReg .x23 = BitVec.ofNat 64 ((2 ^ (htHeight l - shallow l lf) + leafIdx l lf) / 2 ^ 1) := v23
  have hh1 : HeapAt t1 (BitVec.ofNat 64 H) l lv := heap_frame (rs := []) (by omega) hh (fun a _ => m1 a) (by simp)
  have v25 : t1.getReg .x25 = BitVec.ofNat 64 H := (r1 _ (by decide)).trans x25
  have dbl : ∀ i, mnodeA (dblOff l + i) = mnodeA (dblOff l) + 32 * i := fun i => by unfold mnodeA; ring
  -- no single node
  have none_ : ∀ (u : MachineState) (k : Nat), k ≤ 5 → Steps signImage s k k u → u.pc = hsP 202 → RegsPreserved [] t1 u → (∀ a, u.getMem a = t1.getMem a) → singleLen gd.pos l = 0 →
      ∃ t k, k ≤ 150 ∧ Steps signImage s k k t ∧ t.pc = hsP 215 ∧ PathPost gd l lf lv s t := fun u k hk su pu ru mu h0 => by
    obtain ⟨t, st, p, nd, r2, m2⟩ := copy_run (lv := lv) hl hlf hH8 hHlo hH r 1 (mnodeA (dblOff l)) u (by omega) hD8 (by omega) pu
      (heap_frame (rs := []) (by omega) hh1 (fun a _ => mu a) (by simp)) ((ru _ (by decide)).trans v23') ((ru _ (by decide)).trans v25) ((ru _ (by decide)).trans v6)
    refine ⟨t, k + 13 * (r + 1), by omega, su.trans st, p, fun j hj => by omega, fun j hj => ?_, ?_, fun a ha => ?_⟩
    · rw [dbl, h0]; exact nd j (by omega)
    · exact ((r1.trans ru (c := [.x5, .x6, .x7, .x10, .x11, .x12, .x23]) (by decide) (by decide)).trans r2 (by decide) (by decide))
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
      rw [m2 a (by rng; omega), mu, m1]
  by_cases hodd : l % 2 = 1
  swap
  · rw [if_neg hodd] at p1
    exact none_ t1 4 (by decide) s1 p1 (RegsPreserved.refl _ _) (fun _ => rfl) (by rw [hsl, if_neg (fun h => hodd h.1)])
  rw [if_pos hodd] at p1
  obtain ⟨t2, s2, p2, r2, m2⟩ := b15_run p1 hsh ((r1 _ (by decide)).trans x24)
  by_cases hs0 : shallow l lf = 0
  swap
  · rw [if_neg hs0] at p2
    exact none_ t2 5 (by decide) (s1.trans s2) p2 r2 m2 (by rw [hsl, if_neg (fun h => hs0 h.2)])
  rw [if_pos hs0] at p2
  rw [if_pos ⟨hodd, hs0⟩] at hsl
  clear none_
  have hh2 : HeapAt t2 (BitVec.ofNat 64 H) l lv := heap_frame (rs := []) (by omega) hh1 (fun a _ => m2 a) (by simp)
  obtain ⟨n1, _, n3, _⟩ := path_node hl hlf hh2 (show 1 < _ by omega)
  have hsp : t2.getMem (ADDR_SINGLE + BitVec.ofNat 64 (8 * l)) = BitVec.ofNat 64 (mnodeA (singleOff gd.pos l)) := by
    rw [m2, m1]
    rcases (show l = 1 ∨ l = 3 by omega) with rfl | rfl
    · rw [hs1 rfl]; exact hgd.sing1
    · rw [hs3 rfl hs0]; exact hgd.sing3
  have hS : mnodeA (singleOff gd.pos l) % 8 = 0 ∧ mnodeA (singleOff gd.pos l) + 32 ≤ 0x3160 ∧ mnodeA (singleOff gd.pos (l + 1)) = mnodeA (singleOff gd.pos l) + 32 := by
    rw [hso, hsl]; unfold mnodeA; omega
  obtain ⟨t3, s3, p3, nd3, w23, r3, m3⟩ := b16_run p2 hl n3 hH8 hH hS.1 (by omega) (by rw [r2 _ (by decide), r1 _ (by decide), x20]) ((r2 _ (by decide)).trans v23') ((r2 _ (by decide)).trans v25) hsp n1
  rw [Nat.div_div_eq_div_mul, ← pow_succ] at w23
  obtain ⟨t, st, p, nd, r4, m4⟩ := copy_run (lv := lv) hl hlf hH8 hHlo hH r 2 (mnodeA (dblOff l)) t3 (by omega) hD8 (by omega) p3
    (heap_frame (by omega) hh2 m3 (by rng; omega)) w23 (by rw [r3 _ (by decide), r2 _ (by decide), v25]) (by rw [r3 _ (by decide), r2 _ (by decide), v6])
  refine ⟨t, _, ?_, ((s1.trans s2).trans s3).trans st, p, fun j hj => ?_, fun j hj => ?_, ?_, fun a ha => ?_⟩
  · omega
  · obtain rfl : j = 0 := by omega
    have := node_frame m4 nd3 (by omega) (by rng; omega)
    exact this
  · rw [dbl, hsl]; exact nd j (by omega)
  · exact (((r1.trans r2 (c := [.x5, .x6, .x7, .x10, .x11, .x12, .x23]) (by decide) (by decide)).trans r3 (c := [.x5, .x6, .x7, .x10, .x11, .x12, .x23]) (by decide) (by decide)).trans r4 (by decide) (by decide))
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
    rw [m4 a (by rng; omega), m3 a (by rng; omega), m2, m1]

end ShrincsGolfCandidate.S2795.Machine.HtS
