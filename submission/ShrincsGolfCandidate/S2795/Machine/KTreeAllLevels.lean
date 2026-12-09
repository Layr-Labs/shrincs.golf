import ShrincsGolfCandidate.S2795.Machine.KTreeAllFrame
import ShrincsGolfCandidate.S2795.Machine.KTreeLeafRun

/-! Copy for the key generator (tools/s2795/kgk.py) of: Lane T2: the levels above the leaves -/

namespace ShrincsGolfCandidate.S2795.Machine.TreeK

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs ShrincsGolfCandidate.S2795.Machine.RepSpecs

set_option maxRecDepth 8000


def lvlClob : List Reg := callerClob ++ [.x22, .x23, .x24, .x25]

theorem extra_eq {l k : Nat} (hl : l < 4) (hk : k + 2 ≤ htHeight l) : htNodeExtra l k = if k < l % 2 then 0 else 1 := by
  rcases layer_cases hl with rfl | rfl | rfl | rfl <;> simp only [htHeight] at hk <;> (have hk' : k < 9 := by omega) <;> interval_cases k <;> first | rfl | omega

/-- Before parent `j` of one level: `t0` is the state at the start of the level. -/
structure NodeInv (T : TreeEnt) (F l tree H M : Nat) (pr op : Word) (k P n : Nat) (t0 : MachineState) (j : Nat) (ps : List Node) (t : MachineState) : Prop where
  pc : t.pc = T.ht_tree + if j < n then 0x134#64 else 0x1b0#64
  regs : TreeRegs t F l tree H M pr op k
  r23 : t.getReg .x23 = BitVec.ofNat 64 j
  r24 : t.getReg .x24 = BitVec.ofNat 64 n
  r25 : t.getReg .x25 = BitVec.ofNat 64 P
  keep : RegsPreserved lvlClob t0 t
  len : ps.length = j
  lt : ∀ x ∈ ps, x.toNat < CARRY_RADIX
  mem : MemEqOutside [(0x1000, 0x1060), (H + 32 * P, H + 32 * (P + n))] t0 t
  nodes : ∀ i < j, NodeAt t (BitVec.ofNat 64 (H + 32 * (P + i))) (ps.getD i 0)

/-- The nodes `xs` lie in the heap from slot `P` on. -/
def RowAt (t : MachineState) (H P : Nat) (xs : List Node) : Prop := ∀ i < xs.length, NodeAt t (BitVec.ofNat 64 (H + 32 * (P + i))) (xs.getD i 0)

theorem RowAt.keep {s t : MachineState} {H P : Nat} {xs : List Node} (h : RowAt s H P xs) {rs : List (Nat × Nat)} (hm : MemEqOutside rs s t)
    (hH : H + 32 * (P + xs.length) < 2 ^ 64) (ho : ∀ rng ∈ rs, H + 32 * (P + xs.length) ≤ rng.1 ∨ rng.2 ≤ H + 32 * P) : RowAt t H P xs := fun i hi => by
  refine (h i hi).of_memEqOutside hm ?_ ?_ ?_ <;> intro rng hr <;> have := ho rng hr <;> natw <;> omega

/-- The call after `hash_merge_m`: `rep_nodem` or `hout_nodem`. -/
theorem pick_spec {image : Image} {T : TreeEnt} (hT : TreeAtK image T) {F l tree H M : Nat} {pr op : Word} {k : Nat} (hl : l < 4) (hk : k + 2 ≤ htHeight l) (hk' : k < 16)
    (s : MachineState) (hpc : s.pc = T.ht_tree + 0x17c#64) (h : TreeRegs s F l tree H M pr op k) :
    ∃ u, Steps image s 3 3 u ∧ u.pc = (if htNodeExtra l k = 1 then T.core + CORE_rep_nodem else T.core + CORE_hout_nodem) ∧
      u.getReg .x1 &&& ~~~1#64 = T.ht_tree + (if htNodeExtra l k = 1 then 0x188#64 else 0x190#64) ∧ RegsPreserved [.x1, .x5, .x6, .x13] s u ∧ ∀ a, u.getMem a = s.getMem a := by
  obtain ⟨t, a1, p1, r1, m1⟩ := trW_spec hT s hpc h hk' hl
  rw [extra_eq hl hk]
  by_cases c : k < l % 2
  · rw [if_pos c] at p1
    obtain ⟨u, a2, p2, ra, r2, m2⟩ := call_step hT.ht_tree_c5 t p1
    simp only [c, if_true, show ¬ (0 = 1) by decide, if_false]
    exact ⟨u, a1.trans a2, p2, by rw [ra, BitVec.add_assoc]; rfl, r1.trans r2 (by decide) (by decide), fun a => (m2 a).trans (m1 a)⟩
  · rw [if_neg c] at p1
    obtain ⟨u, a2, p2, ra, r2, m2⟩ := call_step hT.ht_tree_c4 t p1
    simp only [c, if_true, if_false]
    exact ⟨u, a1.trans a2, p2, by rw [ra, BitVec.add_assoc]; rfl, r1.trans r2 (by decide) (by decide), fun a => (m2 a).trans (m1 a)⟩

theorem node_step {image : Image} {T : TreeEnt} (hT : TreeAtK image T) {F l tree H M : Nat} {pr op : Word} {k P n : Nat} (t0 : MachineState) (cur : List Node)
    (hl : l < 4) (hk : k + 2 ≤ htHeight l) (hn : 2 * n ≤ cur.length) (hP : n ≤ P) (hP' : P + n ≤ 1024) (hH8 : H % 8 = 0) (hHlo : 0x10000 ≤ H) (hH : H + 0x10000 ≤ 0x200000)
    (hcur : RowAt t0 H (2 * P) cur) (j : Nat) (ps : List Node) (t : MachineState) (hj : j < n) (I : NodeInv T F l tree H M pr op k P n t0 j ps t) :
    SimRun image t (do
        let ans ← htNodeHashM l tree j k (cur.getD (2 * j) 0) (cur.getD (2 * j + 1) 0)
        pure (merkleNodeOf (htNodeExtra l k) ans)) 83 (fun u a c =>
      NodeInv T F l tree H M pr op k P n t0 (j + 1) (ps ++ [a]) u ∧ Cost c 100 2) := by
  have hk' : k < 16 := by have : htHeight l ≤ 10 := by rcases layer_cases hl with rfl | rfl | rfl | rfl <;> decide
                          omega
  have hch : ∀ i < 2 * n, NodeAt t (BitVec.ofNat 64 (H + 32 * (2 * P + i))) (cur.getD i 0) := fun i hi => by
    refine (hcur i (by omega)).of_memEqOutside I.mem ?_ ?_ ?_ <;>
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] <;> natw <;> omega
  generalize hca : cur.getD (2 * j) 0 = ca
  generalize hcb : cur.getD (2 * j + 1) 0 = cb
  obtain ⟨t1, a1, p1, r1, m1, x10, x11, na, nb⟩ := trV_spec hT t (by rw [I.pc, if_pos hj]) I.regs hl hk' (by omega) (by omega) hH8 hH I.r23 I.r25
    (hch (2 * j) (by omega)) (hch (2 * j + 1) (by omega))
  rw [hca] at na
  rw [hcb] at nb
  obtain ⟨t2, a2, p2, ra2, r2, m2⟩ := call_step hT.ht_tree_c3 t1 p1
  have k2 : ∀ r ≠ Reg.x1, t2.getReg r = t1.getReg r := fun r hr => r2 r (by simpa using hr)
  have merge := hashMergeM_spec_buf hT.core.hash_merge_m t2 p2 KIND_H_HT l tree j k ca cb ((k2 _ (by decide)).trans x10) ((k2 _ (by decide)).trans x11)
    ((k2 _ (by decide)).trans na.1) ((k2 _ (by decide)).trans na.2.1) ((k2 _ (by decide)).trans na.2.2)
    ((k2 _ (by decide)).trans nb.1) ((k2 _ (by decide)).trans nb.2.1) ((k2 _ (by decide)).trans nb.2.2)
  rw [htNodeHashM_second, bind_assoc]
  refine steps_run (m := 20 + (36 + 9)) (a1.trans a2) ?_ (by decide)
  refine VfCommonHelpers.SimRun.bind_flat merge ?_
  rintro t3 x c3 ⟨p3, h0, h8, h16, h24, r3, m3, y10, y12, b0, b8, rfl⟩ _
  rw [ra2, BitVec.add_assoc] at p3
  have R3 : RegsPreserved callerClob t t3 := (r1.trans r2 (by decide) (by decide)).trans r3 (fun _ h => h) (by decide)
  have kR : ∀ r ∈ [Reg.x2, .x8, .x9, .x18, .x19, .x20, .x22], r ∉ callerClob := by decide
  obtain ⟨t4, a4, p4, ra4, r4, m4⟩ := pick_spec hT hl hk hk' t3 p3 (I.regs.keep R3 kR)
  have tail := bufTail_spec (repAt_of_core hT.core) hT.core.hout_nodem (htNodeExtra l k) (htNodeExtra_cases l k) t3 t4 3 a4 p4 ADDR_HBUF (Or.inl rfl) r4 m4
    KIND_H_HT l tree j k _ (by decide) x y10 y12 b0 b8 h0 h8 h16 h24
  have he := htNodeExtra_cases l k
  have tail' := (tail.conseq (m₂ := 36) (by omega) (fun _ _ _ h _ => h)).map (fun ans => merkleNodeOf (htNodeExtra l k) ans)
  rw [map_eq_bind_pure_comp] at tail'
  refine (SimRun.then_steps_var (M := 9) tail' ?_).conseq le_rfl (fun _ _ _ h _ => h)
  rintro t5 nd c5 ⟨ans, ⟨p5, v0, v1, v2, _, r5, m5, rfl⟩, rfl⟩ _
  -- jump over `hout_nodem`
  obtain ⟨t6, kk, hkk, a6, p6, r6, m6⟩ : ∃ t6 kk, kk ≤ 1 ∧ Steps image t5 kk kk t6 ∧ t6.pc = T.ht_tree + 0x190#64 ∧ RegsPreserved [] t5 t6 ∧ ∀ a, t6.getMem a = t5.getMem a := by
    rw [ra4] at p5
    by_cases c : htNodeExtra l k = 1
    · rw [if_pos c] at p5
      obtain ⟨t6, h1, h2, h3, h4⟩ := trJ_spec hT t5 p5
      exact ⟨t6, 1, le_rfl, h1, h2, h3, h4⟩
    · rw [if_neg c] at p5
      exact ⟨t5, 0, by decide, Steps.refl _, p5, RegsPreserved.refl _ _, fun _ => rfl⟩
  have R6 : RegsPreserved callerClob t t6 := (R3.trans r5 (fun _ h => h) (by decide)).trans r6 (fun _ h => h) (by decide)
  have M6 : MemEqOutside [(0x1000, 0x1060)] t t6 := fun a ha => by
    rw [m6, m5 a (repRange_hbuf ha), m3 a ha, m2, m1]
  obtain ⟨t7, a7, p7, r7, m7, z23, g0, g8, g16⟩ := trY_spec hT t6 p6 (I.regs.keep R6 kR) (P := P) (j := j) (n := n) (by omega) (by omega) hH8 hH
    ((R6 _ (by decide)).trans I.r23) ((R6 _ (by decide)).trans I.r24) ((R6 _ (by decide)).trans I.r25)
  have R7 : RegsPreserved (.x23 :: callerClob) t t7 := R6.trans r7 (by decide) (by decide)
  have M7 : MemEqOutside [(0x1000, 0x1060), (H + 32 * (P + j), H + 32 * (P + j) + 32)] t t7 := fun a ha => by
    rw [m7 a (by intro r hr; exact ha r (by simp_all)), M6 a (by intro r hr; exact ha r (by simp_all))]
  have hlen := I.len
  refine ⟨kk + 8, kk + 8, t7, by omega, a6.trans a7, ⟨p7, I.regs.keep R7 (by decide), z23, (R7 _ (by decide)).trans I.r24, (R7 _ (by decide)).trans I.r25,
    I.keep.trans R7 (fun _ h => h) (by decide), by simp [hlen], ?_, fun a ha => ?_, fun i hi => ?_⟩, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact I.lt x h
    · rw [List.mem_singleton.mp h]; exact merkle_lt _ _
  · have ha' := ha
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha'
    rw [M7 a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega), I.mem a ha]
  · rw [getD_snoc _ _ _ _ (by omega), hlen]
    split_ifs with h
    · refine (I.nodes i h).of_memEqOutside M7 ?_ ?_ ?_ <;>
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] <;> natw <;> omega
    · obtain rfl : i = j := by omega
      exact ⟨g0.trans ((r6 _ (by decide)).trans v0), g8.trans ((r6 _ (by decide)).trans v1), g16.trans ((r6 _ (by decide)).trans v2)⟩
  · unfold Cost ExecCost.add
    simp only [ORACLE_QUERY_RISCV_CYCLES, trVSym.res]
    rcases he with e | e <;> rw [e] <;> omega

theorem RowAt.append {t : MachineState} {H P : Nat} {xs ys : List Node} (h1 : RowAt t H P xs) (h2 : RowAt t H (P + xs.length) ys) : RowAt t H P (xs ++ ys) := by
  intro i hi
  rw [List.length_append] at hi
  by_cases h : i < xs.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h, ← List.getD_eq_getElem?_getD]; exact h1 i h
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), ← List.getD_eq_getElem?_getD]
    have := h2 (i - xs.length) (by omega)
    rwa [show P + xs.length + (i - xs.length) = P + i by omega] at this

/-- All levels from height `k`: `n` more, then the exit. Shallow leaves `sh` already lie behind the parents of height 1. -/
theorem levels_run {image : Image} {T : TreeEnt} (hT : TreeAtK image T) {F l tree H M : Nat} {pr op : Word} (sh : List Node) (hl : l < 4)
    (hH8 : H % 8 = 0) (hHlo : 0x10000 ≤ H) (hH : H + 0x10000 ≤ 0x200000) (hsl : ∀ x ∈ sh, x.toNat < CARRY_RADIX) :
    ∀ n k cur t, k + n + 1 = htHeight l → t.pc = T.ht_tree + (if n = 0 then 0x1c4#64 else 0x130#64) → TreeRegs t F l tree H M pr op k →
      t.getReg .x24 = BitVec.ofNat 64 (cur.length / 2) → t.getReg .x25 = BitVec.ofNat 64 (2 ^ n) → RowAt t H (2 * 2 ^ n) cur →
      2 ≤ cur.length → cur.length ≤ 2 * 2 ^ n → (cur.length / 2 + (if k = 0 then sh.length else 0) = 2 ^ n) →
      (k = 0 → RowAt t H (2 ^ n + cur.length / 2) sh) →
      SimRun image t (htLevelsM l tree sh n k cur) (n * 43000) (fun u up c =>
        u.pc = T.ht_tree + 0x1c4#64 ∧ RegsPreserved lvlClob t u ∧ MemEqOutside [(0x1000, 0x1060), (H + 64, H + 32 * (2 ^ n + cur.length / 2))] t u ∧
        (∀ j < n, (up.getD j []).length = 2 ^ (n - j) ∧ RowAt u H (2 ^ (n - j)) (up.getD j []) ∧ ∀ x ∈ up.getD j [], x.toNat < CARRY_RADIX) ∧
        Cost c (n * 52000) (n * 1024)) := by
  intro n
  induction n with
  | zero =>
    intro k cur t hk hpc _ _ _ _ _ _ _ _
    refine (SimRun.of_steps_val [] (Steps.refl t)).conseq (by omega) ?_
    rintro u up c ⟨rfl, rfl, rfl⟩ _
    exact ⟨hpc, RegsPreserved.refl _ _, MemEqOutside.refl _ _, fun j hj => absurd hj (by omega), by simp [Cost]⟩
  | succ n ih =>
    intro k cur t hk hpc hR h24 h25 hcur hc2 hcl hcs hsh
    have hhb : htHeight l ≤ 10 := by rcases layer_cases hl with rfl | rfl | rfl | rfl <;> decide
    have hp1 : 2 ^ n ≤ 256 := (Nat.pow_le_pow_right (by decide) (by omega : n ≤ 8)).trans (by decide)
    have hp0 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hp2 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ, Nat.mul_comm]
    obtain ⟨cnt, hcnt⟩ : ∃ cnt, cur.length / 2 = cnt := ⟨_, rfl⟩
    rw [hcnt] at h24 hcs hsh ⊢
    have hcP : cnt ≤ 2 ^ (n + 1) := by omega
    obtain ⟨t0, a0, p0, r0, m0, x23⟩ := trU_spec hT t (by rw [hpc, if_neg (by omega)])
    have I0 : NodeInv T F l tree H M pr op k (2 ^ (n + 1)) cnt t0 0 [] t0 :=
      ⟨by rw [p0, if_pos (by omega)], hR.keep r0 (by decide), x23, (r0 _ (by decide)).trans h24, (r0 _ (by decide)).trans h25, RegsPreserved.refl _ _, rfl,
        by simp, MemEqOutside.refl _ _, fun i hi => absurd hi (by omega)⟩
    have loop := seqM_run (node_step hT t0 cur hl (by omega) (by omega) hcP (by omega) hH8 hHlo hH (fun i hi => by
      obtain ⟨g1, g2, g3⟩ := hcur i hi; exact ⟨(m0 _).trans g1, (m0 _).trans g2, (m0 _).trans g3⟩)) cnt 0 [] t0 (by omega) I0
    rw [htLevelsM, hcnt]
    have hb1 : cnt * 83 ≤ 512 * 83 := Nat.mul_le_mul_right _ (by omega)
    refine steps_run (m := cnt * 83 + (5 + n * 43000)) a0 ?_ (by rw [Nat.succ_mul]; omega)
    refine VfCommonHelpers.SimRun.bind_flat loop ?_
    rintro t1 ps c1 ⟨I, hc1⟩ _
    rw [List.nil_append] at I
    obtain ⟨t2, a2, p2, r2, m2, y22, y24, y25⟩ := trZ_spec hT t1 (by rw [I.pc, if_neg (by omega)]) I.regs (by omega) I.r25
    rw [hp2, Nat.mul_div_cancel_left _ (by decide)] at p2 y24 y25
    simp only [show (2 ^ n = 1) = (n = 0) by simp] at p2
    -- memory since the start of the level
    have M2 : MemEqOutside [(0x1000, 0x1060), (H + 32 * 2 ^ (n + 1), H + 32 * (2 ^ (n + 1) + cnt))] t t2 := fun a ha => by rw [m2, I.mem a ha, m0]
    have hlen := I.len
    have row1 : RowAt t2 H (2 ^ (n + 1)) ps := fun i hi => by
      obtain ⟨g1, g2, g3⟩ := I.nodes i (by omega); exact ⟨(m2 _).trans g1, (m2 _).trans g2, (m2 _).trans g3⟩
    obtain ⟨nxt, hnxt⟩ : ∃ nxt, (if k = 0 then ps ++ sh else ps) = nxt := ⟨_, rfl⟩
    have hnl : nxt.length = 2 ^ (n + 1) := by
      rw [← hnxt]; split_ifs at hcs ⊢
      · rw [List.length_append, hlen, hcs]
      · omega
    have hnr : RowAt t2 H (2 ^ (n + 1)) nxt := by
      rw [← hnxt]; split_ifs with c
      · refine row1.append ?_
        rw [hlen]
        rw [if_pos c] at hcs
        refine (hsh c).keep M2 (by omega) ?_
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        omega
      · exact row1
    have hnt : ∀ x ∈ nxt, x.toNat < CARRY_RADIX := by
      rw [← hnxt]; split_ifs
      · intro x hx
        rcases List.mem_append.mp hx with h | h
        exacts [I.lt x h, hsl x h]
      · exact I.lt
    have rec1 := ih (k + 1) nxt t2 (by omega) p2
      (by
        exact ⟨(r2 _ (by decide)).trans I.regs.r2, (r2 _ (by decide)).trans I.regs.r8, (r2 _ (by decide)).trans I.regs.r9, (r2 _ (by decide)).trans I.regs.r18,
          (r2 _ (by decide)).trans I.regs.r19, (r2 _ (by decide)).trans I.regs.r20, y22⟩)
      (by rw [hnl, hp2, Nat.mul_div_cancel_left _ (by decide)]; exact y24) y25 (by rw [← hp2]; exact hnr) (by omega) (by omega)
      (by rw [if_neg (by omega)]; omega) (fun h => absurd h (by omega))
    rw [hnl, hp2, Nat.mul_div_cancel_left _ (by decide)] at rec1
    simp only [hnxt]
    refine steps_run (m := n * 43000) a2 ?_ le_rfl
    have rec2 := rec1.map (fun up => nxt :: up)
    rw [map_eq_bind_pure_comp] at rec2
    refine rec2.conseq le_rfl ?_
    rintro u up' c2 ⟨up, ⟨q1, q2, q3, q4, q5⟩, rfl⟩ _
    refine ⟨q1, ((r0.trans I.keep (c := lvlClob) (by decide) (fun _ h => h)).trans r2 (fun _ h => h) (by decide)).trans q2 (fun _ h => h) (fun _ h => h), fun a ha => ?_, ?_, ?_⟩
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
      rw [q3 a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega),
        M2 a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)]
    · intro j hj
      cases j with
      | zero =>
        refine ⟨hnl, ?_, hnt⟩
        refine hnr.keep q3 (by omega) ?_
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        omega
      | succ j =>
        have := q4 j (by omega)
        rw [show n + 1 - (j + 1) = n - j by omega]
        exact this
    · have hb2 : cnt * 100 ≤ 512 * 100 := Nat.mul_le_mul_right _ (by omega)
      have hb3 : cnt * 2 ≤ 512 * 2 := Nat.mul_le_mul_right _ (by omega)
      refine cost_mono (cost_add (cost_steps _ _) (cost_add hc1 (cost_add (cost_steps _ _) q5))) ?_ ?_ <;> omega

end ShrincsGolfCandidate.S2795.Machine.TreeK
