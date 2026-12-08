import ShrincsGolfCandidate.S2795.Machine.TreeAllLeaves
import ShrincsGolfCandidate.S2795.Machine.TreeAllLevels

/-! # Lane T2: all of `ht_tree` -/

namespace ShrincsGolfCandidate.S2795.Machine.TreeT

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000


/-- Numbers of the four trees. -/
theorem tree_nums {l : Nat} (hl : l < 4) : 9 ≤ htHeight l ∧ htHeight l ≤ 10 ∧ 2 ≤ htDeep l ∧ htDeep l ≤ htN l ∧ htDeep l ≤ 2 * 2 ^ (htHeight l - 1) ∧
    htDeep l / 2 + (htN l - htDeep l) = 2 ^ (htHeight l - 1) ∧ nGrps l ≤ 240 ∧ nGrps l * (4 * (htL l * (htW l - 1) + 6 + htLeafExtra l) + 5) ≤ 900000 := by
  rcases layer_cases hl with rfl | rfl | rfl | rfl <;> decide

theorem fst_getD (xs : List (Node × List Node)) (i : Nat) : (xs.map Prod.fst).getD i 0 = (xs.getD i (0, [])).1 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]; cases xs[i]? <;> rfl

theorem snd_getD (xs : List (Node × List Node)) (i : Nat) : (xs.map Prod.snd).getD i [] = (xs.getD i (0, [])).2 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]; cases xs[i]? <;> rfl

theorem tree_run {image : Image} {T : TreeEnt} (hT : TreeAt image T) {s : MachineState} {F l tree H M : Nat} {pr op : Word} {seed : BitVec 128} {pre : Option Pre}
    {opn : Option Nat} {ds : List Nat} (C : TreeCtx s F l tree H M pr op seed pre opn ds) (hpc : s.pc = T.ht_tree) (hsp : s.getReg .x2 = BitVec.ofNat 64 (F + 112))
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 l) (ha1 : s.getReg .x11 = BitVec.ofNat 64 tree) (ha2 : s.getReg .x12 = BitVec.ofNat 64 H)
    (ha3 : s.getReg .x13 = pr) (ha4 : s.getReg .x14 = op) (ha5 : s.getReg .x15 = BitVec.ofNat 64 M)
    (hfin : LeafFinOk T l := by first | exact Or.inl (by decide) | exact Or.inr ⟨rfl, rfl⟩)
    (hopv : opn = none ∨ T.ht_leaf2 = T.ht_leaf + 0x104#64 := by first | exact Or.inl rfl | exact Or.inr (by decide)) :
    SimRun image s (htTreeM seed l tree pre ds) 62000000 (fun t r c => Ret s t callerClob (treeW F l H opn) ∧ HeapAt t (BitVec.ofNat 64 H) l r.1 ∧
      (∀ lf, opn = some lf → ∀ c < htL l, NodeAt t (BitVec.ofNat 64 (slotA (1 + htChainOff l + c))) ((r.2.getD lf []).getD c 0)) ∧ Cost c 60000000 910000) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := tree_nums C.hl
  have hF := C.Flo; have hFh := C.Fhi; have hH := C.hH; have hF8 := C.F8
  have hmb : MEMORY_BYTES = 16777216 := rfl
  obtain ⟨t1, a1, p1, r1, m1, R1, S1⟩ := trP_spec hT s hpc hsp C.F8 (by omega) C.Fhi ha0 ha1 ha2 ha3 ha4 ha5
  have I1 : LeavesInv F l tree H M pr op opn s 0 [] t1 := ⟨R1, r1, fun b hb => m1 b (by
      simp only [treeW] at hb; rngs at hb ⊢; omega), S1, rfl, by simp, fun j hj => absurd hj (by omega), fun _ _ h => absurd h (by omega)⟩
  obtain ⟨n, hn⟩ : ∃ n, htHeight l - 1 = n := ⟨_, rfl⟩
  have hn1 : htHeight l = n + 1 := by omega
  rw [hn] at n5 n6
  have hp : 2 ^ n ≤ 512 := (Nat.pow_le_pow_right (by decide) (by omega : n ≤ 9)).trans (by decide)
  have hp2 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ, Nat.mul_comm]
  have hb1 : nGrps l * 216173 ≤ 240 * 216173 := Nat.mul_le_mul_right _ n7
  have hb2 : nGrps l * 208173 ≤ 240 * 208173 := Nat.mul_le_mul_right _ n7
  unfold htTreeM
  refine steps_run (m := nGrps l * 216173 + (7 + (n * 43000 + 13))) a1 ?_ (by omega)
  refine VfCommonHelpers.SimRun.bind_flat (leaves_run hT C t1 I1 p1 hfin hopv) ?_
  rintro t2 xs c2 ⟨p2, I2, hc2⟩ _
  obtain ⟨t3, a3, p3, r3, m3, y22, y24, y25⟩ := trT_spec hT t2 p2 I2.regs (C.still I2.mem).1 C.hl C.M8 C.Mhi
  have hlen := I2.len
  have k2 := I2.regs
  have R3 : TreeRegs t3 F l tree H M pr op 0 := ⟨(r3 _ (by decide)).trans k2.r2, (r3 _ (by decide)).trans k2.r8, (r3 _ (by decide)).trans k2.r9,
    (r3 _ (by decide)).trans k2.r18, (r3 _ (by decide)).trans k2.r19, (r3 _ (by decide)).trans k2.r20, (r3 _ (by decide)).trans k2.r21, y22⟩
  obtain ⟨nds, hnds⟩ : ∃ nds, xs.map Prod.fst = nds := ⟨_, rfl⟩
  have hnl : nds.length = htN l := by rw [← hnds, List.length_map, hlen]
  have hnt : ∀ x ∈ nds, x.toNat < CARRY_RADIX := by
    rw [← hnds]; intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact I2.lt y hy
  have hnd : ∀ i < htN l, NodeAt t3 (BitVec.ofNat 64 (H + 32 * leafSlot l i)) (nds.getD i 0) := fun i hi => by
    have h := I2.nodes i hi
    rw [← fst_getD, hnds] at h
    exact ⟨(m3 _).trans h.1, (m3 _).trans h.2.1, (m3 _).trans h.2.2⟩
  have hcl : (nds.take (htDeep l)).length = htDeep l := by rw [List.length_take]; omega
  have hsl : (nds.drop (htDeep l)).length = htN l - htDeep l := by rw [List.length_drop, hnl]
  have row0 : RowAt t3 H (2 * 2 ^ n) (nds.take (htDeep l)) := fun i hi => by
    rw [hcl] at hi
    have h := hnd i (by omega)
    rw [leafSlot, shallow, leafIdx, if_neg (by omega), if_neg (by omega), Nat.sub_zero, hn1, hp2] at h
    rwa [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi, ← List.getD_eq_getElem?_getD]
  have rowS : RowAt t3 H (2 ^ n + htDeep l / 2) (nds.drop (htDeep l)) := fun i hi => by
    rw [hsl] at hi
    have h := hnd (htDeep l + i) (by omega)
    rw [leafSlot, shallow, leafIdx, if_pos (by omega), if_pos (by omega), hn, Nat.add_sub_cancel_left, ← Nat.add_assoc] at h
    rwa [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD]
  have lev := levels_run hT (nds.drop (htDeep l)) C.hl (by omega) (by omega) (by omega) (fun x hx => hnt x (List.mem_of_mem_drop hx)) n 0 (nds.take (htDeep l)) t3
    (by omega) (by rw [p3, if_neg (by omega)]) R3 (by rw [hcl]; exact y24) (by rw [← hn]; exact y25) row0 (by omega) (by omega)
    (by rw [if_pos rfl, hcl, hsl]; exact n6) (fun _ => by rw [hcl]; exact rowS)
  rw [hcl] at lev
  simp only [hnds, hn]
  refine steps_run (m := n * 43000 + 13) a3 ?_ le_rfl
  have lev' := lev.map (fun up => (nds.take (htDeep l) :: up, xs.map Prod.snd))
  rw [map_eq_bind_pure_comp] at lev'
  refine (SimRun.then_steps_var (M := 13) lev' ?_).conseq le_rfl (fun _ _ _ h _ => h)
  rintro t4 r c4 ⟨up, ⟨p4, r4, m4, q4, hc4⟩, rfl⟩ _
  obtain ⟨t5, a5, p5, r5, m5, z2, zs⟩ := trX_spec hT t4 p4 ((r4 _ (by decide)).trans R3.r2) C.F8 C.Fhi
  -- memory since the end of the leaf loop
  have M5 : MemEqOutside [(0x1000, 0x1060), (H + 64, H + 32 * (2 ^ n + htDeep l / 2))] t2 t5 := fun b hb => by rw [m5, m4 b hb, m3]
  have sv : ∀ p ∈ treeSave, t5.getReg p.1 = s.getReg p.1 := fun p hp => by
    have h104 : p.2 ≤ 80 := by revert p; decide
    rw [zs p hp, m4 _ (by rngs; natw; omega), m3]
    exact I2.saved p hp
  refine ⟨13, 13, t5, le_rfl, a5, ⟨⟨?_, fun r hr => ?_, fun b hb => ?_⟩, ⟨hcl, fun k hk1 hk2 => ?_, fun k hk => ?_, fun k hk i hi => ?_⟩, fun lf hlf c hc => ?_, ?_⟩⟩
  · rw [p5, sv (.x1, 0) (by decide)]
  · by_cases h2 : r = .x2
    · rw [h2, z2, hsp]
    by_cases hs : r ∈ treeSave.map Prod.fst
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
      exact sv p hp
    · have h1 : ∀ r ∈ treeAll, r ∈ callerClob ∨ r = .x2 ∨ r ∈ treeSave.map Prod.fst := by decide
      have h3 : ∀ r ∈ lvlClob, r ∈ treeAll := by decide
      have h4 : ∀ r ∈ [Reg.x5, .x22, .x24, .x25], r ∈ treeAll := by decide
      have hA : r ∉ treeAll := fun h => (h1 r h).elim hr (fun h => h.elim h2 hs)
      rw [r5 r (by simp only [List.mem_cons, not_or]; exact ⟨h2, hs⟩), r4 r (fun h => hA (h3 r h)), r3 r (fun h => hA (h4 r h)), I2.keep r hA]
  · have hb' := hb
    simp only [treeW, hn1, hp2] at hb'; rngs at hb'
    rw [M5 b (by rngs; omega), I2.mem b hb]
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [hn1, Nat.add_sub_add_right]
    exact (q4 j (by omega)).1
  · cases k with
    | zero => exact fun x hx => hnt x (List.mem_of_mem_take hx)
    | succ j => exact (q4 j (by omega)).2.2
  · have row5 : ∀ {P ys}, RowAt t4 H P ys → RowAt t5 H P ys := fun h i hi => by
      obtain ⟨g1, g2, g3⟩ := h i hi; exact ⟨(m5 _).trans g1, (m5 _).trans g2, (m5 _).trans g3⟩
    rw [← BitVec.ofNat_add]
    cases k with
    | zero =>
      have h := row5 (row0.keep m4 (by omega) (by rngs; omega))
      rw [Nat.sub_zero, hn1, hp2]
      exact h i hi
    | succ j =>
      rw [hn1, Nat.add_sub_add_right]
      exact row5 (q4 j (by omega)).2.1 i hi
  · have hso : htChainOff l + htL l ≤ 132 := by rcases layer_cases C.hl with h | h | h | h <;> rw [h] <;> decide
    have hsA : slotA (1 + htChainOff l + c) = 0x2000 + 32 * (1 + htChainOff l + c) := rfl
    have h := I2.opened lf hlf (C.hopn lf hlf).1 c hc
    dsimp only
    rw [snd_getD]
    refine h.of_memEqOutside M5 ?_ ?_ ?_ <;> rw [hsA] <;> rngs <;> natw <;> omega
  · refine cost_mono (cost_add (cost_steps _ _) (cost_add hc2 (cost_add (cost_steps _ _) (cost_add hc4 (cost_steps _ _))))) ?_ ?_ <;> omega

end ShrincsGolfCandidate.S2795.Machine.TreeT
