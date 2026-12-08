import ShrincsGolfCandidate.S2795.Machine.FtsOwnerCalls

/-! # `bgs_build_owner`: leaves of rounds 0 to 13 -/

namespace ShrincsGolfCandidate.S2795.Machine.FtsOwn

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

variable {s t : MachineState}

bbo_block glA 115 15
bbo_block glB 130 2
bbo_block glC 132 9

/-- Load a pair of tops and call `hash_merge_m`. -/
theorem glA_run {r w bc x src : Nat} {a b : Node} (hpc : s.pc = pcO 115) (hr : r < 16) (hx : x < 16) (h8 : s.getReg .x8 = BitVec.ofNat 64 r)
    (h18 : s.getReg .x18 = BitVec.ofNat 64 src) (h20 : s.getReg .x20 = BitVec.ofNat 64 w) (h23 : s.getReg .x23 = BitVec.ofNat 64 bc)
    (h24 : s.getReg .x24 = BitVec.ofNat 64 x) (hs8 : src % 8 = 0) (hs : src + 64 * (bc + x) + 64 ≤ 0x1000000)
    (ha : Nd s (src + 64 * (bc + x)) a) (hb : Nd s (src + 64 * (bc + x) + 32) b) :
    ∃ t, Steps signImage s 15 15 t ∧ t.pc = SG_PC_hash_merge_m ∧ t.getReg .x1 = pcO 130 ∧ t.getReg .x10 = packHdr0 0 KIND_BGS_LEAF r x 0 0 0 ∧
      t.getReg .x11 = BitVec.ofNat 64 w ∧ NodeRegs t .x12 .x13 .x14 a ∧ NodeRegs t .x15 .x16 .x17 b ∧ Fr callerClob [] s t := by
  refine ⟨glA.res.toState s, blk glA (by decide) hpc ?_, rfl, rfl, ?_, ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, frR rfl rfl _⟩
  · ev [glA.res, h18, h23, h24, shl_nat, bv_ofNat_add]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact av8 (by omega) (by omega)
  · ev [glA.res, h8, h24]; exact hdr0' (k := 4) (j := x) (by decide) hr (by omega)
  · ev [glA.res, h20]
  · ev [glA.res, h18, h23, h24, shl_nat, bv_ofNat_add]; exact ha.w0 (by omega)
  · ev [glA.res, h18, h23, h24, shl_nat, bv_ofNat_add]; exact ha.w1 (by omega)
  · ev [glA.res, h18, h23, h24, shl_nat, bv_ofNat_add]; exact ha.w2 (by omega)
  · ev [glA.res, h18, h23, h24, shl_nat, bv_ofNat_add]; exact hb.w0 (by omega)
  · ev [glA.res, h18, h23, h24, shl_nat, bv_ofNat_add]; exact hb.w1 (by omega)
  · ev [glA.res, h18, h23, h24, shl_nat, bv_ofNat_add]; exact hb.w2 (by omega)

/-- Store the leaf and close the loop. -/
theorem glC_run {x n : Nat} {nd : Node} (hpc : s.pc = pcO 132) (hx : x < 16) (hn : n ≤ 16) (h : NodeRegs s .x10 .x11 .x12 nd)
    (h24 : s.getReg .x24 = BitVec.ofNat 64 x) (h25 : s.getReg .x25 = BitVec.ofNat 64 n) :
    ∃ t, Steps signImage s 9 9 t ∧ t.pc = (if x + 1 < n then pcO 115 else pcO 141) ∧ t.getReg .x24 = BitVec.ofNat 64 (x + 1) ∧
      Nd t (0x5c200 + 32 * x) nd ∧ Fr (.x24 :: callerClob) [(0x5c200 + 32 * x, 0x5c200 + 32 * x + 24)] s t := by
  have hm := store3 (s := s) (t := glC.res.toState s) (a := 0x5c200 + 32 * x) (nd := nd) (fun _ => rfl) (by omega)
    (by ev [h24, shl_nat, bv_ofNat_add]; congr 1; omega) (by ev [h24, shl_nat, bv_ofNat_add]; congr 1; omega)
    (by ev [h24, shl_nat, bv_ofNat_add]; congr 1; omega) h.1 h.2.1 h.2.2
  refine ⟨glC.res.toState s, blk glC (by decide) hpc ?_, ?_, ?_, hm.1, SymState.regsPreserved rfl s _, hm.2⟩
  · ev [glC.res, h24, shl_nat, bv_ofNat_add]
    refine ⟨?_, ?_, ?_⟩ <;> exact av8 (by omega) (by omega)
  · ev [glC.res, h24, h25, bv_ofNat_add, ult_nat (show x + 1 < 2 ^ 64 by omega) (show n < 2 ^ 64 by omega), decide_eq_true_eq]
  · ev [glC.res, h24, bv_ofNat_add]

abbrev curR : Nat × Nat := (0x5c200, 0x5c400)

theorem gl_loop {r ow L pos src bc : Nat} {tops : List (Node × Node)} (hpc : s.pc = pcO 115) (hr : r < 14) (hL : L ≤ 4)
    (h8 : s.getReg .x8 = BitVec.ofNat 64 r) (h18 : s.getReg .x18 = BitVec.ofNat 64 src) (h20 : s.getReg .x20 = BitVec.ofNat 64 (bgsWord1 pos 0 ow))
    (h23 : s.getReg .x23 = BitVec.ofNat 64 bc) (h24 : s.getReg .x24 = BitVec.ofNat 64 0) (h25 : s.getReg .x25 = BitVec.ofNat 64 (2 ^ L))
    (hs8 : src % 8 = 0) (hs : src + 64 * (bc + 16) ≤ 0x1000000) (hlo : 0x5c400 ≤ src) (hch : ∀ x < 2 ^ L, child r ow x = bc + x)
    (ht : ∀ x < 2 ^ L, Nd s (src + 64 * (bc + x)) (tops.getD (bc + x) 0).1 ∧ Nd s (src + 64 * (bc + x) + 32) (tops.getD (bc + x) 0).2) :
    Run s (seqM (fun x => do
        let t := tops.getD (child r ow x) 0
        let ans ← hQuery (wireBgsMerge pos r ow x t.1 t.2)
        pure (chainNodeOf ans, (0 : Node))) (2 ^ L) 0) (2 ^ L * 62) (2 ^ L * 1)
      fun t as => as.length = 2 ^ L ∧ t.pc = pcO 141 ∧ Fr (.x24 :: callerClob) [hbR, curR] s t ∧ Arr t 0x5c200 (2 ^ L) fun j => (as.getD j 0).1 := by
  have hL16 : 2 ^ L ≤ 16 := Nat.pow_le_pow_right (by decide) hL
  have h1L : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  refine (Run.seq (fun i as u => u.pc = (if i < 2 ^ L then pcO 115 else pcO 141) ∧ u.getReg .x24 = BitVec.ofNat 64 i ∧
    Fr (.x24 :: callerClob) [hbR, curR] s u ∧ Arr u 0x5c200 i fun j => (as.getD j 0).1) ?_ ?_).mono le_rfl le_rfl ?_
  · rintro i as u hi hl ⟨hupc, hu24, hf, harr⟩
    rw [if_pos hi] at hupc
    have hm : MemEqOutside [hbR, curR] s u := hf.2
    have hfr : ∀ a, 0x5c400 ≤ a → ∀ r ∈ [hbR, curR], a + 24 ≤ r.1 ∨ r.2 ≤ a := by
      intro a ha r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> right <;> simp only <;> omega
    obtain ⟨t1, s1, p1, ra1, a1, b1, c1, d1, f1⟩ := glA_run hupc (by omega) (by omega) ((hf.1 _ (by decide)).trans h8) ((hf.1 _ (by decide)).trans h18)
      ((hf.1 _ (by decide)).trans h20) ((hf.1 _ (by decide)).trans h23) hu24 hs8 (by omega)
      ((ht i hi).1.frame hm (by omega) (hfr _ (by omega))) ((ht i hi).2.frame hm (by omega) (hfr _ (by omega)))
    simp only [hch i hi]
    refine (Run.steps s1 le_rfl (Run.bind (mergeCall p1 (R := pcO 130) (by rw [ra1]; decide) _ _ _ _ _ _ _ a1 b1 c1 d1) (K' := 1 + 1 + 15 + 9) (B' := 0)
      fun t2 x h2 => ?_)).mono (by omega) le_rfl fun _ _ h => h
    obtain ⟨p2, o2, f2⟩ := h2
    have s3 := blk glB (by decide) p2 trivial
    have f3 : Fr callerClob [] t2 (glB.res.toState t2) := frR rfl rfl _
    obtain ⟨t4, s4, p4, n4, f4⟩ := c1Call (s := glB.res.toState t2) (R := pcO 132) (x := x) rfl (by ev [glB.res]; decide) rfl (fun i hi => (f3.2 _ (by simp)).trans (o2 i hi))
    have f14 : Fr callerClob [hbR] u t4 := by
      refine (((f1.weaken (fun _ h => h) ?_).trans f2).trans (f3.weaken (fun _ h => h) ?_)).trans (f4.weaken (fun _ h => h) ?_) <;> simp [Sub]
    obtain ⟨t5, s5, p5, q5, n5, f5⟩ := glC_run p4 (n := 2 ^ L) (by omega) hL16 n4 ((f14.1 _ (by decide)).trans hu24)
      ((f14.1 _ (by decide)).trans ((hf.1 _ (by decide)).trans h25))
    have f15 : Fr (.x24 :: callerClob) [hbR, (0x5c200 + 32 * i, 0x5c200 + 32 * i + 24)] u t5 :=
      (f14.weaken (by decide) (by simp [Sub])).trans (f5.weaken (fun _ h => h) (by simp [Sub]))
    refine (Run.steps s3 (by decide) (Run.steps s4 (by decide) (Run.steps s5 le_rfl (Run.ret ⟨p5, q5, hf.trans (f15.weaken (fun _ h => h) ?_), ?_⟩)))).mono (by decide) le_rfl fun _ _ h => h
    · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨hbR, by simp, le_rfl, le_rfl⟩
      · exact ⟨curR, by simp, by simp, by simp only; omega⟩
    · exact harr.push hl (by omega) n5 f15.2 fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> simp
  · exact ⟨by rw [if_pos (by omega)]; exact hpc, h24, Fr.refl _ _ _, fun j hj => absurd hj (by omega)⟩
  · rintro t as ⟨hl, h1, _, h3, h4⟩
    exact ⟨hl, by simpa using h1, h3, h4⟩

end ShrincsGolfCandidate.S2795.Machine.FtsOwn
