import ShrincsGolfCandidate.S2795.Machine.FtsOwnerChain

/-! # `bgs_build_owner`: the climb from the leaves to the top -/

namespace ShrincsGolfCandidate.S2795.Machine.FtsOwn

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

variable {s t : MachineState}

abbrev endR : Nat × Nat := (0x5c400, 0x5c600)

/-! ### All chains of a level -/

theorem chains_run {o : Own} (ok : o.Ok) {d : Nat} {cur : List Node} (hpc : s.pc = pcO 153) (c : Ctx o s) (hd : d < roundL o.r)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 (2 ^ (d + 1))) (h24 : s.getReg .x24 = BitVec.ofNat 64 d) (h25 : s.getReg .x25 = BitVec.ofNat 64 (cap o.r d))
    (h26 : s.getReg .x26 = if o.act then BitVec.ofNat 64 (o.sib d) else -1) (h27 : s.getReg .x27 = BitVec.ofNat 64 0)
    (hcur : Arr s 0x5c200 (2 ^ (d + 1)) fun j => cur.getD j 0) :
    Run s (seqM (fun j => ftsChainSaveM o.pos o.r o.ow d j (o.ds.getD d 0) (cur.getD j 0)) (2 ^ (d + 1)) 0) (2 ^ (d + 1) * (105 + 21 * cap o.r d))
      (2 ^ (d + 1) * cap o.r d) fun t as => as.length = 2 ^ (d + 1) ∧ t.pc = pcO 210 ∧ Fr (.x27 :: callerClob) (endR :: edR o d) s t ∧
        (Arr t 0x5c400 (2 ^ (d + 1)) fun j => (as.getD j 0).1) ∧ (o.act → Nd t (o.slot d) (as.getD (o.sib d) 0).2) := by
  have hs16 : 2 ^ (d + 1) ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) (by have := (shape o.r ok.r).1; omega)
  have h1 : 1 ≤ 2 ^ (d + 1) := Nat.one_le_two_pow
  have hsl := ok.sib_lt hd; have hsm := ok.slot_le hd; have hF0 := ok.F0; have hF1 := ok.F1
  have hsub : Sub (endR :: edR o d) (cWr o) := by
    intro r hr
    simp only [edR, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨(0x5c200, 0x5c600), by simp [cWr], by simp, by simp⟩
    · exact ⟨hbR, by simp [cWr], le_rfl, le_rfl⟩
    · exact ⟨(o.F + 120, o.F + 144), by simp [cWr], le_rfl, le_rfl⟩
    · split
      · exact ⟨(0x2000, 0x2600), by simp [cWr], by simp only; omega, by simp only; omega⟩
      · exact ⟨hbR, by simp [cWr], le_rfl, le_rfl⟩
  have hout : ∀ a, 0x5c200 ≤ a → a + 24 ≤ 0x5c400 → ∀ r ∈ endR :: edR o d, a + 24 ≤ r.1 ∨ r.2 ≤ a := by
    intro a _ _ r hr
    simp only [edR, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · left; exact ‹_›
    · right; simp only; omega
    · left; simp only; omega
    · right; split <;> simp only <;> omega
  refine (Run.seq (fun i as u => u.pc = (if i < 2 ^ (d + 1) then pcO 153 else pcO 210) ∧ u.getReg .x27 = BitVec.ofNat 64 i ∧
    Fr (.x27 :: callerClob) (endR :: edR o d) s u ∧ (Arr u 0x5c400 i fun j => (as.getD j 0).1) ∧
    (o.act → o.sib d < i → Nd u (o.slot d) (as.getD (o.sib d) 0).2)) ?_ ?_).mono le_rfl le_rfl ?_
  · rintro i as u hi hl ⟨hupc, hu27, hf, harr, hed⟩
    rw [if_pos hi] at hupc
    refine (Run.andThen (c := 9) (chain_one ok hupc (c.frame ok hf (by decide) hsub) hd (by omega) ((hf.1 _ (by decide)).trans h24) ((hf.1 _ (by decide)).trans h25)
      ((hf.1 _ (by decide)).trans h26) hu27 ((hcur i hi).frame hf.2 (by omega) (hout _ (by omega) (by omega)))) ?_).mono (by omega) le_rfl fun _ _ h => h
    rintro t1 b ⟨p1, n1, f1, e1⟩
    obtain ⟨t2, s2, p2, q2, N2, f2⟩ := jF_run p1 (n := 2 ^ (d + 1)) (by omega) hs16 n1 ((f1.1 _ (by decide)).trans hu27)
      (by rw [f1.1 _ (by decide), hf.1 _ (by decide)]; exact h22)
    have f1' : Fr (.x27 :: callerClob) (endR :: edR o d) u t1 := f1.weaken (by decide) (by split <;> simp [Sub, edR])
    have f2' : Fr (.x27 :: callerClob) (endR :: edR o d) t1 t2 := f2.weaken (fun _ h => h) (by
      simp only [Sub, List.mem_singleton, forall_eq]; exact ⟨endR, by simp, by simp, by simp only; omega⟩)
    refine ⟨t2, 9, le_rfl, s2, p2, q2, hf.trans (f1'.trans f2'), ?_, fun ha hs => ?_⟩
    · have harr1 : Arr t1 0x5c400 i fun j => (as.getD j 0).1 := harr.frame f1.2 (by omega) (by
        intro r hr
        split at hr
        · simp only [edR, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl
          · right; simp
          · left; simp only; omega
          · right; split <;> simp only <;> omega
        · simp only [List.mem_singleton] at hr; subst hr; right; simp)
      exact harr1.push hl (by omega) N2 f2.2 (by simp)
    · have hend : ∀ r ∈ [(0x5c400 + 32 * i, 0x5c400 + 32 * i + 24)], o.slot d + 24 ≤ r.1 ∨ r.2 ≤ o.slot d := by simp; omega
      rw [getD_push]
      rcases (show o.sib d < i ∨ i = o.sib d by omega) with h | h
      · rw [if_pos (by omega)]
        refine ((hed ha h).frame f1.2 (by omega) ?_).frame f2.2 (by omega) hend
        rw [if_neg (by omega)]; simp; omega
      · rw [if_neg (by omega), if_pos (by omega)]
        exact (e1 ha h).frame f2.2 (by omega) hend
  · exact ⟨by rw [if_pos (by omega)]; exact hpc, h27, Fr.refl _ _ _, fun j hj => absurd hj (by omega), fun _ h => absurd h (by omega)⟩
  · rintro t as ⟨hl, h1, _, h3, h4, h5⟩
    exact ⟨hl, by simpa using h1, h3, h4, fun h => h5 h hsl⟩

/-! ### The parents -/

bbo_block pA 224 18
bbo_block pB 242 2
bbo_block pC 244 1
bbo_block pD 245 1
bbo_block pE 246 2
bbo_block pF 248 9

theorem pA_run {o : Own} (ok : o.Ok) {d j : Nat} {a b : Node} (hpc : s.pc = pcO 224) (c : Ctx o s) (hd : d < roundL o.r) (hj : j < 8)
    (h24 : s.getReg .x24 = BitVec.ofNat 64 d) (h27 : s.getReg .x27 = BitVec.ofNat 64 j) (ha : Nd s (0x5c400 + 32 * (2 * j)) a) (hb : Nd s (0x5c400 + 32 * (2 * j + 1)) b) :
    ∃ t, Steps signImage s 18 18 t ∧ t.pc = SG_PC_hash_merge_m ∧ t.getReg .x1 = pcO 242 ∧ t.getReg .x10 = packHdr0 0 KIND_BGS_NODE o.r j d 0 0 ∧
      t.getReg .x11 = BitVec.ofNat 64 (bgsWord1 o.pos 0 o.ow) ∧ NodeRegs t .x12 .x13 .x14 a ∧ NodeRegs t .x15 .x16 .x17 b ∧ Fr callerClob [] s t := by
  have h1 := ok.r; have h2 := (shape o.r ok.r).1
  refine ⟨pA.res.toState s, blk pA (by decide) hpc ?_, rfl, rfl, ?_, c.x20, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, frR rfl rfl _⟩
  · ev [pA.res, h27, shl_nat, bv_ofNat_add]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact av8 (by omega) (by omega)
  · ev [pA.res, h27, h24, c.x8]; exact hdr' (k := 5) (j := j) (by decide) (by omega) (by omega) (by omega)
  · ev [pA.res, h27, shl_nat, bv_ofNat_add]; exact ha.w0 (by omega)
  · ev [pA.res, h27, shl_nat, bv_ofNat_add]; exact ha.w1 (by omega)
  · ev [pA.res, h27, shl_nat, bv_ofNat_add]; exact ha.w2 (by omega)
  · ev [pA.res, h27, shl_nat, bv_ofNat_add]; exact hb.w0 (by omega)
  · ev [pA.res, h27, shl_nat, bv_ofNat_add]; exact hb.w1 (by omega)
  · ev [pA.res, h27, shl_nat, bv_ofNat_add]; exact hb.w2 (by omega)

/-- Reduce the answer: Merkle radix for the root of round 0, else chain radix. -/
theorem pRed_run {r d : Nat} {x : BitVec 256} (hpc : s.pc = pcO 242) (hr : r < 15) (hd : d < 4) (h8 : s.getReg .x8 = BitVec.ofNat 64 r)
    (h24 : s.getReg .x24 = BitVec.ofNat 64 d) (hx : HoutAt s x) :
    ∃ t k c, k ≤ c ∧ c ≤ 20 ∧ Steps signImage s k c t ∧ t.pc = pcO 248 ∧ NodeRegs t .x10 .x11 .x12 (if r = 0 ∧ d = 0 then merkleNodeOf 0 x else chainNodeOf x) ∧
      Fr callerClob [] s t := by
  have hor : ∀ r < 15, ∀ d < 4, (BitVec.ofNat 64 r ||| BitVec.ofNat 64 d = 0#64 ↔ r = 0 ∧ d = 0) := by decide
  have s1 := blk pB (by decide) hpc trivial
  have f1 : Fr callerClob [] s (pB.res.toState s) := frR rfl rfl _
  have hx1 : HoutAt (pB.res.toState s) x := fun i hi => (f1.2 _ (by simp)).trans (hx i hi)
  have p1 : (pB.res.toState s).pc = if r = 0 ∧ d = 0 then pcO 244 else pcO 246 := by
    ev [pB.res, h8, h24]
    by_cases h : r = 0 ∧ d = 0
    · rw [if_pos h, (hor r hr d hd).mpr h]; rfl
    · rw [if_neg h, if_pos (by simpa using fun e => h ((hor r hr d hd).mp e))]; rfl
  have hid : ∀ r ∈ callerClob, r ∈ callerClob := fun _ h => h
  by_cases h : r = 0 ∧ d = 0
  · rw [if_pos h] at p1
    simp only [if_pos h]
    have s2 := blk pC (by decide) p1 trivial
    have f2 : Fr callerClob [] (pB.res.toState s) (pC.res.toState (pB.res.toState s)) := frR rfl rfl _
    obtain ⟨t3, s3, p3, n3, f3⟩ := mCall (s := pC.res.toState (pB.res.toState s)) (R := pcO 245) rfl (by ev [pC.res]; decide) hx1
    have s4 := blk pD (by decide) p3 trivial
    exact ⟨_, 1 + 1 + 2 + 13, 20, by decide, by decide, (((s1.trans s2).trans s3).trans s4).of_eq rfl rfl, rfl, n3, ((f1.trans f2).trans f3).trans (frR rfl rfl _)⟩
  · rw [if_neg h] at p1
    simp only [if_neg h]
    have s2 := blk pE (by decide) p1 trivial
    have f2 : Fr callerClob [] (pB.res.toState s) (pE.res.toState (pB.res.toState s)) := frR rfl rfl _
    obtain ⟨t3, s3, p3, n3, f3⟩ := c1Call (s := pE.res.toState (pB.res.toState s)) (R := pcO 248) rfl (by ev [pE.res]; decide) rfl hx1
    exact ⟨_, 2 + 2 + 12, 19, by decide, by decide, ((s1.trans s2).trans s3).of_eq rfl rfl, p3, n3, (f1.trans f2).trans f3⟩

theorem pF_run {j n : Nat} {nd : Node} (hpc : s.pc = pcO 248) (hj : j < 16) (hn : n ≤ 16) (h : NodeRegs s .x10 .x11 .x12 nd)
    (h27 : s.getReg .x27 = BitVec.ofNat 64 j) (h22 : s.getReg .x22 = BitVec.ofNat 64 n) :
    ∃ t, Steps signImage s 9 9 t ∧ t.pc = (if j + 1 < n then pcO 224 else pcO 257) ∧ t.getReg .x27 = BitVec.ofNat 64 (j + 1) ∧
      Nd t (0x5c200 + 32 * j) nd ∧ Fr (.x27 :: callerClob) [(0x5c200 + 32 * j, 0x5c200 + 32 * j + 24)] s t := by
  have hm := store3 (s := s) (t := pF.res.toState s) (a := 0x5c200 + 32 * j) (nd := nd) (fun _ => rfl) (by omega)
    (by ev [h27, shl_nat, bv_ofNat_add]; congr 1; omega) (by ev [h27, shl_nat, bv_ofNat_add]; congr 1; omega)
    (by ev [h27, shl_nat, bv_ofNat_add]; congr 1; omega) h.1 h.2.1 h.2.2
  refine ⟨pF.res.toState s, blk pF (by decide) hpc ?_, ?_, ?_, hm.1, SymState.regsPreserved rfl s _, hm.2⟩
  · ev [pF.res, h27, shl_nat, bv_ofNat_add]
    refine ⟨?_, ?_, ?_⟩ <;> exact av8 (by omega) (by omega)
  · ev [pF.res, h27, h22, bv_ofNat_add, ult_nat (show j + 1 < 2 ^ 64 by omega) (show n < 2 ^ 64 by omega), decide_eq_true_eq]
  · ev [pF.res, h27, bv_ofNat_add]

theorem nodes_run {o : Own} (ok : o.Ok) {d : Nat} {ends : List Node} (hpc : s.pc = pcO 224) (c : Ctx o s) (hd : d < roundL o.r)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 (2 ^ d)) (h24 : s.getReg .x24 = BitVec.ofNat 64 d) (h27 : s.getReg .x27 = BitVec.ofNat 64 0)
    (hends : Arr s 0x5c400 (2 ^ (d + 1)) fun j => ends.getD j 0) :
    Run s (seqM (fun p => ftsNodeM o.pos o.r o.ow d p (ends.getD (2 * p) 0) (ends.getD (2 * p + 1) 0)) (2 ^ d) 0) (2 ^ d * 68) (2 ^ d * 1) fun t as =>
      as.length = 2 ^ d ∧ t.pc = pcO 257 ∧ Fr (.x27 :: callerClob) [hbR, (0x5c200, 0x5c400)] s t ∧ Arr t 0x5c200 (2 ^ d) fun j => as.getD j 0 := by
  have hL := (shape o.r ok.r).1
  have hs8 : 2 ^ d ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
  have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have h2d : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ]; omega
  refine (Run.seq (fun i as u => u.pc = (if i < 2 ^ d then pcO 224 else pcO 257) ∧ u.getReg .x27 = BitVec.ofNat 64 i ∧
    Fr (.x27 :: callerClob) [hbR, (0x5c200, 0x5c400)] s u ∧ Arr u 0x5c200 i fun j => as.getD j 0) ?_ ?_).mono le_rfl le_rfl ?_
  · rintro i as u hi hl ⟨hupc, hu27, hf, harr⟩
    rw [if_pos hi] at hupc
    have hE : Arr u 0x5c400 (2 ^ (d + 1)) fun j => ends.getD j 0 := hends.frame hf.2 (by omega) (by simp)
    have c0 : Ctx o u := c.frame ok hf (by decide) (by simp [Sub, cWr])
    obtain ⟨t1, s1, p1, ra1, a1, b1, c1, d1, f1⟩ := pA_run ok hupc c0 hd (by omega) ((hf.1 _ (by decide)).trans h24) hu27 (hE (2 * i) (by omega)) (hE (2 * i + 1) (by omega))
    refine (Run.steps s1 le_rfl (Run.bind (mergeCall p1 (R := pcO 242) (by rw [ra1]; decide) _ _ _ _ _ _ _ a1 b1 c1 d1) (K' := 20 + 9) (B' := 0)
      fun t2 x h2 => ?_)).mono (by omega) le_rfl fun _ _ h => h
    obtain ⟨p2, o2, f2⟩ := h2
    have hid : ∀ r ∈ callerClob, r ∈ callerClob := fun _ h => h
    have f12 : Fr callerClob [hbR] u t2 := (f1.weaken hid (by simp [Sub])).trans f2
    obtain ⟨t3, k3, c3, hk3, hc3, s3, p3, n3, f3⟩ := pRed_run p2 ok.r (d := d) (by omega) ((f12.1 _ (by decide)).trans c0.x8)
      (by rw [f12.1 _ (by decide), hf.1 _ (by decide)]; exact h24) o2
    have f13 : Fr callerClob [hbR] u t3 := f12.trans (f3.weaken hid (by simp [Sub]))
    obtain ⟨t5, s5, p5, q5, n5, f5⟩ := pF_run p3 (n := 2 ^ d) (by omega) (by omega) n3 ((f13.1 _ (by decide)).trans hu27)
      (by rw [f13.1 _ (by decide), hf.1 _ (by decide)]; exact h22)
    have f15 : Fr (.x27 :: callerClob) [hbR, (0x5c200 + 32 * i, 0x5c200 + 32 * i + 24)] u t5 :=
      (f13.weaken (by decide) (by simp [Sub])).trans (f5.weaken (fun _ h => h) (by simp [Sub]))
    refine (Run.steps s3 hk3 (Run.steps s5 le_rfl (Run.ret ⟨p5, q5, hf.trans (f15.weaken (fun _ h => h) ?_), ?_⟩))).mono (by omega) le_rfl fun _ _ h => h
    · simp [Sub]; omega
    · exact harr.push (f := id) hl (by omega) n5 f15.2 (by simp)
  · exact ⟨by rw [if_pos (by omega)]; exact hpc, h27, Fr.refl _ _ _, fun j hj => absurd hj (by omega)⟩
  · rintro t as ⟨hl, h1, _, h3, h4⟩
    exact ⟨hl, by simpa using h1, h3, h4⟩

end ShrincsGolfCandidate.S2795.Machine.FtsOwn
