import ShrincsGolfCandidate.S2795.Machine.FtsOwnerEnds
import ShrincsGolfCandidate.S2795.Machine.FtsOwnerLeaf
import ShrincsGolfCandidate.S2795.Machine.FtsOwnerR14

/-! # `bgs_build_owner`: the whole routine -/

namespace ShrincsGolfCandidate.S2795.Machine.FtsOwn

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

variable {s t : MachineState}

bbo_block iA 110 5
bbo_block iB 141 2
bbo_block iC 142 1
bbo_block iZ 32 1

/-- Registers that the leaves change, and what they may write. -/
def lClob : List Reg := .x21 :: cClob
def leafW (o : Own) : List (Nat × Nat) := [hbR, prfR, (0x5c200, 0x5c400), if o.act ∧ o.r = 14 then (0x2000, 0x2000 + 24) else hbR]

/-- State between the leaves and the climb. -/
structure LeavesAt (o : Own) (s t : MachineState) (lv : List (Node × Node)) : Prop where
  pc : t.pc = pcO 143
  ctx : Ctx o t
  x22 : t.getReg .x22 = BitVec.ofNat 64 (2 ^ roundL o.r)
  x23 : t.getReg .x23 = BitVec.ofNat 64 0
  fr : Fr lClob (leafW o) s t
  arr : Arr t 0x5c200 (2 ^ roundL o.r) fun j => (lv.getD j 0).1
  guard : o.act → o.r = 14 → Nd t 0x2000 (lv.getD o.lf 0).2

def leafB (r : Nat) : Nat := if r = 14 then 78 else 2 ^ roundL r

theorem child_eq {r ow x : Nat} (hr : r < 14) (hx : x < 2 ^ roundL r) : child r ow x = ow * 2 ^ roundL r % 512 + x := by
  unfold child
  rcases (show roundL r = 4 ∨ roundL r = 3 by unfold roundL; split_ifs <;> simp) with h | h <;> rw [h] at hx ⊢ <;> omega

/-- Rounds 0 to 13. -/
theorem leavesA {o : Own} (ok : o.Ok) (hr : o.r ≠ 14) {src : Nat} {tops : List (Node × Node)} (seed : BitVec 128) (hpc : s.pc = pcO 110) (c : Ctx o s)
    (how : o.ow < 512) (h9 : s.getReg .x9 = BitVec.ofNat 64 o.ow) (h18 : s.getReg .x18 = BitVec.ofNat 64 src) (hs8 : src % 8 = 0) (hlo : 0xa0000 ≤ src) (hhi : src + 0x8000 ≤ 0xb0000)
    (ht : ∀ x < 2 ^ roundL o.r, Nd s (src + 64 * child o.r o.ow x) (tops.getD (child o.r o.ow x) 0).1 ∧ Nd s (src + 64 * child o.r o.ow x + 32) (tops.getD (child o.r o.ow x) 0).2) :
    Run s (ftsLeavesM seed o.pos o.r o.ow tops (o.ds.getD 2 0)) 2100 (leafB o.r) (LeavesAt o s) := by
  have hr14 : o.r < 14 := by have := ok.r; omega
  have hL := (shape o.r ok.r).1
  have hL16 : 2 ^ roundL o.r ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) hL
  have hbc : ∀ x < 2 ^ roundL o.r, child o.r o.ow x = o.ow * 2 ^ roundL o.r % 512 + x := fun x hx => child_eq hr14 hx
  have hbm : o.ow * 2 ^ roundL o.r % 512 + 16 ≤ 512 + 16 := by omega
  have s1 := blk iA (by decide) hpc trivial
  have f1 : Fr [.x23, .x24, .x25] [] s (iA.res.toState s) := frR rfl rfl _
  have hsh : (BitVec.ofNat 64 (roundL o.r)).toNat % 64 = roundL o.r := by rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  have a23 : (iA.res.toState s).getReg .x23 = BitVec.ofNat 64 (o.ow * 2 ^ roundL o.r % 512) := by
    rw [Result.toState_getReg]; simp only [iA.res, RegFile.get, E.eval, BinOp.eval, h9, c.x21, hsh, shl_nat]
    have hmul : o.ow * 2 ^ roundL o.r ≤ 512 * 2 ^ 4 := Nat.mul_le_mul how.le hL16
    have h := VfCommonHelpers.bv_and_mask_eq (BitVec.ofNat 64 (o.ow * 2 ^ roundL o.r)) 9 (by decide)
    rw [bv_ofNat_toNat_of_lt (by omega)] at h
    exact h
  have a25 : (iA.res.toState s).getReg .x25 = BitVec.ofNat 64 (2 ^ roundL o.r) := by
    rw [Result.toState_getReg]; simp only [iA.res, RegFile.get, E.eval, BinOp.eval, c.x21, hsh, shl_nat, Nat.one_mul]
  have a24 : (iA.res.toState s).getReg .x24 = BitVec.ofNat 64 0 := rfl
  have p1 : (iA.res.toState s).pc = pcO 115 := rfl
  unfold ftsLeavesM
  rw [if_neg hr]
  refine (Run.steps s1 (by decide) (K := 2 ^ roundL o.r * 62 + 2) ?_).mono (by simp only [iA.res]; omega) (B := 2 ^ roundL o.r * 1) (by rw [leafB, if_neg hr]; omega) fun _ _ h => h
  generalize iA.res.toState s = t1 at *
  have hT : ∀ x < 2 ^ roundL o.r, Nd t1 (src + 64 * (o.ow * 2 ^ roundL o.r % 512 + x)) (tops.getD (o.ow * 2 ^ roundL o.r % 512 + x) 0).1 ∧
      Nd t1 (src + 64 * (o.ow * 2 ^ roundL o.r % 512 + x) + 32) (tops.getD (o.ow * 2 ^ roundL o.r % 512 + x) 0).2 := fun x hx => by
    have h := ht x hx
    rw [hbc x hx] at h
    exact ⟨h.1.frame f1.2 (by omega) (by simp), h.2.frame f1.2 (by omega) (by simp)⟩
  refine Run.andThen (gl_loop (r := o.r) (ow := o.ow) (pos := o.pos) (tops := tops) p1 hr14 hL ((f1.1 _ (by decide)).trans c.x8) ((f1.1 _ (by decide)).trans h18)
    ((f1.1 _ (by decide)).trans c.x20) a23 a24 a25 hs8 (by omega) (by omega) hbc hT) ?_
  rintro t2 lv ⟨_, p2, f2, e2⟩
  have f3 : Fr lClob (leafW o) t2 (iB.res.toState t2) := frR rfl rfl _
  have F2 : Fr lClob (leafW o) s t2 := (f1.weaken (by decide) (by simp [Sub])).trans (f2.weaken (by decide) (by simp [Sub, leafW]))
  have C2 : Ctx o t2 := (c.frame ok f1 (by decide) (by simp [Sub])).frame ok f2 (by decide) (by simp [Sub, cWr])
  have f3' : Fr cClob [] t2 (iB.res.toState t2) := frR rfl rfl _
  exact ⟨iB.res.toState t2, 2, le_rfl, blk iB (by decide) p2 trivial, rfl, C2.frame ok f3' (fun _ h => h) (by simp [Sub]), (f2.1 .x25 (by decide)).trans a25, rfl, F2.trans f3,
    e2.frame f3'.2 (by omega) (by simp), fun _ h => absurd h hr⟩

/-- Round 14. -/
theorem leavesB {o : Own} (ok : o.Ok) (hr : o.r = 14) (tops : List (Node × Node)) {seed : BitVec 128} (hpc : s.pc = pcO 33) (c : Ctx o s) (hseed : SkSeedInMem s seed) :
    Run s (ftsLeavesM seed o.pos o.r o.ow tops (o.ds.getD 2 0)) 2099 (leafB o.r) (LeavesAt o s) := by
  have hL : roundL o.r = 2 := (shape o.r ok.r).2.2.1 hr
  unfold ftsLeavesM
  rw [if_pos hr]
  refine (prf_run (k := fun sd => seqM (fun x => ftsChainSaveM o.pos 14 o.ow 2 x (o.ds.getD 2 0) (seedNode (sd.getD x 0))) 4 0) (K := 4 * 496 + 3) (B := 4 * 19)
    hpc c hseed fun t1 sd p1 f1 a24 hs => Run.andThen (guards_run ok hr p1 (c.frame ok f1 (by decide) (by simp [Sub, cWr])) a24 hs) ?_).mono
    (by omega) (by rw [leafB, if_pos hr]) fun _ _ h => h
  rintro t2 lv ⟨_, p2, f2, e2, g2⟩
  have hsub : Sub (g14R o) (cWr o) := by cases h : o.act <;> simp [Sub, g14R, cWr, h]
  have C2 : Ctx o t2 := (c.frame ok f1 (by decide) (by simp [Sub, cWr])).frame ok f2 (by decide) hsub
  have s3 := blk gJ (by decide) p2 trivial
  have p3 : (gJ.res.toState t2).pc = pcO 142 := rfl
  have s4 := blk iC (by decide) p3 trivial
  have f3 : Fr cClob [] t2 (iC.res.toState (gJ.res.toState t2)) := (frR rfl rfl [] : Fr cClob [] t2 (gJ.res.toState t2)).trans (frR rfl rfl _)
  have F2 : Fr lClob (leafW o) s t2 := (f1.weaken (by decide) (by simp [Sub, leafW])).trans (f2.weaken (by decide) (by
    cases h : o.act <;> simp [Sub, g14R, leafW, h, hr]))
  refine ⟨iC.res.toState (gJ.res.toState t2), 3, le_rfl, (s3.trans s4).of_eq rfl rfl, rfl, C2.frame ok f3 (fun _ h => h) (by simp [Sub]), by rw [hL]; rfl, rfl,
    F2.trans (f3.weaken (by decide) (by simp [Sub])), by rw [hL]; exact e2.frame f3.2 (by decide) (by simp), fun ha _ => (g2 ha).frame f3.2 (by decide) (by simp)⟩

/-! ### The whole routine -/

theorem cost_all : ∀ r < 15, 32 + (2100 + (climbK r (roundL r) + 23)) ≤ 12000 ∧ leafB r + climbB r (roundL r) ≤ 260 := by decide +kernel

def ownLen (r : Nat) : Nat := if r = 0 then 32 else 64

/-- Everything that the routine writes. -/
def ownW (o : Own) : List (Nat × Nat) :=
  [(0x1000, 0x1060), (0x4500, 0x4540), (0x5c200, 0x5c600), (o.dst, o.dst + ownLen o.r), (o.F, o.F + 144)] ++
    if o.act then [(o.slot 0, o.slot 0 + 32 * roundL o.r), if o.r = 14 then (0x2000, 0x2020) else (0, 0)] else []

/-- Result of the routine. -/
structure Done (o : Own) (s t : MachineState) (x : (Node × Node) × Node × List Node) : Prop where
  pc : t.pc = s.getReg .x1 &&& ~~~1#64
  regs : RegsPreserved callerClob s t
  mem : MemEqOutside (ownW o) s t
  left : Nd t o.dst x.1.1
  right : o.r ≠ 0 → Nd t (o.dst + 32) x.1.2
  guard : o.act → o.r = 14 → Nd t 0x2000 x.2.1
  eds : o.act → ∀ d < roundL o.r, Nd t (o.slot d) (x.2.2.getD d 0)

theorem subL (o : Own) : Sub (leafW o) (ownW o) := by
  intro r hr
  simp only [leafW, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact ⟨hbR, by simp [ownW], le_rfl, le_rfl⟩
  · exact ⟨prfR, by simp [ownW], le_rfl, le_rfl⟩
  · exact ⟨(0x5c200, 0x5c600), by simp [ownW], le_rfl, by simp⟩
  · split
    · rename_i h; exact ⟨(0x2000, 0x2020), by simp [ownW, h.1, h.2], le_rfl, by simp⟩
    · exact ⟨hbR, by simp [ownW], le_rfl, le_rfl⟩

theorem subC (o : Own) : Sub (climbW o (roundL o.r)) (ownW o) := by
  intro r hr
  simp only [climbW, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact ⟨hbR, by simp [ownW], le_rfl, le_rfl⟩
  · exact ⟨(0x5c200, 0x5c600), by simp [ownW], le_rfl, le_rfl⟩
  · exact ⟨(o.F, o.F + 144), by simp [ownW], by simp, le_rfl⟩
  · split
    · rename_i h; exact ⟨(o.slot 0, o.slot 0 + 32 * roundL o.r), by simp [ownW, h], le_rfl, le_rfl⟩
    · exact ⟨hbR, by simp [ownW], le_rfl, le_rfl⟩
  · split
    · exact ⟨hbR, by simp [ownW], le_rfl, le_rfl⟩
    · rename_i h; exact ⟨(o.dst, o.dst + ownLen o.r), by simp [ownW], by simp, by simp only [ownLen, if_neg h]; omega⟩

theorem memW {rs : List (Nat × Nat)} {o : Own} (h : MemEqOutside rs s t) (hs : Sub rs (ownW o)) : MemEqOutside (ownW o) s t :=
  h.mono fun a ha r hr => by obtain ⟨r', h1, h2, h3⟩ := hs r hr; have := ha r' h1; omega

theorem owner_run {o : Own} (ok : o.Ok) {src : Nat} {tops : List (Node × Node)} {seed : BitVec 128} (hpc : s.pc = SG_PC_bgs_build_owner) (how : o.ow < 512) (hp : o.pos < 2 ^ 40)
    (h2 : s.getReg .x2 = BitVec.ofNat 64 (o.F + 144)) (h10 : s.getReg .x10 = BitVec.ofNat 64 o.r) (h11 : s.getReg .x11 = BitVec.ofNat 64 o.ow)
    (h12 : s.getReg .x12 = BitVec.ofNat 64 src) (h13 : s.getReg .x13 = if o.act then BitVec.ofNat 64 o.lf else -1) (h14 : s.getReg .x14 = BitVec.ofNat 64 o.dst)
    (hpos : s.getMem 0x10e0#64 = BitVec.ofNat 64 o.pos) (huLog : s.getMem 0x1118#64 = BitVec.ofNat 64 (4 + posSh o.pos)) (hrow : s.getMem (BitVec.ofNat 64 (0xfffdc0 + 8 * o.r)) = rowW o.r)
    (hdig : ∀ d < (caps o.r).length, s.getMem (BitVec.ofNat 64 (0x1240 + 8 * d)) = BitVec.ofNat 64 (o.ds.getD d 0)) (hseed : SkSeedInMem s seed)
    (hs8 : src % 8 = 0) (hlo : 0xa0000 ≤ src) (hhi : src + 0x8000 ≤ 0xb0000) (hdis : o.dst + ownLen o.r ≤ src ∨ src + 0x8000 ≤ o.dst)
    (ht : o.r ≠ 14 → ∀ x < 2 ^ roundL o.r, Nd s (src + 64 * child o.r o.ow x) (tops.getD (child o.r o.ow x) 0).1 ∧
      Nd s (src + 64 * child o.r o.ow x + 32) (tops.getD (child o.r o.ow x) 0).2) :
    Run s (ftsOwnerM seed o.pos o.r tops o.lf o.ds o.ow) 12000 260 (Done o s) := by
  have h1 := ok.r; have hF8 := ok.F8; have hF0 := ok.F0; have hF1 := ok.F1; have hd8 := ok.d8; have hd0 := ok.d0; have hd1 := ok.d1
  have hc4 : (caps o.r).length ≤ 4 := by unfold caps; split_ifs <;> decide
  have hL := shape o.r ok.r
  have hL16 : 2 ^ roundL o.r ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) hL.1
  -- entry
  obtain ⟨t1, s1, p1, a2, a8, a9, a18, a19, a3, a4, sv1, o1, m1⟩ := eA_run hpc hF8 (by omega) h2 h14
  have key1 : ∀ a, a + 8 ≤ 0x1000000 → (a < 0x200000 ∨ 0xfffb20 ≤ a) → t1.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a ha h => mem_nat m1 (by omega) (by simp; omega)
  obtain ⟨t2, s2, p2, b20, b21, r2, f2⟩ := eB_run (r := o.r) (ow := o.ow) (pos := o.pos) p1 hF8 hF0 hF1 h1 (by omega) hp a2 (a8.trans h10) (a9.trans h11)
    ((key1 0x10e0 (by decide) (by decide)).trans hpos) ((key1 _ (by omega) (by omega)).trans hrow)
  have m2 : MemEqOutside [(o.F, o.F + 144)] s t2 := fun a ha => by
    have ha := ha _ (List.mem_singleton.mpr rfl)
    simp only at ha
    exact (f2.2 a (by simp; omega)).trans (m1 a (by simp; omega))
  have key2 : ∀ a, a + 8 ≤ 0x1000000 → (a < 0x200000 ∨ 0xfffb20 ≤ a) → t2.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a ha h => mem_nat m2 (by omega) (by simp; omega)
  have sv2 : Saved s o.F t2 := fun q hq => by
    have hq' : q.1 < 112 := by revert q; decide
    exact (mem_nat f2.2 (by omega) (by simp; omega)).trans (sv1 q hq)
  have mk : ∀ u, Fr [.x21] [] t2 u → u.getReg .x21 = BitVec.ofNat 64 (roundL o.r) → Ctx o u := fun u hu h21 => by
    have hm : ∀ a, u.getMem a = t2.getMem a := fun a => hu.2 a (by simp)
    refine ⟨?_, ?_, ?_, (hu.1 _ (by decide)).trans b20, h21, ?_, (hm _).trans r2, ?_, fun d hd => ?_, (hm _).trans ((key2 0x1118 (by decide) (by decide)).trans huLog)⟩
    · rw [hu.1 _ (by decide), f2.1 _ (by decide)]; exact a2
    · rw [hu.1 _ (by decide), f2.1 _ (by decide)]; exact a8.trans h10
    · rw [hu.1 _ (by decide), f2.1 _ (by decide)]; exact a19.trans h13
    · rw [hm]; exact (mem_nat f2.2 (by omega) (by simp)).trans o1
    · rw [hm]; exact (key2 _ (by omega) (by omega)).trans hrow
    · rw [hm]; exact (key2 _ (by omega) (by omega)).trans (hdig d hd)
  have leaves : Run t2 (ftsLeavesM seed o.pos o.r o.ow tops (o.ds.getD 2 0)) 2100 (leafB o.r) (LeavesAt o t2) := by
    by_cases hr : o.r = 14
    · rw [if_pos hr] at p2
      have f3 : Fr [.x21] [] t2 (iZ.res.toState t2) := frR rfl rfl _
      refine (Run.steps (blk iZ (by decide) p2 trivial) (by decide) (leavesB (s := iZ.res.toState t2) (seed := seed) ok hr tops rfl (mk _ f3 (by rw [hL.2.2.1 hr]; rfl)) ?_)).mono (by decide) le_rfl
        fun t lv h => ⟨h.pc, h.ctx, h.x22, h.x23, (f3.weaken (by decide) (by simp [Sub])).trans h.fr, h.arr, h.guard⟩
      exact ⟨(f3.2 _ (by simp)).trans ((key2 0x10 (by decide) (by decide)).trans hseed.1), (f3.2 _ (by simp)).trans ((key2 0x18 (by decide) (by decide)).trans hseed.2)⟩
    · rw [if_neg hr] at p2
      refine leavesA ok hr seed p2 (mk _ (Fr.refl _ _ _) (b21 hr)) how ((f2.1 _ (by decide)).trans (a9.trans h11)) ((f2.1 _ (by decide)).trans (a18.trans h12)) hs8 hlo hhi fun x hx => ?_
      have hch : child o.r o.ow x < 512 := Nat.mod_lt _ (by decide)
      exact ⟨(ht hr x hx).1.frame m2 (by omega) (by simp; omega), (ht hr x hx).2.frame m2 (by omega) (by simp; omega)⟩
  -- leaves, climb, return
  obtain ⟨d, hd⟩ : ∃ d, roundL o.r = d + 1 := ⟨roundL o.r - 1, by omega⟩
  have hcost := cost_all o.r h1
  unfold ftsOwnerM
  refine (Run.steps s1 le_rfl (Run.steps s2 le_rfl (Run.bind leaves (K' := climbK o.r (roundL o.r) + 23) (B' := climbB o.r (roundL o.r)) fun t3 lv h3 => ?_))).mono (by omega) hcost.2 fun _ _ h => h
  have hcl := climb_run ok d (lv.map Prod.fst) t3 (by omega) h3.pc h3.ctx (by rw [← hd]; exact h3.x22) (by rw [h3.x23]; congr 1; omega)
    (by rw [← hd]; intro j hj; simp only [getD_fst]; exact h3.arr j hj)
  rw [← hd] at hcl
  refine Run.bind hcl (K' := 23) (B' := 0) fun t4 x h4 => ?_
  obtain ⟨p, hp5, a5, n5⟩ := h4.left
  have hslot : ∀ d < roundL o.r, 0x2020 ≤ o.slot d ∧ o.slot d + 32 ≤ 0x2600 := fun d hd => by have := (ok.slot_le hd).2.2; refine ⟨?_, this⟩; unfold Own.slot slotA; omega
  have hs0 := hslot 0 (by omega)
  have sl : slotA 0 = 0x2000 := rfl
  -- the saved registers are still there
  have key4 : ∀ a, o.F ≤ a → a < o.F + 120 → t4.getMem (BitVec.ofNat 64 a) = t2.getMem (BitVec.ofNat 64 a) := fun a ha ha' => by
    refine (mem_nat h4.fr.2 (by omega) fun r hr => ?_).trans (mem_nat h3.fr.2 (by omega) fun r hr => ?_)
    · simp only [climbW, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · right; simp only; omega
      · right; simp only; omega
      · left; simp only; omega
      · right; split <;> simp only <;> omega
      · right; split <;> simp only <;> omega
    · simp only [leafW, List.mem_cons, List.not_mem_nil, or_false] at hr
      right; rcases hr with rfl | rfl | rfl | rfl <;> (try split) <;> simp only <;> omega
  have sv4 : Saved s o.F t4 := fun q hq => by
    have hq' : q.1 < 112 := by revert q; decide
    exact (key4 _ (by omega) (by omega)).trans (sv2 q hq)
  have d24 : o.dst + 32 ≤ o.dst + ownLen o.r := by unfold ownLen; split <;> omega
  obtain ⟨t5, s5, p5, c2, c3, c4, cs, n6, m6⟩ := end_run h4.pc hF8 (by omega) hF0 (by rw [h4.fr.1 _ (by decide)]; exact h3.ctx.x2) a5 h4.x29 hp5 hd8
    (by unfold ownLen at d24; split at hd1 <;> omega) n5 sv4
  have keep : ∀ a nd, a + 24 ≤ 2 ^ 63 → (a + 24 ≤ o.dst ∨ o.dst + 24 ≤ a) → Nd t4 a nd → Nd t5 a nd := fun a nd h1 h2 h => h.frame m6 (by omega) (by simp; omega)
  refine Run.steps s5 le_rfl (Run.ret ⟨p5, fun r hr => ?_, ?_, n6, fun h => ?_, fun ha h => ?_, fun ha d hd => ?_⟩)
  · have e3 : t5.getReg .x3 = s.getReg .x3 := by rw [c3, h4.fr.1 _ (by decide), h3.fr.1 _ (by decide), f2.1 _ (by decide), a3]
    have e4 : t5.getReg .x4 = s.getReg .x4 := by rw [c4, h4.fr.1 _ (by decide), h3.fr.1 _ (by decide), f2.1 _ (by decide), a4]
    have hsv : ∀ r, r ∈ savedL.map Prod.snd → t5.getReg r = s.getReg r := fun r h => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h; exact cs q hq
    cases r <;> first | exact e3 | exact e4 | exact c2.trans h2.symm | exact hsv _ (by decide) | exact absurd (by decide) hr | rfl
  · refine (memW m2 ?_).trans ((memW h3.fr.2 (subL o)).trans ((memW h4.fr.2 (subC o)).trans (memW m6 ?_)))
    · simp [Sub, ownW]
    · simp only [Sub, List.mem_singleton, forall_eq]; exact ⟨(o.dst, o.dst + ownLen o.r), by simp [ownW], le_rfl, by simp only; omega⟩
  · exact keep _ _ (by split at hd1 <;> omega) (by omega) (h4.right h)
  · refine keep _ _ (by omega) (by omega) ((h3.guard ha h).frame h4.fr.2 (by omega) fun r hr => ?_)
    simp only [climbW, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · right; simp
    · left; simp
    · left; simp only; omega
    · rw [if_pos ha]; left; simp only; omega
    · split
      · right; decide
      · left; simp only; omega
  · have := hslot d hd
    exact keep _ _ (by omega) (by omega) (h4.eds ha d hd)

end ShrincsGolfCandidate.S2795.Machine.FtsOwn
