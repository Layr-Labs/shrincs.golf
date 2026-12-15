-- Modified 2026-12-15 (third follow-up entry): climb cost restated for the interpreted chain loop (695 + 22 per chain step, 590 more for the opened chain); owner step bound 56,100.
import ShrincsGolfCandidate.Match.Machine.FtsOwner1

/-! # `bgs_build_owner`, second part: round 14, the climb, entry and return, `buildOwner_spec` (`FtsOwner2.lean`)

Round 14 reads four shared seeds. Round 0 stops at depth two and copies eight guarded nodes. -/

namespace ShrincsGolfCandidate.S2769.Machine.FtsOwn

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

variable {s t : MachineState}

abbrev prfR : Nat × Nat := (0x4500, 0x4540)

bbo_block gA 33 4
bbo_block gC 57 1
/-! ### Guard chains -/

bbo_block gD 58 12
bbo_block gE 70 11
bbo_block gF 81 10
bbo_block gG 91 1
bbo_block gH 92 6
bbo_block gI 98 10
bbo_block gJ 108 2

def seedBase (ow : Nat) := 0x611000 + 64 * ow

def Seeds (s : MachineState) (ow : Nat) (sd : Nat → Node) : Prop :=
  s.getReg .x23 = BitVec.ofNat 64 (seedBase ow) ∧ ow < 512 ∧
  ∀ j < 4, s.getMem (BitVec.ofNat 64 (seedBase ow + 16 * j)) = nodeLo0 (sd j) ∧
    s.getMem (BitVec.ofNat 64 (seedBase ow + 16 * j + 8)) = nodeLo1 (sd j) ∧ nodeHiBit (sd j) = 0

theorem gD_run {ow j : Nat} {sd : Nat → Node} (hpc : s.pc = pcO 58) (hj : j < 4)
    (h24 : s.getReg .x24 = BitVec.ofNat 64 j) (hs : Seeds s ow sd) :
    ∃ t, Steps signImage s 12 12 t ∧ t.pc = (if BitVec.ofNat 64 j = s.getReg .x19 then pcO 70 else pcO 92) ∧ NodeRegs t .x10 .x11 .x12 (sd j) ∧
      t.getReg .x25 = packHdr0 0 KIND_BGS_GUARD 14 j 2 0 0 ∧ Fr (.x25 :: callerClob) [] s t := by
  have hh : ∀ j < 4, 536929024#64 ||| BitVec.ofNat 64 j <<< 16 = packHdr0 0 KIND_BGS_GUARD 14 j 2 0 0 := by decide
  have hb : seedBase ow + 64 ≤ 0x619000 ∧ seedBase ow % 8 = 0 := by have := hs.2.1; unfold seedBase; omega
  obtain ⟨lo,hi,z⟩ := hs.2.2 j hj
  refine ⟨gD.res.toState s, blk gD (by decide) hpc ?_, ?_, ⟨?_, ?_, by rw [z]; rfl⟩, ?_, frR rfl rfl _⟩
  · ev [gD.res, h24, hs.1, shl_nat, bv_ofNat_add]
    refine ⟨?_, ?_⟩ <;> exact av8 (by omega) (by omega)
  · ev [gD.res, h24]
    by_cases h : BitVec.ofNat 64 j = s.getReg .x19 <;> simp [h] <;> rfl
  · ev [gD.res, h24, hs.1, shl_nat, bv_ofNat_add]; rw [← lo]; congr 2; omega
  · ev [gD.res, h24, hs.1, shl_nat, bv_ofNat_add]; rw [← hi]; congr 2; omega
  · ev [gD.res, h24]; exact hh j hj

theorem gE_run {o : Own} {e : Nat} {h0 : BitVec 64} (hpc : s.pc = pcO 70) (c : Ctx o s) (he : e ≤ 19) (hd : s.getMem 0x1250#64 = BitVec.ofNat 64 e) (h25 : s.getReg .x25 = h0) :
    ∃ t, Steps signImage s 11 11 t ∧ t.pc = SG_PC_run_chain ∧ t.getReg .x1 = pcO 81 ∧ t.getReg .x13 = h0 ∧ t.getReg .x14 = BitVec.ofNat 64 (bgsWord1 o.pos 0 o.ow) ∧
      t.getReg .x15 = BitVec.ofNat 64 0 ∧ t.getReg .x16 = BitVec.ofNat 64 (19 - e) ∧ t.getReg .x17 = 1#64 ∧ t.getReg .x26 = BitVec.ofNat 64 e ∧
      t.getReg .x27 = BitVec.ofNat 64 (19 - e) ∧ Fr [.x1, .x5, .x6, .x13, .x14, .x15, .x16, .x17, .x26, .x27] [] s t := by
  have hsub : 19#64 - BitVec.ofNat 64 e = BitVec.ofNat 64 (19 - e) := bv_ofNat_sub he (by omega)
  exact ⟨gE.res.toState s, blk gE (by decide) hpc trivial, rfl, rfl, h25, c.x20, rfl, by ev [gE.res, hd, hsub], rfl, hd, by ev [gE.res, hd, hsub], frR rfl rfl _⟩

theorem gF_run {o : Own} {a b : Nat} {h0 : BitVec 64} {nd : Node} (hpc : s.pc = pcO 81) (c : Ctx o s) (h25 : s.getReg .x25 = h0) (h26 : s.getReg .x26 = BitVec.ofNat 64 a)
    (h27 : s.getReg .x27 = BitVec.ofNat 64 b) (h : NodeRegs s .x10 .x11 .x12 nd) :
    ∃ t, Steps signImage s 10 10 t ∧ t.pc = SG_PC_run_chain ∧ t.getReg .x1 = pcO 91 ∧ t.getReg .x13 = h0 ∧ t.getReg .x14 = BitVec.ofNat 64 (bgsWord1 o.pos 0 o.ow) ∧
      t.getReg .x15 = BitVec.ofNat 64 b ∧ t.getReg .x16 = BitVec.ofNat 64 a ∧ t.getReg .x17 = 1#64 ∧ Nd t 0x2000 nd ∧
      Fr [.x1, .x5, .x13, .x14, .x15, .x16, .x17] [(0x2000, 0x2000 + 24)] s t := by
  have hm := store3 (s := s) (t := gF.res.toState s) (a := 0x2000) (nd := nd) (fun _ => rfl) (by decide) rfl rfl rfl h.1 h.2.1 h.2.2
  exact ⟨gF.res.toState s, blk gF (by decide) hpc trivial, rfl, rfl, h25, c.x20, h27, h26, rfl, hm.1, SymState.regsPreserved rfl s _, hm.2⟩

theorem gH_run {o : Own} {h0 : BitVec 64} (hpc : s.pc = pcO 92) (c : Ctx o s) (h25 : s.getReg .x25 = h0) :
    ∃ t, Steps signImage s 6 6 t ∧ t.pc = SG_PC_run_chain ∧ t.getReg .x1 = pcO 98 ∧ t.getReg .x13 = h0 ∧ t.getReg .x14 = BitVec.ofNat 64 (bgsWord1 o.pos 0 o.ow) ∧
      t.getReg .x15 = BitVec.ofNat 64 0 ∧ t.getReg .x16 = BitVec.ofNat 64 19 ∧ t.getReg .x17 = 1#64 ∧ Fr [.x1, .x13, .x14, .x15, .x16, .x17] [] s t :=
  ⟨gH.res.toState s, blk gH (by decide) hpc trivial, rfl, rfl, h25, c.x20, rfl, rfl, rfl, frR rfl rfl _⟩

theorem gI_run {j : Nat} {nd : Node} (hpc : s.pc = pcO 98) (hj : j < 4) (h : NodeRegs s .x10 .x11 .x12 nd) (h24 : s.getReg .x24 = BitVec.ofNat 64 j) :
    ∃ t, Steps signImage s 10 10 t ∧ t.pc = (if j + 1 < 4 then pcO 58 else pcO 108) ∧ t.getReg .x24 = BitVec.ofNat 64 (j + 1) ∧
      Nd t (0x5c200 + 32 * j) nd ∧ Fr (.x24 :: callerClob) [(0x5c200 + 32 * j, 0x5c200 + 32 * j + 24)] s t := by
  have hm := store3 (s := s) (t := gI.res.toState s) (a := 0x5c200 + 32 * j) (nd := nd) (fun _ => rfl) (by omega)
    (by ev [h24, shl_nat, bv_ofNat_add]; congr 1; omega) (by ev [h24, shl_nat, bv_ofNat_add]; congr 1; omega)
    (by ev [h24, shl_nat, bv_ofNat_add]; congr 1; omega) h.1 h.2.1 h.2.2
  refine ⟨gI.res.toState s, blk gI (by decide) hpc ?_, ?_, ?_, hm.1, SymState.regsPreserved rfl s _, hm.2⟩
  · ev [gI.res, h24, shl_nat, bv_ofNat_add]
    refine ⟨?_, ?_, ?_⟩ <;> exact av8 (by omega) (by omega)
  · ev [gI.res, h24, bv_ofNat_add, ult_nat (show j + 1 < 2 ^ 64 by omega) (show 4 < 2 ^ 64 by omega), decide_eq_true_eq]
  · ev [gI.res, h24, bv_ofNat_add]

/-- Registers of the guard loop, and what one guard chain may write besides its end. -/
def gClob : List Reg := callerClob ++ [.x24, .x25, .x26, .x27]
def guR (o : Own) : List (Nat × Nat) := [hbR, if o.act then (0x2000, 0x2000 + 24) else hbR]

theorem guard_one {o : Own} (ok : o.Ok) (hr : o.r = 14) {j : Nat} {sd : Nat → Node} (hpc : s.pc = pcO 58) (c : Ctx o s) (hj : j < 4)
    (h24 : s.getReg .x24 = BitVec.ofNat 64 j) (hs : Seeds s o.ow sd) :
    Run s (ftsChainSaveM o.pos 14 o.ow 2 j (o.ds.getD 2 0) (sd j)) (485 + 1) 19 fun t b =>
      t.pc = pcO 98 ∧ NodeRegs t .x10 .x11 .x12 b.1 ∧ t.getReg .x24 = BitVec.ofNat 64 j ∧ Fr gClob (if o.act ∧ j = o.lf then guR o else [hbR]) s t ∧
        (o.act → j = o.lf → Nd t 0x2000 b.2) := by
  obtain ⟨t1, s1, p1, n1, a1, f1⟩ := gD_run hpc hj h24 hs
  have hlf : o.lf < 4 := by have h := ok.lf; rwa [hr] at h
  have he : o.ds.getD 2 0 ≤ 19 := by have h := ok.ds 2; rwa [hr] at h
  have hiff : BitVec.ofNat 64 j = s.getReg .x19 ↔ o.act = true ∧ j = o.lf := by
    rw [c.x19]
    cases o.act
    · simp only [Bool.false_eq_true, if_false, false_and, iff_false]
      rw [show (-1 : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 1) from rfl, ofNat_inj (by omega) (by omega)]; omega
    · simp only [if_true, true_and]; exact ofNat_inj (by omega) (by omega)
  have c1 : Ctx o t1 := c.frame ok f1 (by decide) (by simp [Sub])
  have sbh : Sub [hbR] (cWr o) := by simp [Sub, cWr]
  have a24 := (f1.1 .x24 (by decide)).trans h24
  by_cases hopen : o.act = true ∧ j = o.lf
  · rw [if_pos (hiff.mpr hopen)] at p1
    have hdig : t1.getMem 0x1250#64 = BitVec.ofNat 64 (o.ds.getD 2 0) := c1.dig 2 (by rw [hr]; decide)
    obtain ⟨t2, s2, p2, ra2, x13, x14, x15, x16, x17, x26, x27, f2⟩ := gE_run p1 c1 he hdig a1
    have n2 : NodeRegs t2 .x10 .x11 .x12 (sd j) := ⟨(f2.1 _ (by decide)).trans n1.1, (f2.1 _ (by decide)).trans n1.2.1, (f2.1 _ (by decide)).trans n1.2.2⟩
    have c2 : Ctx o t2 := c1.frame ok f2 (by decide) (by simp [Sub])
    rw [if_pos hopen]
    unfold ftsChainSaveM
    rw [show cap 14 2 = 19 from rfl]
    refine (Run.steps s1 le_rfl (Run.steps s2 le_rfl (Run.bind (chainCall p2 (R := pcO 81) (by rw [ra2]; decide) o.pos 14 o.ow 2 j 0 _ _ (by omega) n2 x13 x14 x15 x16 x17)
      (K' := 10 + (26 + 21 * o.ds.getD 2 0 + (1 + 0))) (B' := o.ds.getD 2 0 + 0) fun t3 mid h3 => ?_))).mono (by omega) (by omega) fun _ _ h => h
    obtain ⟨p3, n3, f3⟩ := h3
    have c3 : Ctx o t3 := c2.frame ok f3 (by decide) sbh
    obtain ⟨t4, s4, p4, ra4, y13, y14, y15, y16, y17, N4, f4⟩ := gF_run (h0 := packHdr0 0 KIND_BGS_GUARD 14 j 2 0 0) p3 c3 (by rw [f3.1 _ (by decide), f2.1 _ (by decide)]; exact a1)
      ((f3.1 _ (by decide)).trans x26) ((f3.1 _ (by decide)).trans x27) n3
    have n4 : NodeRegs t4 .x10 .x11 .x12 mid := ⟨(f4.1 _ (by decide)).trans n3.1, (f4.1 _ (by decide)).trans n3.2.1, (f4.1 _ (by decide)).trans n3.2.2⟩
    refine Run.steps s4 le_rfl (Run.bind (chainCall p4 (R := pcO 91) (by rw [ra4]; decide) o.pos 14 o.ow 2 j _ _ mid (by omega) n4 y13 y14 y15 y16 y17) fun t5 fin h5 => ?_)
    obtain ⟨p5, n5, f5⟩ := h5
    have hb : Sub [hbR] (guR o) := by simp [Sub, guR]
    have hcl : ∀ r ∈ callerClob, r ∈ gClob := by decide
    refine Run.steps (blk gG (by decide) p5 trivial) (by decide) (Run.ret ⟨rfl, n5, ?_, ((((f1.weaken (by decide) (by simp [Sub])).trans (f2.weaken (by decide) (by simp [Sub]))).trans
      (f3.weaken hcl hb)).trans (f4.weaken (by decide) (by simp [Sub, guR, hopen.1]))).trans ((f5.weaken hcl hb).trans (frR rfl rfl _)), fun _ _ => ?_⟩)
    · change t5.getReg .x24 = _
      rw [f5.1 _ (by decide), f4.1 _ (by decide), f3.1 _ (by decide), f2.1 _ (by decide)]; exact a24
    · exact (N4.frame f5.2 (by decide) (by simp)).frame (frR rfl rfl [] : Fr callerClob [] t5 (gG.res.toState t5)).2 (by decide) (by simp)
  · rw [if_neg (fun h => hopen (hiff.mp h))] at p1
    obtain ⟨t2, s2, p2, ra2, x13, x14, x15, x16, x17, f2⟩ := gH_run p1 c1 a1
    have n2 : NodeRegs t2 .x10 .x11 .x12 (sd j) := ⟨(f2.1 _ (by decide)).trans n1.1, (f2.1 _ (by decide)).trans n1.2.1, (f2.1 _ (by decide)).trans n1.2.2⟩
    rw [if_neg hopen]
    refine (Run.steps s1 le_rfl (Run.steps s2 le_rfl (chain_full he (chainCall p2 (R := pcO 98) (by rw [ra2]; decide) o.pos 14 o.ow 2 j 0 19 _ (by omega) n2
      x13 x14 x15 x16 x17)))).mono (by omega) le_rfl ?_
    rintro t ⟨b, m⟩ ⟨h1, h2, h3⟩
    exact ⟨h1, h2, by rw [h3.1 _ (by decide), f2.1 _ (by decide)]; exact a24,
      ((f1.weaken (by decide) (by simp [Sub])).trans (f2.weaken (by decide) (by simp [Sub]))).trans (h3.weaken (by decide) (Sub.refl _)), fun h h' => absurd ⟨h, h'⟩ hopen⟩

/-- What the last round writes before the climb. -/
def g14R (o : Own) : List (Nat × Nat) := [hbR, (0x5c200, 0x5c400), if o.act then (0x2000, 0x2000 + 24) else hbR]

theorem guards_run {o : Own} (ok : o.Ok) (hr : o.r = 14) {sd : Nat → Node} (hpc : s.pc = pcO 58) (c : Ctx o s) (h24 : s.getReg .x24 = BitVec.ofNat 64 0) (hs : Seeds s o.ow sd) :
    Run s (seqM (fun x => ftsChainSaveM o.pos 14 o.ow 2 x (o.ds.getD 2 0) (sd x)) 4 0) (4 * 496) (4 * 19) fun t as =>
      as.length = 4 ∧ t.pc = pcO 108 ∧ Fr gClob (g14R o) s t ∧ (Arr t 0x5c200 4 fun j => (as.getD j 0).1) ∧ (o.act → Nd t 0x2000 (as.getD o.lf 0).2) := by
  have hlf : o.lf < 4 := by have h := ok.lf; rwa [hr] at h
  have hF0 := ok.F0
  have hsub : Sub (g14R o) (cWr o) := by
    cases h : o.act <;> simp [Sub, g14R, cWr, h]
  have hsub1 : ∀ j, Sub (if o.act ∧ j = o.lf then guR o else [hbR]) (g14R o) := fun j => by split <;> simp [Sub, g14R, guR]
  refine (Run.seq (fun i as u => u.pc = (if i < 4 then pcO 58 else pcO 108) ∧ u.getReg .x24 = BitVec.ofNat 64 i ∧ Fr gClob (g14R o) s u ∧
    (Arr u 0x5c200 i fun j => (as.getD j 0).1) ∧ (o.act → o.lf < i → Nd u 0x2000 (as.getD o.lf 0).2)) ?_ ?_).mono le_rfl le_rfl ?_
  · rintro i as u hi hl ⟨hupc, hu24, hf, harr, hed⟩
    rw [if_pos hi] at hupc
    have hs' : Seeds u o.ow sd := by
      refine ⟨(hf.1 _ (by decide)).trans hs.1, hs.2.1, fun x hx => ?_⟩
      have hb : seedBase o.ow + 64 ≤ 0x619000 ∧ 0x611000 ≤ seedBase o.ow := by have := hs.2.1; unfold seedBase; omega
      have key : ∀ a, 0x611000 ≤ a → a < 0x619000 → u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a h1 h2 => mem_nat hf.2 (by omega) (by
        cases h : o.act <;> simp [g14R, h] <;> omega)
      exact ⟨(key _ (by omega) (by omega)).trans (hs.2.2 x hx).1, (key _ (by omega) (by omega)).trans (hs.2.2 x hx).2.1, (hs.2.2 x hx).2.2⟩
    refine (Run.andThen (c := 10) (guard_one ok hr hupc (c.frame ok hf (by decide) hsub) hi hu24 hs') ?_).mono (by omega) le_rfl fun _ _ h => h
    rintro t1 b ⟨p1, n1, q1, f1, e1⟩
    obtain ⟨t2, s2, p2, q2, N2, f2⟩ := gI_run p1 hi n1 q1
    refine ⟨t2, 10, le_rfl, s2, p2, q2, hf.trans ((f1.weaken (fun _ h => h) (hsub1 i)).trans (f2.weaken (by decide) ?_)), ?_, fun ha hs => ?_⟩
    · simp [Sub, g14R]; omega
    · have harr1 : Arr t1 0x5c200 i fun j => (as.getD j 0).1 := harr.frame f1.2 (by omega) (by
        cases h : o.act
        · simp
        · by_cases h' : i = o.lf <;> simp [guR, h, h'])
      exact harr1.push hl (by omega) N2 f2.2 (by simp)
    · have hend : ∀ r ∈ [(0x5c200 + 32 * i, 0x5c200 + 32 * i + 24)], 0x2000 + 24 ≤ r.1 ∨ r.2 ≤ 0x2000 := by simp; omega
      rw [getD_push]
      rcases (show o.lf < i ∨ i = o.lf by omega) with h | h
      · rw [if_pos (by omega)]
        refine ((hed ha h).frame f1.2 (by omega) ?_).frame f2.2 (by omega) hend
        rw [if_neg (by omega)]; simp
      · rw [if_neg (by omega), if_pos (by omega)]
        exact (e1 ha h).frame f2.2 (by omega) hend
  · exact ⟨by rw [if_pos (by omega)]; exact hpc, h24, Fr.refl _ _ _, fun j hj => absurd hj (by omega), fun _ h => absurd h (by omega)⟩
  · rintro t as ⟨hl, h1, _, h3, h4, h5⟩
    exact ⟨hl, by simpa using h1, h3, h4, fun h => h5 h hlf⟩

/-! ### Start of a level -/

bbo_block kA 144 4
bbo_block kC 149 2
bbo_block kD 151 3
bbo_block kE 153 1

theorem getByte_nat {A d : Nat} (hA : A % 8 = 0) (hd : d < 8) (h : A + d < 2 ^ 64) : s.getByte (BitVec.ofNat 64 (A + d)) = extractByte (s.getMem (BitVec.ofNat 64 A)) d := by
  have h1 : alignToDword (BitVec.ofNat 64 (A + d)) = BitVec.ofNat 64 A := by
    apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat, bv_ofNat_toNat_of_lt h, bv_ofNat_toNat_of_lt (by omega)]; omega
  have h2 : byteOffset (BitVec.ofNat 64 (A + d)) = d := by rw [byteOffset_eq, bv_ofNat_toNat_of_lt h]; omega
  rw [MachineState.getByte, h1, h2]

theorem xor1_nat {a : Nat} (ha : a < 2 ^ 63) : BitVec.ofNat 64 a ^^^ 1#64 = BitVec.ofNat 64 (a ^^^ 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_xor, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (lt_trans (Nat.xor_lt_two_pow ha (by decide)) (by decide))]; rfl

theorem level_start {o : Own} (ok : o.Ok) {d : Nat} (hpc : s.pc = pcO 144) (c : Ctx o s) (hd : d < roundL o.r)
    (h23 : s.getReg .x23 = BitVec.ofNat 64 (roundL o.r - 1 - d)) :
    ∃ t k c, k ≤ c ∧ c ≤ 10 ∧ Steps signImage s k c t ∧ t.pc = pcO 154 ∧ t.getReg .x24 = BitVec.ofNat 64 d ∧ t.getReg .x25 = BitVec.ofNat 64 (cap o.r d) ∧
      t.getReg .x26 = (if o.act then BitVec.ofNat 64 (o.sib d) else -1) ∧ t.getReg .x27 = BitVec.ofNat 64 0 ∧ Fr [.x5, .x24, .x25, .x26, .x27] [] s t := by
  have h1 := ok.r; have h2 := (shape o.r ok.r).1; have h3 := ok.F0; have h4 := ok.F1; have h5 := ok.F8; have h6 := ok.lf
  have h16 : 2 ^ roundL o.r ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) h2
  have hx24 : BitVec.ofNat 64 (roundL o.r) - BitVec.ofNat 64 (roundL o.r - 1 - d) + 18446744073709551615#64 = BitVec.ofNat 64 d := by
    rw [bv_ofNat_sub (by omega) (by omega), show roundL o.r - (roundL o.r - 1 - d) = d + 1 by omega]; exact bv_add_neg_one (by omega)
  -- row address
  have s1 := blk kA (by decide) hpc (by ev [kA.res, c.x2, bv_ofNat_add]; exact av8 (by omega) (by omega))
  have f1 : Fr [.x5, .x24, .x25, .x26, .x27] [] s (kA.res.toState s) := frR rfl rfl _
  have a5 : (kA.res.toState s).getReg .x5 = BitVec.ofNat 64 (0xfffd38 + 8 * o.r + d) := by
    ev [kA.res, c.x2, c.x21, h23, bv_ofNat_add, c.rowP]
    rw [BitVec.add_assoc, hx24, bv_ofNat_add]
  have a24 : (kA.res.toState s).getReg .x24 = BitVec.ofNat 64 d := by ev [kA.res, c.x21, h23, hx24]
  have p1 : (kA.res.toState s).pc = pcO 148 := rfl
  generalize kA.res.toState s = t1 at *
  -- the cap
  have ha5 : t1.getReg .x5 + signExtend12 0#12 = BitVec.ofNat 64 (0xfffd38 + 8 * o.r + d) := by rw [a5]; exact BitVec.add_zero _
  have s2 := Steps.of_lbu (image := signImage) (s := t1) (rd := .x25) (rs1 := .x5) (off := 0#12)
    (by rw [CodeAt.fetch_at codeAt_SG_bgs_build_owner 148 0x0002cc83#32 rfl t1 p1]; rfl) (by rw [ha5]; exact av1 (by omega))
  have hcap : (t1.getByte (t1.getReg .x5 + signExtend12 0#12)).zeroExtend 64 = BitVec.ofNat 64 (cap o.r d) := by
    rw [ha5, getByte_nat (by omega) (by omega) (by omega), f1.2 _ (by simp), c.row]; exact (row_facts o.r ok.r).1 d hd
  rw [hcap] at s2
  have f2 : Fr [.x5, .x24, .x25, .x26, .x27] [] t1 ((t1.setReg .x25 (BitVec.ofNat 64 (cap o.r d))).setPC (t1.pc + 4#64)) :=
    ⟨fun r hr => MachineState.getReg_setPC.trans (setReg_regsPreserved (by decide) _ _ r hr), fun _ _ => rfl⟩
  have b24 : ((t1.setReg .x25 (BitVec.ofNat 64 (cap o.r d))).setPC (t1.pc + 4#64)).getReg .x24 = BitVec.ofNat 64 d := a24
  have b25 : ((t1.setReg .x25 (BitVec.ofNat 64 (cap o.r d))).setPC (t1.pc + 4#64)).getReg .x25 = BitVec.ofNat 64 (cap o.r d) := rfl
  have p2 : ((t1.setReg .x25 (BitVec.ofNat 64 (cap o.r d))).setPC (t1.pc + 4#64)).pc = pcO 149 := by change t1.pc + 4#64 = _; rw [p1]; rfl
  generalize ((t1.setReg .x25 (BitVec.ofNat 64 (cap o.r d))).setPC (t1.pc + 4#64)) = t2 at *
  -- the sibling
  have f12 := f1.trans f2
  have s3 := blk kC (by decide) p2 trivial
  have f3 : Fr [.x5, .x24, .x25, .x26, .x27] [] t2 (kC.res.toState t2) := frR rfl rfl _
  have h19 : t2.getReg .x19 = if o.act then BitVec.ofNat 64 o.lf else -1 := (f12.1 _ (by decide)).trans c.x19
  have p3 : (kC.res.toState t2).pc = if o.act then pcO 151 else pcO 153 := by
    ev [kC.res, h19]
    cases o.act
    · rfl
    · have : ∀ n < 16, (BitVec.ofNat 64 n).slt 0#64 = false := by decide
      simp only [if_true]; rw [this _ (by omega)]; rfl
  cases hact : o.act
  · simp only [hact, Bool.false_eq_true, if_false] at p3 ⊢
    have s4 := blk kE (by decide) p3 trivial
    exact ⟨kE.res.toState (kC.res.toState t2), 8, 8, le_rfl, by decide, (((s1.trans s2).trans s3).trans s4).of_eq rfl rfl, rfl, b24, b25, rfl, rfl,
      (f12.trans f3).trans (frR rfl rfl _)⟩
  · simp only [hact, if_true] at p3 h19 ⊢
    have s4 := blk kD (by decide) p3 trivial
    have b23 : t2.getReg .x23 = BitVec.ofNat 64 (roundL o.r - 1 - d) := (f12.1 _ (by decide)).trans h23
    refine ⟨kD.res.toState (kC.res.toState t2), 10, 10, le_rfl, le_rfl, (((s1.trans s2).trans s3).trans s4).of_eq rfl rfl, rfl, b24, b25, ?_, rfl,
      (f12.trans f3).trans (frR rfl rfl _)⟩
    have e1 : (kC.res.toState t2).getReg .x19 = BitVec.ofNat 64 o.lf := h19
    have e2 : (kC.res.toState t2).getReg .x23 = BitVec.ofNat 64 (roundL o.r - 1 - d) := b23
    rw [Result.toState_getReg]
    simp only [kD.res, RegFile.get, E.eval, BinOp.eval, e1, e2]
    have hdv : o.lf / 2 ^ (roundL o.r - 1 - d) ≤ o.lf := Nat.div_le_self _ _
    rw [bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega), shr_nat _ (by omega), xor1_nat (by omega)]; rfl

/-! ### End of a level -/

bbo_block mA 212 3
bbo_block mB 52 1
bbo_block mD 53 1
bbo_block mE 54 2
bbo_block mF 56 1
bbo_block qA 255 2

def skipD (r : Nat) : Nat := if r = 0 then 2 else 0

theorem mid_run {o : Own} (ok : o.Ok) {d : Nat} (hpc : s.pc = pcO 212) (hd : d < roundL o.r)
    (hd' : skipD o.r ≤ d) (h8 : s.getReg .x8 = BitVec.ofNat 64 o.r)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 (2 ^ (d + 1))) (h24 : s.getReg .x24 = BitVec.ofNat 64 d) :
    ∃ t k, k ≤ 8 ∧ Steps signImage s k k t ∧ t.pc = (if d = skipD o.r then pcO 215 else pcO 225) ∧
      t.getReg .x22 = BitVec.ofNat 64 (2 ^ d) ∧ t.getReg .x27 = BitVec.ofNat 64 0 ∧ Fr [.x5,.x22,.x27] [] s t := by
  have h2 := (shape o.r ok.r).1
  have hs16 : 2 ^ (d + 1) ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) (by omega)
  have st := blk mA (by decide) hpc trivial
  have a22 : (mA.res.toState s).getReg .x22 = BitVec.ofNat 64 (2 ^ d) := by
    ev [mA.res, h22]; rw [shr_nat _ (by omega), pow_succ]; simp
  have su := blk mB (by decide) (s := mA.res.toState s) rfl trivial
  let u := mB.res.toState (mA.res.toState s)
  have pu : u.pc = if d = 0 then pcO 215 else pcO 53 := by
    unfold u; ev [mB.res, mA.res, h24]
    have : d < 4 := by omega
    clear * - this; revert d; decide +kernel
  have fu : Fr [.x5,.x22,.x27] [] s u := (frR (r := mA.res) rfl rfl _).trans (frR rfl rfl _)
  by_cases h : d = 0
  · rw [if_pos h] at pu
    exact ⟨_,4,by decide,st.trans su,by rw [if_pos (by omega)]; exact pu,a22,rfl,fu⟩
  rw [if_neg h] at pu
  have sv := blk mD (by decide) pu trivial
  let v := mD.res.toState u
  have pv : v.pc = if o.r = 0 then pcO 54 else pcO 225 := by
    have u8 : u.getReg .x8 = BitVec.ofNat 64 o.r := (fu.1 _ (by decide)).trans h8
    unfold v; ev [mD.res, u8]
    have hr := ok.r
    generalize o.r = r at *
    clear * - hr; revert r; decide +kernel
  have fv : Fr [.x5,.x22,.x27] [] s v := fu.trans (frR rfl rfl _)
  by_cases hr : o.r = 0
  · rw [if_pos hr] at pv
    have sw := blk mE (by decide) pv trivial
    let w := mE.res.toState v
    have pw : w.pc = if d = 2 then pcO 56 else pcO 225 := by
      have v24 : v.getReg .x24 = BitVec.ofNat 64 d := h24
      unfold w; ev [mE.res, v24]
      have : d < 4 := by omega
      clear * - this; revert d; decide +kernel
    have fw : Fr [.x5,.x22,.x27] [] s w := fv.trans (frR rfl rfl _)
    simp only [skipD,hr,if_true]
    by_cases he : d = 2
    · rw [if_pos he] at pw
      exact ⟨_,8,le_rfl,(((st.trans su).trans sv).trans sw).trans (blk mF (by decide) pw trivial),
        by rw [if_pos he]; rfl,a22,rfl,fw.trans (frR rfl rfl _)⟩
    · exact ⟨_,7,by decide,((st.trans su).trans sv).trans sw,by simpa only [if_neg he] using pw,a22,rfl,fw⟩
  · rw [if_neg hr] at pv
    exact ⟨_,5,by decide,(st.trans su).trans sv,by rw [skipD,if_neg hr,if_neg h]; exact pv,a22,rfl,fv⟩

/-- Next level. -/
theorem qA_run {n : Nat} (hpc : s.pc = pcO 255) (h23 : s.getReg .x23 = BitVec.ofNat 64 n) :
    ∃ t, Steps signImage s 2 2 t ∧ t.pc = pcO 144 ∧ t.getReg .x23 = BitVec.ofNat 64 (n + 1) ∧ Fr [.x23] [] s t :=
  ⟨qA.res.toState s, blk qA (by decide) hpc trivial, rfl, by ev [qA.res, h23, bv_ofNat_add], frR rfl rfl _⟩

/-! ### The climb -/

/-- Cost of `d` levels. -/
def climbK (r : Nat) : Nat → Nat
  | 0 => 0
  | d + 1 => 10 + (2 ^ (d + 1) * (105 + 21 * cap r d) + (8 + (2 ^ d * 68 + (12 + climbK r d))))
def climbB (r : Nat) : Nat → Nat
  | 0 => 0
  | d + 1 => 2 ^ (d + 1) * cap r d + (if d = skipD r then 0 else 2 ^ d + climbB r d)

/-- What `d` levels may write. -/
def climbW (o : Own) (d : Nat) : List (Nat × Nat) :=
  [hbR, (0x5c200, 0x5c600), (o.F + 120, o.F + 144), if o.act then (o.slot (skipD o.r), o.slot 0 + 32 * d) else hbR, (o.dst + 32, o.dst + 56)]

/-- State before the last copy. -/
structure TopAt (o : Own) (s t : MachineState) (d : Nat) (x : List Node × List Node) : Prop where
  pc : t.pc = pcO 215
  fr : Fr cClob (climbW o d) s t
  count : t.getReg .x22 = BitVec.ofNat 64 (ownerPairs o.r)
  arr : Arr t 0x5c400 (2 * ownerPairs o.r) fun j => x.1.getD j 0
  len : x.2.length = d - skipD o.r
  eds : o.act → ∀ e < d - skipD o.r, Nd t (o.slot (skipD o.r + e)) (x.2.getD e 0)

theorem slot_eq (o : Own) (d : Nat) : o.slot d = o.slot 0 + 32 * d := by unfold Own.slot slotA; omega

/-- The list of chain ends is the list of first components. -/
theorem getD_fst (ch : List (Node × Node)) (j : Nat) : (ch.map Prod.fst).getD j 0 = (ch.getD j 0).1 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases ch[j]? <;> rfl

theorem subW1 (o : Own) (d : Nat) (hs : skipD o.r ≤ d) : Sub (endR :: edR o d) (climbW o (d + 1)) := by
  intro r hr
  simp only [edR, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact ⟨(0x5c200, 0x5c600), by simp [climbW], by simp, by simp⟩
  · exact ⟨hbR, by simp [climbW], le_rfl, le_rfl⟩
  · exact ⟨(o.F + 120, o.F + 144), by simp [climbW], le_rfl, le_rfl⟩
  · have := slot_eq o d; have h0 := slot_eq o (skipD o.r)
    cases h : o.act
    · exact ⟨hbR, by simp [climbW], le_rfl, le_rfl⟩
    · exact ⟨(o.slot (skipD o.r), o.slot 0 + 32 * (d + 1)), by simp [climbW, h], by simp only [if_true]; omega, by simp only [if_true]; omega⟩

theorem subW2 (o : Own) (d : Nat) : Sub (climbW o d) (climbW o (d + 1)) := by
  intro r hr
  simp only [climbW, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact ⟨hbR, by simp [climbW], le_rfl, le_rfl⟩
  · exact ⟨_, by simp [climbW], le_rfl, le_rfl⟩
  · exact ⟨(o.F + 120, o.F + 144), by simp [climbW], le_rfl, le_rfl⟩
  · cases h : o.act
    · exact ⟨hbR, by simp [climbW], le_rfl, le_rfl⟩
    · exact ⟨(o.slot (skipD o.r), o.slot 0 + 32 * (d + 1)), by simp [climbW, h], by simp, by simp only [if_true]; omega⟩
  · exact ⟨_, by simp only [climbW, List.mem_cons]; simp, le_rfl, le_rfl⟩

/-- The edge of level `d` stays while the levels below run. -/
theorem slot_out {o : Own} (ok : o.Ok) {d : Nat} (hd : d < roundL o.r) : ∀ r ∈ climbW o d, o.slot d + 24 ≤ r.1 ∨ r.2 ≤ o.slot d := by
  have h1 := ok.slot_le hd; have h2 := slot_eq o d; have h3 := ok.F0; have h4 := ok.d0
  intro r hr
  simp only [climbW, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · right; simp only; omega
  · left; simp only; omega
  · left; simp only; omega
  · right; split <;> simp only <;> omega
  · left; simp only; omega

theorem climb_step {o : Own} (ok : o.Ok) (d : Nat)
    (ih : ∀ e, d = e + 1 → skipD o.r ≤ e → ∀ (cur : List Node) (s : MachineState), s.pc = pcO 144 → Ctx o s →
      s.getReg .x22 = BitVec.ofNat 64 (2 ^ d) → s.getReg .x23 = BitVec.ofNat 64 (roundL o.r - d) → (Arr s 0x5c200 (2 ^ d) fun j => cur.getD j 0) →
      Run s (ftsClimbM o.pos o.r o.ow o.lf o.ds d cur) (climbK o.r d) (climbB o.r d) fun t x => TopAt o s t d x)
    (cur : List Node) (hs : skipD o.r ≤ d) (hd : d < roundL o.r) (hpc : s.pc = pcO 144) (c : Ctx o s)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 (2 ^ (d + 1))) (h23 : s.getReg .x23 = BitVec.ofNat 64 (roundL o.r - 1 - d)) (hcur : Arr s 0x5c200 (2 ^ (d + 1)) fun j => cur.getD j 0) :
    Run s (ftsClimbM o.pos o.r o.ow o.lf o.ds (d + 1) cur) (climbK o.r (d + 1)) (climbB o.r (d + 1)) fun t x => TopAt o s t (d + 1) x := by
  have hsm := ok.slot_le hd; have hF0 := ok.F0; have hF1 := ok.F1; have hd0 := ok.d0; have hd1 := ok.d1
  have hL := (shape o.r ok.r).1
  have hs16 : 2 ^ (d + 1) ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) (by omega)
  have h2d : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ]; omega
  have hW1 := subW1 o d hs
  have hW0 : Sub [] (climbW o (d + 1)) := by simp [Sub]
  have hW3 : Sub [hbR, (0x5c200, 0x5c400)] (climbW o (d + 1)) := by simp [Sub, climbW]
  have hcw : Sub (endR :: edR o d) (cWr o) := by
    intro r hr
    simp only [edR, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨(0x5c200, 0x5c600), by simp [cWr], by simp, by simp⟩
    · exact ⟨hbR, by simp [cWr], le_rfl, le_rfl⟩
    · exact ⟨(o.F + 120, o.F + 144), by simp [cWr], le_rfl, le_rfl⟩
    · split
      · exact ⟨(0x2000, 0x2600), by simp [cWr], by simp only; omega, by simp only; omega⟩
      · exact ⟨hbR, by simp [cWr], le_rfl, le_rfl⟩
  obtain ⟨t1, k1, c1, hk1, hc1, s1, p1, a24, a25, a26, a27, f1⟩ := level_start ok hpc c hd h23
  have C1 : Ctx o t1 := c.frame ok f1 (by decide) (by simp [Sub])
  rw [ftsClimbM]
  refine (Run.steps s1 hk1 (Run.bind (chains_run ok p1 C1 hd ((f1.1 _ (by decide)).trans h22) a24 a25 a26 a27 (hcur.frame f1.2 (by omega) (by simp)))
    (K' := 8 + (2 ^ d * 68 + (12 + climbK o.r d))) (B' := if d = skipD o.r then 0 else 2 ^ d + climbB o.r d) fun t2 ch h2 => ?_)).mono (by rw [climbK]; omega) le_rfl fun _ _ h => h
  obtain ⟨_, p2, f2, e2, ed2⟩ := h2
  have C2 : Ctx o t2 := C1.frame ok f2 (by decide) hcw
  obtain ⟨t3, k3, hk3, s3, p3, b22, b27, f3⟩ := mid_run ok p2 hd hs C2.x8 (by rw [f2.1 _ (by decide), f1.1 _ (by decide)]; exact h22) ((f2.1 _ (by decide)).trans a24)
  have C3 : Ctx o t3 := C2.frame ok f3 (by decide) (by simp [Sub])
  have F3 : Fr cClob (climbW o (d + 1)) s t3 := ((f1.weaken (by decide) hW0).trans (f2.weaken (by decide) hW1)).trans (f3.weaken (by decide) hW0)
  have ed3 : o.act → Nd t3 (o.slot d) (ch.getD (o.sib d) 0).2 := fun h => (ed2 h).frame f3.2 (by omega) (by simp)
  have e3 : Arr t3 0x5c400 (2 ^ (d + 1)) fun j => (ch.map Prod.fst).getD j 0 := fun j hj => by
    simp only [getD_fst]; exact (e2.frame f3.2 (by omega) (by simp)) j hj
  refine (Run.steps s3 le_rfl ?_).mono (K := k3 + (2 ^ d * 68 + (12 + climbK o.r d))) (by omega) le_rfl fun _ _ h => h
  have stop : (d = 0 ∨ o.r = 0 ∧ d = 2) ↔ d = skipD o.r := by unfold skipD at *; split_ifs at * <;> omega
  by_cases h : d = skipD o.r
  · rw [if_pos h] at p3
    simp only [if_pos (stop.mpr h), if_pos h]
    have count : 2 ^ d = ownerPairs o.r := by rw [h]; unfold skipD ownerPairs; split <;> rfl
    rw [h2d, count] at e3
    rw [count] at b22
    refine (Run.ret ⟨p3,F3,b22,e3,by simp [h],fun ha e he => ?_⟩).mono (Nat.zero_le _) le_rfl fun _ _ h => h
    obtain rfl : e = 0 := by omega
    rw [Nat.add_zero, ← h]
    exact ed3 ha
  · rw [if_neg h] at p3
    simp only [if_neg (mt stop.mp h), if_neg h]
    refine (Run.bind (nodes_run ok p3 C3 hd b22 (by rw [f3.1 _ (by decide), f2.1 _ (by decide)]; exact a24) b27 e3) (K' := 12 + climbK o.r d) (B' := climbB o.r d)
      fun t4 nxt h4 => ?_).mono le_rfl (by omega) fun _ _ h => h
    obtain ⟨_, p4, f4, e4⟩ := h4
    have C4 : Ctx o t4 := C3.frame ok f4 (by decide) (by simp [Sub, cWr])
    obtain ⟨t5, s5, p5, a23, f5⟩ := qA_run p4 (by rw [f4.1 _ (by decide), f3.1 _ (by decide), f2.1 _ (by decide), f1.1 _ (by decide)]; exact h23)
    rw [show roundL o.r - 1 - d + 1 = roundL o.r - d by omega] at a23
    have C5 : Ctx o t5 := C4.frame ok f5 (by decide) (by simp [Sub])
    have F5 : Fr cClob (climbW o (d + 1)) s t5 := (F3.trans (f4.weaken (by decide) hW3)).trans (f5.weaken (by decide) hW0)
    have ed5 : o.act → Nd t5 (o.slot d) (ch.getD (o.sib d) 0).2 := fun h => ((ed3 h).frame f4.2 (by omega) (by simp; omega)).frame f5.2 (by omega) (by simp)
    have e5 := e4.frame f5.2 (by omega) (by simp)
    refine (Run.steps s5 le_rfl (Run.bind (ih (d - 1) (by omega) (by omega) nxt t5 p5 C5 (by rw [f5.1 _ (by decide), f4.1 _ (by decide)]; exact b22) a23 e5) (K' := 0) (B' := 0)
      fun t6 x h6 => Run.ret ?_)).mono (by omega) le_rfl fun _ _ h => h
    refine ⟨h6.pc, F5.trans (h6.fr.weaken (fun _ h => h) (subW2 o d)), h6.count, h6.arr, by simp only [List.length_append, List.length_singleton,h6.len]; omega, fun ha e he => ?_⟩
    simp only [getD_push, h6.len]
    rcases (show e < d - skipD o.r ∨ e = d - skipD o.r by omega) with he' | rfl
    · rw [if_pos he']; exact h6.eds ha e he'
    · rw [if_neg (by omega), if_pos rfl, Nat.add_sub_of_le hs]
      exact (ed5 ha).frame h6.fr.2 (by omega) (slot_out ok hd)

theorem climb_run {o : Own} (ok : o.Ok) : ∀ (d : Nat) (cur : List Node) (s : MachineState), skipD o.r ≤ d → d < roundL o.r → s.pc = pcO 144 → Ctx o s →
    s.getReg .x22 = BitVec.ofNat 64 (2 ^ (d + 1)) → s.getReg .x23 = BitVec.ofNat 64 (roundL o.r - 1 - d) → (Arr s 0x5c200 (2 ^ (d + 1)) fun j => cur.getD j 0) →
    Run s (ftsClimbM o.pos o.r o.ow o.lf o.ds (d + 1) cur) (climbK o.r (d + 1)) (climbB o.r (d + 1)) fun t x => TopAt o s t (d + 1) x
  | 0, cur, _, hs, hd, hpc, c, h22, h23, hcur => climb_step ok 0 (fun e he => by omega) cur hs hd hpc c h22 h23 hcur
  | d + 1, cur, _, hs, hd, hpc, c, h22, h23, hcur => climb_step ok (d + 1) (fun e he he' cur s hpc c h22 h23 hcur => by
      refine climb_run ok d cur s (by omega) (by omega) hpc c h22 ?_ hcur
      rw [h23]; congr 1; omega) cur hs hd hpc c h22 h23 hcur

/-- Stack slots of the saved registers. -/
def savedL : List (Nat × Reg) := [(0, .x1), (8, .x8), (16, .x9), (24, .x18), (32, .x19), (40, .x20), (48, .x21), (56, .x22), (64, .x23), (72, .x24), (80, .x25),
  (88, .x26), (96, .x27)]

/-- The registers of `s` are saved at `F`. -/
def Saved (s : MachineState) (F : Nat) (t : MachineState) : Prop := ∀ q ∈ savedL, t.getMem (BitVec.ofNat 64 (F + q.1)) = s.getReg q.2

theorem wrap144 {F n : Nat} (h : 18446744073709551472 ≤ n) (h' : n < 18446744073709551616) :
    BitVec.ofNat 64 (F + 144) + BitVec.ofNat 64 n = BitVec.ofNat 64 (F + (n - 18446744073709551472)) := by
  apply BitVec.eq_of_toNat_eq; rw [bv_ofNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega

theorem off_inj {F a b : Nat} (hF : F + 144 ≤ 2 ^ 63) (ha : a < 144) (hb : b < 144) : BitVec.ofNat 64 (F + a) = BitVec.ofNat 64 (F + b) ↔ a = b := by
  rw [ofNat_inj (by omega) (by omega)]; omega

bbo_block eA 0 19
bbo_block eB 19 13
bbo_block eC 257 7
shrincs_block eD := symRun {} CODE_restore SG_PC_restore 40

theorem eA_run {F dst : Nat} (hpc : s.pc = pcO 0) (hF8 : F % 8 = 0) (hF1 : F + 144 ≤ 0x1000000) (h2 : s.getReg .x2 = BitVec.ofNat 64 (F + 144))
    (h14 : s.getReg .x14 = BitVec.ofNat 64 dst) :
    ∃ t, Steps signImage s 19 19 t ∧ t.pc = pcO 19 ∧ t.getReg .x2 = BitVec.ofNat 64 F ∧ t.getReg .x8 = s.getReg .x10 ∧ t.getReg .x9 = s.getReg .x11 ∧
      t.getReg .x18 = s.getReg .x12 ∧ t.getReg .x19 = s.getReg .x13 ∧ t.getReg .x3 = s.getReg .x3 ∧ t.getReg .x4 = s.getReg .x4 ∧ Saved s F t ∧
      t.getMem (BitVec.ofNat 64 (F + 104)) = BitVec.ofNat 64 dst ∧ MemEqOutside [(F, F + 112)] s t := by
  have hF : F + 144 ≤ 2 ^ 63 := by omega
  have hm : ∀ x, (eA.res.toState s).getMem x = memEval s eA.res.st.mem x := fun _ => rfl
  refine ⟨eA.res.toState s, blk eA (by decide) hpc ?_, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · ev [eA.res, h2, wrap144, Nat.reduceSub, Nat.reduceLeDiff, Nat.reduceLT, Nat.add_zero]
    repeat' apply And.intro
    all_goals exact av8 (by omega) (by omega)
  · ev [eA.res, h2, wrap144, Nat.reduceSub, Nat.reduceLeDiff, Nat.reduceLT, Nat.add_zero]
  · intro q hq
    simp only [savedL, List.mem_cons, List.not_mem_nil, or_false] at hq
    rw [hm]
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [eA.res, memEval, Addr.eval, E.eval, h2, wrap144, Nat.reduceSub, Nat.reduceLeDiff, Nat.reduceLT, off_inj hF, Nat.reduceEqDiff, if_true, if_false]
  · rw [hm]
    simp only [eA.res, memEval, Addr.eval, E.eval, h2, h14, wrap144, Nat.reduceSub, Nat.reduceLeDiff, Nat.reduceLT, off_inj hF, Nat.reduceEqDiff, if_true, if_false]
  · refine SymState.memEqOutside s _ fun kv hkv a ha => ?_
    have h0 := ha _ (List.mem_singleton.mpr rfl)
    have hn : ∀ k, k < 112 → a ≠ BitVec.ofNat 64 (F + k) := by
      rintro k hk rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at h0; simp only at h0; omega
    simp only [eA.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Addr.eval, E.eval, h2, wrap144, Nat.reduceSub, Nat.reduceLeDiff, Nat.reduceLT] <;> exact hn _ (by decide)

theorem eB_run {F r ow pos : Nat} (hpc : s.pc = pcO 19) (hF8 : F % 8 = 0) (hF0 : 0x200000 ≤ F) (hF1 : F + 144 ≤ 0xfffa70) (hr : r < 15) (how : ow < 2 ^ 16) (hp : pos < 2 ^ 40)
    (h2 : s.getReg .x2 = BitVec.ofNat 64 F) (h8 : s.getReg .x8 = BitVec.ofNat 64 r) (h9 : s.getReg .x9 = BitVec.ofNat 64 ow)
    (hpos : s.getMem 0x10e0#64 = BitVec.ofNat 64 pos) (hrow : s.getMem (BitVec.ofNat 64 (0xfffd38 + 8 * r)) = rowW r) :
    ∃ t, Steps signImage s 13 13 t ∧ t.pc = (if r = 14 then pcO 32 else pcO 110) ∧ t.getReg .x20 = BitVec.ofNat 64 (bgsWord1 pos 0 ow) ∧
      (r ≠ 14 → t.getReg .x21 = BitVec.ofNat 64 (roundL r)) ∧ t.getMem (BitVec.ofNat 64 (F + 112)) = BitVec.ofNat 64 (0xfffd38 + 8 * r) ∧
      Fr [.x5, .x6, .x7, .x20, .x21] [(F + 112, F + 120)] s t := by
  have hA : r * 8 + 0xfffd38 = 0xfffd38 + 8 * r := by omega
  have hw : BitVec.ofNat 64 pos ||| BitVec.ofNat 64 ow <<< 48 = BitVec.ofNat 64 (bgsWord1 pos 0 ow) := by
    rw [bv_or_shift_eq_add (by omega) (by decide) (by omega)]; congr 1; unfold bgsWord1; omega
  have hm : ∀ x, (eB.res.toState s).getMem x = if x = BitVec.ofNat 64 (F + 112) then BitVec.ofNat 64 (0xfffd38 + 8 * r) else s.getMem x := fun x => by
    rw [Result.toState_getMem]; ev [eB.res, memEval, h2, h8, shl_nat, bv_ofNat_add, hA]
  refine ⟨eB.res.toState s, blk eB (by decide) hpc ?_, ?_, ?_, fun h14 => ?_, by rw [hm, if_pos rfl], SymState.regsPreserved rfl s _, fun x hx => ?_⟩
  · ev [eB.res, h2, h8, shl_nat, bv_ofNat_add]
    repeat' apply And.intro
    all_goals first | omega | (rw [Ne, ofNat_inj (by omega) (by omega)]; omega) | exact av1 (by omega) | exact av8 (by omega) (by omega)
  · ev [eB.res, h8]
    by_cases h : r = 14
    · subst h; rfl
    · rw [if_neg h, if_pos (by simpa using fun e => h ((ofNat_inj (a := r) (b := 14) (by omega) (by omega)).mp e))]; rfl
  · ev [eB.res, h9, hpos]; exact hw
  · ev [eB.res, h8, shl_nat, bv_ofNat_add, hA, hrow]; exact (row_facts r hr).2.1 h14
  · have hx := hx _ (List.mem_singleton.mpr rfl)
    rw [hm, if_neg]
    rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at hx; simp only at hx; omega

bbo_block outInit 215 5
bbo_block outNext 220 4
bbo_block outDone 224 1
bbo_block outStack 43 2
bbo_block outJ 264 1

theorem copy_one {p dst n : Nat} {nd : Node} (hpc : s.pc = pcO 257)
    (h5 : s.getReg .x5 = BitVec.ofNat 64 p) (h29 : s.getReg .x29 = BitVec.ofNat 64 dst)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 (n+1)) (hn : n < 8)
    (hp8 : p % 8 = 0) (hp : p + 24 ≤ 0x5c600) (hd8 : dst % 8 = 0) (hd : dst + 24 ≤ 0xd0000) (hnod : Nd s p nd) :
    ∃ t, Steps signImage s 11 11 t ∧ t.pc = (if n = 0 then pcO 224 else pcO 257) ∧
      t.getReg .x5 = BitVec.ofNat 64 (p + 32) ∧ t.getReg .x29 = BitVec.ofNat 64 (dst + 32) ∧
      t.getReg .x22 = BitVec.ofNat 64 n ∧ Nd t dst nd ∧ Fr cClob [(dst,dst+24)] s t := by
  have hm := store3 (s := s) (t := eC.res.toState s) (a := dst) (nd := nd) (fun _ => rfl) (by omega)
    (by ev [h29]; simp) (by ev [h29, bv_ofNat_add]) (by ev [h29, bv_ofNat_add])
    (by ev [h5]; exact hnod.1) (by ev [h5, bv_ofNat_add]; exact hnod.2.1) (by ev [h5, bv_ofNat_add]; exact hnod.2.2)
  have st := blk eC (by decide) hpc (by
    ev [eC.res, h5, h29, bv_ofNat_add, BitVec.add_zero]
    repeat' apply And.intro
    all_goals exact av8 (by omega) (by omega))
  have su := blk outNext (by decide) (s := eC.res.toState s) rfl trivial
  have ft : Fr cClob [(dst,dst+24)] s (eC.res.toState s) := ⟨SymState.regsPreserved rfl _ _,hm.2⟩
  have fu : Fr cClob [] (eC.res.toState s) (outNext.res.toState (eC.res.toState s)) := frR rfl rfl _
  refine ⟨_,st.trans su,?_,?_,?_,?_,hm.1.frame fu.2 (by omega) (by simp),ft.trans (fu.weaken (fun _ h => h) (by simp [Sub]))⟩
  · ev [outNext.res,eC.res,h22]
    clear * - hn; revert n; decide +kernel
  · ev [outNext.res,eC.res,h5,bv_ofNat_add]
  · ev [outNext.res,eC.res,h29,bv_ofNat_add]
  · ev [outNext.res,eC.res,h22]
    clear * - hn; revert n; decide +kernel

theorem copy_all {o : Own} (ok : o.Ok) {xs : List Node} (hpc : s.pc = pcO 215) (h2 : s.getReg .x2 = BitVec.ofNat 64 o.F) (hout : s.getMem (BitVec.ofNat 64 (o.F+104)) = BitVec.ofNat 64 o.dst)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 (ownerPairs o.r))
    (arr : Arr s 0x5c400 (2 * ownerPairs o.r) fun j => xs.getD j 0) :
    ∃ t, Steps signImage s (5 + 2 * ownerPairs o.r * 11) (5 + 2 * ownerPairs o.r * 11) t ∧
      t.pc = pcO 224 ∧ Fr cClob [(o.dst, o.dst + 64 * ownerPairs o.r)] s t ∧
      Arr t o.dst (2 * ownerPairs o.r) fun j => xs.getD j 0 := by
  let N := 2 * ownerPairs o.r
  have hn : N = 2 ∨ N = 8 := by unfold N ownerPairs; split <;> decide
  have h8 := ok.F8; have hF := ok.F1; have hd0 := ok.d0; have hd1 := ok.d1; have hd8 := ok.d8
  have st := blk outInit (by decide) hpc (by
    ev [outInit.res,h2,bv_ofNat_add]
    exact av8 (by omega) (by omega))
  have loop : ∀ i ≤ N, ∃ t, Steps signImage s (5+i*11) (5+i*11) t ∧
      t.pc = (if i = N then pcO 224 else pcO 257) ∧
      t.getReg .x5 = BitVec.ofNat 64 (0x5c400 + 32*i) ∧
      t.getReg .x29 = BitVec.ofNat 64 (o.dst + 32*i) ∧
      t.getReg .x22 = BitVec.ofNat 64 (N-i) ∧
      Fr cClob [(o.dst,o.dst+32*N)] s t ∧ Arr t o.dst i fun j => xs.getD j 0 := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨_,st,by rw [if_neg (by omega)]; rfl,rfl,?_,?_,frR rfl rfl _,fun _ hj => by omega⟩
      · ev [outInit.res,h2,bv_ofNat_add,hout,Nat.mul_zero,Nat.add_zero]
      · ev [outInit.res,h22,shl_nat,Nat.sub_zero,N,mul_comm]
    | succ i ih =>
      intro hi
      obtain ⟨u,su,pu,u5,u29,u22,fu,au⟩ := ih (by omega)
      rw [if_neg (by omega)] at pu
      rw [show N-i = N-(i+1)+1 by omega] at u22
      have hu := (arr i hi).frame fu.2 (by omega) (by simp; omega)
      obtain ⟨v,sv,pv,v5,v29,v22,nv,fv⟩ := copy_one pu u5 u29 u22 (by omega) (by omega) (by omega) (by omega) (by omega) hu
      refine ⟨v,(su.trans sv).of_eq (by omega) (by omega),?_,?_,?_,v22,fu.trans (fv.weaken (fun _ h => h) (by simp [Sub]; omega)),?_⟩
      · rw [pv]; split_ifs <;> first | rfl | omega
      · rw [v5]; congr 1
      · rw [v29]; congr 1
      · intro j hj
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
        · exact (au j h).frame fv.2 (by omega) (by simp; omega)
        · exact nv
  obtain ⟨u,su,pu,_,_,_,fu,au⟩ := loop N le_rfl
  rw [if_pos rfl] at pu
  rw [show 32*N = 64*ownerPairs o.r by unfold N; omega] at fu
  exact ⟨u,su,pu,fu,au⟩

theorem end_run {u : MachineState} {F : Nat} (hpc : u.pc = pcO 224) (hF8 : F % 8 = 0) (hF1 : F + 144 ≤ 0x1000000)
    (h2 : u.getReg .x2 = BitVec.ofNat 64 F) (hs : Saved s F u) :
    ∃ t, Steps signImage u 19 19 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x2 = BitVec.ofNat 64 (F + 144) ∧ t.getReg .x3 = u.getReg .x3 ∧
      t.getReg .x4 = u.getReg .x4 ∧ (∀ q ∈ savedL, t.getReg q.2 = s.getReg q.2) ∧ MemEqOutside [] u t := by
  have a := blk outDone (by decide) hpc trivial
  have b := blk outStack (by decide) (s := outDone.res.toState u) rfl trivial
  have d := blk outJ (by decide) (s := outStack.res.toState (outDone.res.toState u)) rfl trivial
  let v := outJ.res.toState (outStack.res.toState (outDone.res.toState u))
  have v2 : v.getReg .x2 = BitVec.ofNat 64 F := h2
  have v5 : v.getReg .x5 = BitVec.ofNat 64 (F + 144) := by
    unfold v; ev [outJ.res,outStack.res,outDone.res,h2,bv_ofNat_add]
  have s2 := symRun_sound eD codeAt_SG_restore v rfl (by
    ev [eD.res, v2, bv_ofNat_add, BitVec.add_zero]
    repeat' apply And.intro
    all_goals exact av8 (by omega) (by omega))
  refine ⟨_,((a.trans b).trans d).trans s2,?_,v5,rfl,rfl,fun q hq => ?_,fun _ _ => rfl⟩
  · ev [eD.res, v2]
    have h := hs (0, .x1) (by decide)
    simp only [Nat.add_zero] at h
    exact congrArg (· &&& ~~~1#64) h
  · have h : v.getMem (BitVec.ofNat 64 (F + q.1)) = s.getReg q.2 := hs q hq
    simp only [savedL, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      ev [eD.res, v2, bv_ofNat_add] <;> exact h

bbo_block iA 110 5
bbo_block iB 142 2
bbo_block iC 143 1
bbo_block iZ 32 1

/-- Registers that the leaves change, and what they may write. -/
def lClob : List Reg := .x21 :: cClob
def leafW (o : Own) : List (Nat × Nat) := [hbR, prfR, (0x5c200, 0x5c400), if o.act ∧ o.r = 14 then (0x2000, 0x2000 + 24) else hbR]

/-- State between the leaves and the climb. -/
structure LeavesAt (o : Own) (s t : MachineState) (lv : List (Node × Node)) : Prop where
  pc : t.pc = pcO 144
  ctx : Ctx o t
  x22 : t.getReg .x22 = BitVec.ofNat 64 (2 ^ roundL o.r)
  x23 : t.getReg .x23 = BitVec.ofNat 64 0
  fr : Fr lClob (leafW o) s t
  arr : Arr t 0x5c200 (2 ^ roundL o.r) fun j => (lv.getD j 0).1
  guard : o.act → o.r = 14 → Nd t 0x2000 (lv.getD o.lf 0).2

def leafB (r : Nat) : Nat := if r = 14 then 76 else if 1 ≤ r then 0 else 2 ^ roundL r
def leafK (r : Nat) : Nat := if r = 14 then 2100 else 1200

theorem row_frame {r : Nat} {mg : List (List Node)} {rs : List (Nat × Nat)}
    (hmg : mg.length ≤ 1024) (row : RowAt s r mg) (hm : MemEqOutside rs s t) (hf : ∀ a ∈ rs, 0xf0000 ≤ a.1 ∨ a.2 ≤ 0xb0000) :
    RowAt t r mg := by
  intro hl hh i hi j hj
  exact nd_iff.mpr ((nd_iff.mp (row hl hh i hi j hj)).frame hm (by omega) fun a ha => by have := hf a ha; omega)

theorem child_eq {r ow x : Nat} (hr : r < 14) (hx : x < 2 ^ roundL r) : child r ow x = ow * 2 ^ roundL r % 512 + x := by
  unfold child
  rcases (show roundL r = 4 ∨ roundL r = 3 by unfold roundL; split_ifs <;> simp) with h | h <;> rw [h] at hx ⊢ <;> omega

/- Rounds 0 to 13. -/
theorem leavesA {o : Own} {mg : List (List Node)} (row : RowAt s o.r mg) (ok : o.Ok) (hr : o.r ≠ 14) {src : Nat} {tops : List (Node × Node)} (seed : List Node) {U : Nat} (hlen : mg.length = smGroups U o.r) (howU : o.ow < nOwners U o.r) (hu : U = 16 ∨ U = 32 ∨ U = 64) (hpc : s.pc = pcO 110) (c : Ctx o s)
    (how : o.ow < 512) (h9 : s.getReg .x9 = BitVec.ofNat 64 o.ow) (h18 : s.getReg .x18 = BitVec.ofNat 64 src) (hs8 : src % 8 = 0) (hlo : 0xa0000 ≤ src) (hhi : src + 0x8000 ≤ 0xb0000)
    (ht : ∀ x < 2 ^ roundL o.r, Nd s (src + 64 * child o.r o.ow x) (tops.getD (child o.r o.ow x) 0).1 ∧ Nd s (src + 64 * child o.r o.ow x + 32) (tops.getD (child o.r o.ow x) 0).2) :
    Run s (ftsLeavesM seed o.pos o.r o.ow tops mg (o.ds.getD 2 0)) (leafK o.r) (leafB o.r) (LeavesAt o s) := by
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
  refine (Run.steps s1 (by decide) (K := 2 ^ roundL o.r * 66 + 2) (B := leafB o.r) ?_).mono
    (by simp only [iA.res, leafK, if_neg hr]; omega) le_rfl fun _ _ h => h
  generalize iA.res.toState s = t1 at *
  have hT : ∀ x < 2 ^ roundL o.r, Nd t1 (src + 64 * (o.ow * 2 ^ roundL o.r % 512 + x)) (tops.getD (o.ow * 2 ^ roundL o.r % 512 + x) 0).1 ∧
      Nd t1 (src + 64 * (o.ow * 2 ^ roundL o.r % 512 + x) + 32) (tops.getD (o.ow * 2 ^ roundL o.r % 512 + x) 0).2 := fun x hx => by
    have h := ht x hx
    rw [hbc x hx] at h
    exact ⟨h.1.frame f1.2 (by omega) (by simp), h.2.frame f1.2 (by omega) (by simp)⟩
  refine Run.andThen (P := fun t as => as.length = 2 ^ roundL o.r ∧ t.pc = pcO 142 ∧
    Fr (.x24 :: callerClob) [hbR, curR] t1 t ∧ Arr t 0x5c200 (2 ^ roundL o.r) fun j => (as.getD j 0).1) ?_ ?_
  · rw [leafB, if_neg hr]
    by_cases hm : 1 ≤ o.r
    · rw [if_pos hm, if_pos hm]
      have hmg : mg.length ≤ 1024 := by have := (owner_room hu o.r ok.r).2.1; omega
      exact lookup_loop hr14 hm how hlen howU hu hbc (row_frame hmg row f1.2 (by simp)) p1
        ((f1.1 _ (by decide)).trans c.x8) ((f1.1 _ (by decide)).trans h9) a23 a24 a25
    · rw [if_neg hm, if_neg hm]
      simpa only [Nat.mul_one] using gl_loop (r := o.r) (ow := o.ow) (pos := o.pos) (tops := tops) p1 (by omega) hL ((f1.1 _ (by decide)).trans c.x8) ((f1.1 _ (by decide)).trans h18)
        ((f1.1 _ (by decide)).trans c.x20) a23 a24 a25 hs8 (by omega) (by omega) hbc hT
  rintro t2 lv ⟨_, p2, f2, e2⟩
  have f3 : Fr lClob (leafW o) t2 (iB.res.toState t2) := frR rfl rfl _
  have F2 : Fr lClob (leafW o) s t2 := (f1.weaken (by decide) (by simp [Sub])).trans (f2.weaken (by decide) (by simp [Sub, leafW]))
  have C2 : Ctx o t2 := (c.frame ok f1 (by decide) (by simp [Sub])).frame ok f2 (by decide) (by simp [Sub, cWr])
  have f3' : Fr cClob [] t2 (iB.res.toState t2) := frR rfl rfl _
  exact ⟨iB.res.toState t2, 2, le_rfl, blk iB (by decide) p2 trivial, rfl, C2.frame ok f3' (fun _ h => h) (by simp [Sub]), (f2.1 .x25 (by decide)).trans a25, rfl, F2.trans f3,
    e2.frame f3'.2 (by omega) (by simp), fun _ h => absurd h hr⟩

/- Round 14. -/
theorem leavesB (mg : List (List Node)) {o : Own} (ok : o.Ok) (hr : o.r = 14) (tops : List (Node × Node)) {seed : List Node} (hpc : s.pc = pcO 33) (c : Ctx o s) (hseed : SeedsAt s seed) (how : o.ow < 512) (h9 : s.getReg .x9 = BitVec.ofNat 64 o.ow) :
    Run s (ftsLeavesM seed o.pos o.r o.ow tops mg (o.ds.getD 2 0)) 2099 (leafB o.r) (LeavesAt o s) := by
  have hL : roundL o.r = 2 := (shape o.r ok.r).2.2.1 hr
  unfold ftsLeavesM
  rw [if_pos hr]
  have sa := blk gA (by decide) hpc trivial
  have sc := blk gC (by decide) (s := gA.res.toState s) rfl trivial
  let t1 := gC.res.toState (gA.res.toState s)
  have f1 : Fr [.x5,.x23,.x24] [] s t1 := (frR (r := gA.res) rfl rfl _).trans (frR rfl rfl _)
  have hs : Seeds t1 o.ow (fun x => seed.getD (4*o.ow+x) 0) := by
    refine ⟨?_,how,fun j hj => ?_⟩
    · unfold t1; ev [gC.res,gA.res,h9,shl_nat,bv_ofNat_add,seedBase]; congr 1; omega
    · obtain ⟨⟨h0,h1⟩,hb⟩ := hseed (4*o.ow+j) (by omega)
      rw [bv_ofNat_add] at h1
      rw [show seedBase o.ow + 16*j = 0x611000 + 16*(4*o.ow+j) by unfold seedBase; omega]
      refine ⟨(f1.2 _ (by simp)).trans (h0.trans ?_), (f1.2 _ (by simp)).trans (h1.trans ?_), ?_⟩
      · apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat,nodeLo0,BitVec.extractLsb'_toNat,Nat.shiftRight_zero]
      · apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat,nodeLo1,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]
      · rw [nodeHiBit, ← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
        simp only [decide_eq_true_eq]
        split <;> omega
  have gs := guards_run ok hr (s := t1) rfl (c.frame ok f1 (by decide) (by simp [Sub])) rfl hs
  refine (Run.steps (sa.trans sc) (by decide) (Run.andThen (c := 3) gs ?_)).mono
    (by decide) (by rw [leafB, if_pos hr]) fun _ _ h => h
  rintro t2 lv ⟨_, p2, f2, e2, g2⟩
  have hsub : Sub (g14R o) (cWr o) := by cases h : o.act <;> simp [Sub, g14R, cWr, h]
  have C2 : Ctx o t2 := (c.frame ok f1 (by decide) (by simp [Sub, cWr])).frame ok f2 (by decide) hsub
  have s3 := blk gJ (by decide) p2 trivial
  have p3 : (gJ.res.toState t2).pc = pcO 143 := rfl
  have s4 := blk iC (by decide) p3 trivial
  have f3 : Fr cClob [] t2 (iC.res.toState (gJ.res.toState t2)) := (frR rfl rfl [] : Fr cClob [] t2 (gJ.res.toState t2)).trans (frR rfl rfl _)
  have F2 : Fr lClob (leafW o) s t2 := (f1.weaken (by decide) (by simp [Sub, leafW])).trans (f2.weaken (by decide) (by
    cases h : o.act <;> simp [Sub, g14R, leafW, h, hr]))
  refine ⟨iC.res.toState (gJ.res.toState t2), 3, le_rfl, (s3.trans s4).of_eq rfl rfl, rfl, C2.frame ok f3 (fun _ h => h) (by simp [Sub]), by rw [hL]; rfl, rfl,
    F2.trans (f3.weaken (by decide) (by simp [Sub])), by rw [hL]; exact e2.frame f3.2 (by decide) (by simp), fun ha _ => (g2 ha).frame f3.2 (by decide) (by simp)⟩

theorem cost_all : ∀ r < 15, 32 + (leafK r + (climbK r (roundL r) + 112)) ≤ 11000 ∧ leafB r + climbB r (roundL r) ≤ ownB r := by decide +kernel

/-- Everything that the routine writes. -/
def ownW (o : Own) : List (Nat × Nat) :=
  [(0x1000, 0x1060), (0x4500, 0x4540), (0x5c200, 0x5c600), (o.dst, o.dst + 64 * ownerPairs o.r), (o.F, o.F + 144)] ++
    if o.act then [(o.slot (skipD o.r), o.slot 0 + 32 * roundL o.r), if o.r = 14 then (0x2000, 0x2020) else (0, 0)] else []

/-- Result of the routine. -/
structure Done (o : Own) (s t : MachineState) (x : List (Node × Node) × Node × List Node) : Prop where
  pc : t.pc = s.getReg .x1 &&& ~~~1#64
  regs : RegsPreserved callerClob s t
  mem : MemEqOutside (ownW o) s t
  len : x.1.length = ownerPairs o.r
  pairs : TopsAt t o.dst x.1
  guard : o.act → o.r = 14 → Nd t 0x2000 x.2.1
  eds : o.act → ∀ d < roundL o.r - skipD o.r, Nd t (o.slot (skipD o.r + d)) (x.2.2.getD d 0)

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
    · rename_i h; exact ⟨(o.slot (skipD o.r), o.slot 0 + 32 * roundL o.r), by simp [ownW, h], le_rfl, le_rfl⟩
    · exact ⟨hbR, by simp [ownW], le_rfl, le_rfl⟩
  · have : 1 ≤ ownerPairs o.r := by unfold ownerPairs; split <;> decide
    exact ⟨(o.dst, o.dst + 64 * ownerPairs o.r), by simp [ownW], by simp, by simp only; omega⟩

theorem memW {rs : List (Nat × Nat)} {o : Own} (h : MemEqOutside rs s t) (hs : Sub rs (ownW o)) : MemEqOutside (ownW o) s t :=
  h.mono fun a ha r hr => by obtain ⟨r', h1, h2, h3⟩ := hs r hr; have := ha r' h1; omega

theorem owner_run {o : Own} {mg : List (List Node)} (row : RowAt s o.r mg) (ok : o.Ok) {src : Nat} {tops : List (Node × Node)} {seed : List Node} {U : Nat} (hlen : mg.length = smGroups U o.r) (howU : o.ow < nOwners U o.r) (hu : U = 16 ∨ U = 32 ∨ U = 64) (hstack : 0xdd3000 ≤ o.F) (hpc : s.pc = SG_PC_bgs_build_owner) (how : o.ow < 512) (hp : o.pos < 2 ^ 40)
    (h2 : s.getReg .x2 = BitVec.ofNat 64 (o.F + 144)) (h10 : s.getReg .x10 = BitVec.ofNat 64 o.r) (h11 : s.getReg .x11 = BitVec.ofNat 64 o.ow)
    (h12 : s.getReg .x12 = BitVec.ofNat 64 src) (h13 : s.getReg .x13 = if o.act then BitVec.ofNat 64 o.lf else -1) (h14 : s.getReg .x14 = BitVec.ofNat 64 o.dst)
    (hpos : s.getMem 0x10e0#64 = BitVec.ofNat 64 o.pos) (hrow : s.getMem (BitVec.ofNat 64 (0xfffd38 + 8 * o.r)) = rowW o.r)
    (hdig : ∀ d < (caps o.r).length, s.getMem (BitVec.ofNat 64 (0x1240 + 8 * d)) = BitVec.ofNat 64 (o.ds.getD d 0)) (hseed : o.r = 14 → SeedsAt s seed)
    (hs8 : src % 8 = 0) (hlo : 0xa0000 ≤ src) (hhi : src + 0x8000 ≤ 0xb0000)
    (ht : o.r ≠ 14 → ∀ x < 2 ^ roundL o.r, Nd s (src + 64 * child o.r o.ow x) (tops.getD (child o.r o.ow x) 0).1 ∧
      Nd s (src + 64 * child o.r o.ow x + 32) (tops.getD (child o.r o.ow x) 0).2) :
    Run s (ftsOwnerM seed o.pos o.r tops mg o.lf o.ds o.ow) 11000 (ownB o.r) (Done o s) := by
  have h1 := ok.r; have hF8 := ok.F8; have hF0 := ok.F0; have hF1 := ok.F1; have hd8 := ok.d8; have hd0 := ok.d0; have hd1 := ok.d1
  have hc4 : (caps o.r).length ≤ 4 := by unfold caps; split_ifs <;> decide
  have hL := shape o.r ok.r
  have hL16 : 2 ^ roundL o.r ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) hL.1
  -- entry
  obtain ⟨t1, s1, p1, a2, a8, a9, a18, a19, a3, a4, sv1, o1, m1⟩ := eA_run hpc hF8 (by omega) h2 h14
  have key1 : ∀ a, a + 8 ≤ 0x1000000 → (a < 0x200000 ∨ 0xfffa70 ≤ a) → t1.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a ha h => mem_nat m1 (by omega) (by simp; omega)
  obtain ⟨t2, s2, p2, b20, b21, r2, f2⟩ := eB_run (r := o.r) (ow := o.ow) (pos := o.pos) p1 hF8 hF0 hF1 h1 (by omega) hp a2 (a8.trans h10) (a9.trans h11)
    ((key1 0x10e0 (by decide) (by decide)).trans hpos) ((key1 _ (by omega) (by omega)).trans hrow)
  have m2 : MemEqOutside [(o.F, o.F + 144)] s t2 := fun a ha => by
    have ha := ha _ (List.mem_singleton.mpr rfl)
    simp only at ha
    exact (f2.2 a (by simp; omega)).trans (m1 a (by simp; omega))
  have key2 : ∀ a, a + 8 ≤ 0x1000000 → (a < 0x200000 ∨ 0xfffa70 ≤ a) → t2.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a ha h => mem_nat m2 (by omega) (by simp; omega)
  have sv2 : Saved s o.F t2 := fun q hq => by
    have hq' : q.1 < 112 := by revert q; decide
    exact (mem_nat f2.2 (by omega) (by simp; omega)).trans (sv1 q hq)
  have mk : ∀ u, Fr [.x21] [] t2 u → u.getReg .x21 = BitVec.ofNat 64 (roundL o.r) → Ctx o u := fun u hu h21 => by
    have hm : ∀ a, u.getMem a = t2.getMem a := fun a => hu.2 a (by simp)
    refine ⟨?_, ?_, ?_, (hu.1 _ (by decide)).trans b20, h21, ?_, (hm _).trans r2, ?_, fun d hd => ?_⟩
    · rw [hu.1 _ (by decide), f2.1 _ (by decide)]; exact a2
    · rw [hu.1 _ (by decide), f2.1 _ (by decide)]; exact a8.trans h10
    · rw [hu.1 _ (by decide), f2.1 _ (by decide)]; exact a19.trans h13
    · rw [hm]; exact (mem_nat f2.2 (by omega) (by simp)).trans o1
    · rw [hm]; exact (key2 _ (by omega) (by omega)).trans hrow
    · rw [hm]; exact (key2 _ (by omega) (by omega)).trans (hdig d hd)
  have leaves : Run t2 (ftsLeavesM seed o.pos o.r o.ow tops mg (o.ds.getD 2 0)) (leafK o.r) (leafB o.r) (LeavesAt o t2) := by
    by_cases hr : o.r = 14
    · rw [if_pos hr] at p2
      have f3 : Fr [.x21] [] t2 (iZ.res.toState t2) := frR rfl rfl _
      refine (Run.steps (blk iZ (by decide) p2 trivial) (by decide) (leavesB mg (s := iZ.res.toState t2) (seed := seed) ok hr tops rfl (mk _ f3 (by rw [hL.2.2.1 hr]; rfl)) ?_ how ?_)).mono (by rw [leafK, if_pos hr]; decide) le_rfl
        fun t lv h => ⟨h.pc, h.ctx, h.x22, h.x23, (f3.weaken (by decide) (by simp [Sub])).trans h.fr, h.arr, h.guard⟩
      · intro i hi
        obtain ⟨⟨a,b⟩,hb⟩ := hseed hr i hi
        rw [bv_ofNat_add] at b
        refine ⟨⟨(f3.2 _ (by simp)).trans ((mem_nat m2 (by omega) (by simp; omega)).trans a),?_⟩,hb⟩
        rw [bv_ofNat_add]
        exact (f3.2 _ (by simp)).trans ((mem_nat m2 (by omega) (by simp; omega)).trans b)
      · rw [f3.1 _ (by decide),f2.1 _ (by decide),a9,h11]
    · rw [if_neg hr] at p2
      have hmg : mg.length ≤ 1024 := by have := (owner_room hu o.r ok.r).2.1; omega
      refine leavesA (row_frame hmg row m2 (by simp; omega)) ok hr seed hlen howU hu p2 (mk _ (Fr.refl _ _ _) (b21 hr)) how ((f2.1 _ (by decide)).trans (a9.trans h11)) ((f2.1 _ (by decide)).trans (a18.trans h12)) hs8 hlo hhi fun x hx => ?_
      have hch : child o.r o.ow x < 512 := Nat.mod_lt _ (by decide)
      exact ⟨(ht hr x hx).1.frame m2 (by omega) (by simp; omega), (ht hr x hx).2.frame m2 (by omega) (by simp; omega)⟩
  -- leaves, climb, return
  obtain ⟨d, hd⟩ : ∃ d, roundL o.r = d + 1 := ⟨roundL o.r - 1, by omega⟩
  have hcost := cost_all o.r h1
  unfold ftsOwnerM
  refine (Run.steps s1 le_rfl (Run.steps s2 le_rfl (Run.bind leaves (K' := climbK o.r (roundL o.r) + 112) (B' := climbB o.r (roundL o.r)) fun t3 lv h3 => ?_))).mono (by omega) hcost.2 fun _ _ h => h
  have hsk : skipD o.r ≤ d := by unfold skipD; split <;> first | omega | (rename_i h; rw [h] at hd; change 4 = _ at hd; omega)
  have hcl := climb_run ok d (lv.map Prod.fst) t3 hsk (by omega) h3.pc h3.ctx (by rw [← hd]; exact h3.x22) (by rw [h3.x23]; congr 1; omega)
    (by rw [← hd]; intro j hj; simp only [getD_fst]; exact h3.arr j hj)
  rw [← hd] at hcl
  refine Run.bind hcl (K' := 112) (B' := 0) fun t4 x h4 => ?_
  have hslot : ∀ d < roundL o.r, 0x2020 ≤ o.slot d ∧ o.slot d + 32 ≤ 0x2600 := fun d hd => by have := (ok.slot_le hd).2.2; refine ⟨?_, this⟩; unfold Own.slot slotA; omega
  have hs0 := hslot 0 (by omega)
  have hskip := hslot (skipD o.r) (by omega)
  -- the saved registers are still there
  have key4 : ∀ a, o.F ≤ a → a < o.F + 120 → t4.getMem (BitVec.ofNat 64 a) = t2.getMem (BitVec.ofNat 64 a) := fun a ha ha' => by
    refine (mem_nat h4.fr.2 (by omega) fun r hr => ?_).trans (mem_nat h3.fr.2 (by omega) fun r hr => ?_)
    · simp only [climbW, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · right; simp only; omega
      · right; simp only; omega
      · left; simp only; omega
      · right; split <;> simp only <;> omega
      · right; simp only; omega
    · simp only [leafW, List.mem_cons, List.not_mem_nil, or_false] at hr
      right; rcases hr with rfl | rfl | rfl | rfl <;> (try split) <;> simp only <;> omega
  have sv4 : Saved s o.F t4 := fun q hq => by
    have hq' : q.1 < 112 := by revert q; decide
    exact (key4 _ (by omega) (by omega)).trans (sv2 q hq)
  have a2' := (h4.fr.1 .x2 (by decide)).trans h3.ctx.x2
  have out : t4.getMem (BitVec.ofNat 64 (o.F + 104)) = BitVec.ofNat 64 o.dst := by
    refine (key4 _ (by omega) (by omega)).trans ?_
    exact (mem_nat f2.2 (by omega) (by simp)).trans o1
  obtain ⟨u,su,pu,fu,au⟩ := copy_all ok h4.pc a2' out h4.count h4.arr
  have svu : Saved s o.F u := fun q hq => by
    have hq' : q.1 < 112 := by revert q; decide
    exact (mem_nat fu.2 (by omega) (by simp; omega)).trans (sv4 q hq)
  obtain ⟨t5, s5, p5, c2, c3, c4, cs, m6⟩ := end_run pu hF8 (by omega) ((fu.1 _ (by decide)).trans a2') svu
  have m5 := fu.2.trans (m6.mono (r₂ := [(o.dst,o.dst+64*ownerPairs o.r)]) (by simp))
  have keep : ∀ a nd, a + 24 ≤ 0x2600 → Nd t4 a nd → Nd t5 a nd := fun a nd h1 h => h.frame m5 (by omega) (by simp; omega)
  have hc : 5 + 2 * ownerPairs o.r * 11 + (19 + 0) ≤ 112 := by unfold ownerPairs; split <;> decide
  refine (Run.steps su le_rfl (Run.steps s5 le_rfl (Run.ret ⟨p5, fun r hr => ?_, ?_, by simp [ownerPairs], ?_, fun ha h => ?_, fun ha i hi => ?_⟩))).mono hc le_rfl fun _ _ h => h
  · have e3 : t5.getReg .x3 = s.getReg .x3 := by rw [c3, fu.1 _ (by decide), h4.fr.1 _ (by decide), h3.fr.1 _ (by decide), f2.1 _ (by decide), a3]
    have e4 : t5.getReg .x4 = s.getReg .x4 := by rw [c4, fu.1 _ (by decide), h4.fr.1 _ (by decide), h3.fr.1 _ (by decide), f2.1 _ (by decide), a4]
    have hsv : ∀ r, r ∈ savedL.map Prod.snd → t5.getReg r = s.getReg r := fun r h => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h; exact cs q hq
    cases r <;> first | exact e3 | exact e4 | exact c2.trans h2.symm | exact hsv _ (by decide) | exact absurd (by decide) hr | rfl
  · refine (memW m2 ?_).trans ((memW h3.fr.2 (subL o)).trans ((memW h4.fr.2 (subC o)).trans (memW m5 ?_)))
    · simp [Sub, ownW]
    · exact fun r hr => ⟨r,by simp only [List.mem_singleton] at hr; rw [hr]; simp [ownW],le_rfl,le_rfl⟩
  · intro i hi
    have hi' : i < ownerPairs o.r := by simpa [ownerPairs] using hi
    have hl := au (2*i) (by omega)
    have hr := au (2*i+1) (by omega)
    rw [show o.dst + 32 * (2*i) = o.dst + 64*i by omega] at hl
    rw [show o.dst + 32 * (2*i+1) = o.dst + 64*i + 32 by omega] at hr
    rw [← List.getElem_eq_getD (h := hi),List.getElem_map,List.getElem_range]
    exact ⟨nd_iff.mpr (hl.frame m6 (by omega) (by simp)),nd_iff.mpr (hr.frame m6 (by omega) (by simp))⟩
  · refine keep _ _ (by decide) ((h3.guard ha h).frame h4.fr.2 (by omega) fun r hr => ?_)
    simp only [climbW, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · right; simp
    · left; simp
    · left; simp only; omega
    · rw [if_pos ha]; left; simp only; omega
    · left; simp only; omega
  · have := hslot (skipD o.r + i) (by omega)
    exact keep _ _ (by omega) (h4.eds ha i hi)

/-- Round lengths of the two cap lists agree (round 14: `[9, 12, 19]` here, `[9, 14, 19]` in `S2795`). -/
theorem caps_len_eq : ∀ r < 15, (S2795.caps r).length = (CodeW.caps r).length := by decide

/-- The owner only requires StackMS. BgsSpec gives this weaker stack bound. -/
def OwnerSignSpec (F : Nat) (B : Nat → Nat) : Prop :=
  ∀ (s : MachineState) (_ : s.pc = SG_PC_bgs_build_owner) (seeds : List Node) (gd : GoodDigest) (r ow src dst : Nat)
    (tops : List (Node × Node)) (mg : List (List Node)) (act : Bool) (_ : r < 15) (_ : ow < nOwners gd.pos.U r) (_ : RodataAt s) (_ : DigestInMem s gd)
    (_ : r = 14 → SeedsAt s seeds) (_ : FDigs s r (gd.ch.digits r)) (_ : (src = 0xa0000 ∨ src = 0xa8000) ∧
      (if r = 0 then dst = 0xc0000 else src = 0xa0000 ∧ dst = 0xa8000 ∨ src = 0xa8000 ∧ dst = 0xa0000))
    (_ : r = 14 ∨ tops.length = nOwners gd.pos.U (r + 1) ∧ TopsAt s src tops) (_ : mg.length = smGroups gd.pos.U r) (_ : RowAt s r mg) (_ : StackMS s 144) (_ : (s.getReg .x2).toNat ≤ RODATA_LO)
    (_ : s.getReg .x10 = BitVec.ofNat 64 r) (_ : s.getReg .x11 = BitVec.ofNat 64 ow) (_ : s.getReg .x12 = BitVec.ofNat 64 src)
    (_ : s.getReg .x13 = if act then BitVec.ofNat 64 (gd.ch.leaf r) else -1) (_ : s.getReg .x14 = BitVec.ofNat 64 (ownerBase dst r ow)),
    SimRun signImage s (ftsOwnerM seeds gd.pos.nat r tops mg (gd.ch.leaf r) (gd.ch.digits r) ow) F (fun t o c =>
      Ret s t callerClob ([(0x1000, 0x1060), (0x4500, 0x4540), (0x5c200, 0x5c600), (ownerBase dst r ow, ownerBase dst r (ow + 1)), stk s 144] ++
        if act then edgeRange r else []) ∧
      o.1.length = ownerPairs r ∧ TopsAt t (ownerBase dst r ow) o.1 ∧
      (act → (r = 14 → NodeAt t (BitVec.ofNat 64 (slotA 0)) o.2.1) ∧
        ∀ d < roundL r - (if r = 0 then 2 else 0),
          NodeAt t (BitVec.ofNat 64 (slotA (1 + edgeStart r + d))) (o.2.2.getD d 0)) ∧
      Cost c 11000 (B r))

theorem buildOwner_spec : OwnerSignSpec 11000 ownB := by
  intro s hpc seed gd r ow src dst tops mg act hr how hro hgd hseed hds hbuf htops hlen hmg hsp hhi ha0 ha1 ha2 ha3 ha4
  have hposl : gd.pos.nat < 2 ^ 40 := by
    have h0 : gd.pos.lf0.val < 512 := gd.pos.lf0.isLt; have h1 : gd.pos.lf1.val < 992 := gd.pos.lf1.isLt
    have h2 : gd.pos.lf2.val < 512 := gd.pos.lf2.isLt; have h3 : gd.pos.lf3.val < 412 := gd.pos.lf3.isLt
    unfold HTPos.nat; omega
  have hr2 : RODATA_LO = 0xfffa70 := rfl
  have hstack := hsp.2.1; change 0xdd3000 + 144 ≤ _ at hstack
  obtain ⟨hs8, hs0, -⟩ := hsp.ok
  have hu : gd.pos.U = 16 ∨ gd.pos.U = 32 ∨ gd.pos.U = 64 := by unfold HTPos.U HTPos.uLog HTPos.sh shallow; split_ifs <;> decide
  have hU : gd.pos.U ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide) (by unfold HTPos.uLog HTPos.sh shallow; split_ifs <;> decide)
  have hU0 : 1 ≤ gd.pos.U := Nat.one_le_two_pow
  have hn : nOwners gd.pos.U r ≤ 512 ∧ (r = 0 → nOwners gd.pos.U r ≤ 64) := by unfold nOwners; split_ifs <;> omega
  have hw : r < 15 → ∀ d, (gd.ch.digits r).getD d 0 ≤ cap r d := fun hr d => by
    rw [CodeW.Choice.digits, dif_pos hr]
    have hk : (gd.ch.wd ⟨r, hr⟩).val < (CodeW.words r).length := by rw [CodeW.words_length r hr]; exact (gd.ch.wd ⟨r, hr⟩).isLt
    obtain ⟨_, _, h⟩ := CodeW.words_spec r hr (CodeW.digitsOf r (gd.ch.wd ⟨r, hr⟩).val) (by rw [CodeW.digitsOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; exact List.getElem_mem hk)
    by_cases hd : d < (CodeW.digitsOf r (gd.ch.wd ⟨r, hr⟩).val).length
    · exact h d hd
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; exact Nat.zero_le _
  have hd1 : 64 * ow + 64 ≤ 0x8000 ∧ 64 * ow % 8 = 0 := by omega
  obtain ⟨F, hF⟩ : ∃ F, (s.getReg .x2).toNat = F + 144 := ⟨(s.getReg .x2).toNat - 144, by omega⟩
  have h2 : s.getReg .x2 = BitVec.ofNat 64 (F + 144) := by rw [← hF]; simp
  let o : Own := ⟨r, ow, gd.pos.nat, F, ownerBase dst r ow, gd.ch.leaf r, act, gd.ch.digits r⟩
  have ok : o.Ok := {
    r := hr, F8 := by change F % 8 = 0; omega, F0 := by change _ ≤ F; omega, F1 := by change F + 144 ≤ _; omega
    d8 := by simp only [o,ownerBase,ownerPairs]; split_ifs at hbuf ⊢ <;> omega
    d0 := by simp only [o,ownerBase,ownerPairs]; split_ifs at hbuf ⊢ <;> omega
    d1 := by simp only [o,ownerBase,ownerPairs]; split_ifs at hbuf ⊢ <;> omega
    lf := by change gd.ch.leaf r < 2 ^ roundL r; rw [CodeW.Choice.leaf, dif_pos hr]; exact (gd.ch.lf ⟨r, hr⟩).isLt, ds := hw hr }
  have hrun := owner_run (o := o) (src := src) (tops := tops) (seed := seed) hmg ok hlen how hu (by change _ ≤ F; omega) hpc (lt_of_lt_of_le how hn.1) hposl h2 ha0 ha1 ha2 ha3 ha4
    hgd.pos (by have h := hro (89 + r) (by omega); rw [show RODATA_LO + 8 * (89 + r) = 0xfffd38 + 8 * r by omega] at h; exact h)
    (fun d hd => by have h := hds d (by rw [caps_len_eq r hr]; exact hd); rw [bv_ofNat_add] at h; exact h) hseed (by omega) (by omega) (by omega) (by
      intro hr14 x hx
      change r ≠ 14 at hr14; change x < 2 ^ roundL r at hx
      obtain ⟨hl, ht⟩ := htops.resolve_left hr14
      have hc : child r ow x < tops.length := by
        rw [hl, nOwners, if_neg (by omega)]
        have h5 : child r ow x < 512 := Nat.mod_lt _ (by decide)
        split_ifs with h
        · obtain rfl : r = 0 := by omega
          rw [nOwners, if_pos rfl] at how
          have hx : x < 16 := hx
          have h6 : child 0 ow x ≤ ow * 16 + x := Nat.mod_le _ _
          omega
        · exact h5
      exact ⟨nd_iff.mp (ht _ hc).1, nd_iff.mp (ht _ hc).2⟩)
  refine SimRun.conseq hrun (by decide) ?_
  rintro t x c ⟨h, hcy, hbl⟩ _
  refine ⟨⟨h.pc, h.regs, h.mem.mono fun a ha => ?_⟩, h.len, h.pairs, fun ha => ⟨fun h14 => nd_iff.mpr (h.guard ha h14), fun d hd => by
    have he := nd_iff.mpr (h.eds ha d hd)
    have eq : o.slot (skipD o.r + d) = slotA (1 + edgeStart r + d) := by
      simp only [o,Own.slot,skipD,edgeStart]; by_cases e : r = 0 <;> simp [e, Nat.add_assoc]; rw [show ftsEdgeOff 0 = 0 by rfl]; congr 1; omega
    rw [eq] at he; exact he⟩, hcy, hbl⟩
  · have hE : ownW o = [(0x1000, 0x1060), (0x4500, 0x4540), (0x5c200, 0x5c600), (ownerBase dst r ow, ownerBase dst r (ow + 1)), stk s 144] ++
        if act then edgeRange r else [] := by
      have e1 : stk s 144 = (F, F + 144) := by rw [stk, hF, Nat.add_sub_cancel]
      have e2 : ownerBase dst r (ow + 1) = ownerBase dst r ow + 64 * ownerPairs r := by unfold ownerBase; rw [Nat.mul_succ, Nat.add_assoc]
      have e3 : slotA (1 + ftsEdgeOff r + roundL r) = slotA (1 + ftsEdgeOff r + 0) + 32 * roundL r := by unfold slotA; omega
      have e4 : slotA (1 + edgeStart r) = o.slot (skipD o.r) := by
        simp only [o,Own.slot,skipD,edgeStart]; by_cases e : r = 0 <;> simp [e]; rfl
      rw [e1, e2, edgeRange, e3, e4]; rfl
    rw [hE]; exact ha

theorem buildOwner_sign : OwnerSpec 11000 ownB := by
  intro s pc seeds gd r ow src dst tops mg act hr how ro dig hs ds hb ht hl hm sp
  exact buildOwner_spec s pc seeds gd r ow src dst tops mg act hr how ro dig hs ds hb ht hl hm sp.1

/-! ### Hybrid VM (`ColdSteps` + `TopRun`) lift -/

section Hyb

open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm ShrincsGolfCandidate.S2769.Machine.HybridSafe ShrincsGolfCandidate.S2769.Machine.SgNatWrap

theorem gD_run_cold {ow j : Nat} {sd : Nat → Node} (hpc : s.pc = pcO 58) (hj : j < 4)
    (h24 : s.getReg .x24 = BitVec.ofNat 64 j) (hs : Seeds s ow sd) :
    ∃ t, ColdSteps s 12 12 t ∧ t.pc = (if BitVec.ofNat 64 j = s.getReg .x19 then pcO 70 else pcO 92) ∧ NodeRegs t .x10 .x11 .x12 (sd j) ∧
      t.getReg .x25 = packHdr0 0 KIND_BGS_GUARD 14 j 2 0 0 ∧ Fr (.x25 :: callerClob) [] s t := by
  have hh : ∀ j < 4, 536929024#64 ||| BitVec.ofNat 64 j <<< 16 = packHdr0 0 KIND_BGS_GUARD 14 j 2 0 0 := by decide
  have hb : seedBase ow + 64 ≤ 0x619000 ∧ seedBase ow % 8 = 0 := by have := hs.2.1; unfold seedBase; omega
  obtain ⟨lo, hi, z⟩ := hs.2.2 j hj
  refine ⟨gD.res.toState s, blkC gD (by decide) hpc ?_, ?_, ⟨?_, ?_, by rw [z]; rfl⟩, ?_, frR rfl rfl _⟩
  · evS [gD.res, h24, hs.1, shl_nat, bv_ofNat_add]
    refine ⟨?_, ?_⟩ <;> exact sav8Lo (by omega) (by omega)
  · ev [gD.res, h24]
    by_cases h : BitVec.ofNat 64 j = s.getReg .x19 <;> simp [h] <;> rfl
  · ev [gD.res, h24, hs.1, shl_nat, bv_ofNat_add]; rw [← lo]; congr 2; omega
  · ev [gD.res, h24, hs.1, shl_nat, bv_ofNat_add]; rw [← hi]; congr 2; omega
  · ev [gD.res, h24]; exact hh j hj

theorem gE_run_cold {o : Own} {e : Nat} {h0 : BitVec 64} (hpc : s.pc = pcO 70) (c : Ctx o s) (he : e ≤ 19) (hd : s.getMem 0x1250#64 = BitVec.ofNat 64 e) (h25 : s.getReg .x25 = h0) :
    ∃ t, ColdSteps s 11 11 t ∧ t.pc = SG_PC_run_chain ∧ t.getReg .x1 = pcO 81 ∧ t.getReg .x13 = h0 ∧ t.getReg .x14 = BitVec.ofNat 64 (bgsWord1 o.pos 0 o.ow) ∧
      t.getReg .x15 = BitVec.ofNat 64 0 ∧ t.getReg .x16 = BitVec.ofNat 64 (19 - e) ∧ t.getReg .x17 = 1#64 ∧ t.getReg .x26 = BitVec.ofNat 64 e ∧
      t.getReg .x27 = BitVec.ofNat 64 (19 - e) ∧ Fr [.x1, .x5, .x6, .x13, .x14, .x15, .x16, .x17, .x26, .x27] [] s t := by
  have hsub : 19#64 - BitVec.ofNat 64 e = BitVec.ofNat 64 (19 - e) := bv_ofNat_sub he (by omega)
  exact ⟨gE.res.toState s, blkC gE (by decide) hpc trivial, rfl, rfl, h25, c.x20, rfl, by ev [gE.res, hd, hsub], rfl, hd, by ev [gE.res, hd, hsub], frR rfl rfl _⟩

theorem gF_run_cold {o : Own} {a b : Nat} {h0 : BitVec 64} {nd : Node} (hpc : s.pc = pcO 81) (c : Ctx o s) (h25 : s.getReg .x25 = h0) (h26 : s.getReg .x26 = BitVec.ofNat 64 a)
    (h27 : s.getReg .x27 = BitVec.ofNat 64 b) (h : NodeRegs s .x10 .x11 .x12 nd) :
    ∃ t, ColdSteps s 10 10 t ∧ t.pc = SG_PC_run_chain ∧ t.getReg .x1 = pcO 91 ∧ t.getReg .x13 = h0 ∧ t.getReg .x14 = BitVec.ofNat 64 (bgsWord1 o.pos 0 o.ow) ∧
      t.getReg .x15 = BitVec.ofNat 64 b ∧ t.getReg .x16 = BitVec.ofNat 64 a ∧ t.getReg .x17 = 1#64 ∧ Nd t 0x2000 nd ∧
      Fr [.x1, .x5, .x13, .x14, .x15, .x16, .x17] [(0x2000, 0x2000 + 24)] s t := by
  have hm := store3 (s := s) (t := gF.res.toState s) (a := 0x2000) (nd := nd) (fun _ => rfl) (by decide) rfl rfl rfl h.1 h.2.1 h.2.2
  exact ⟨gF.res.toState s, blkC gF (by decide) hpc trivial, rfl, rfl, h25, c.x20, h27, h26, rfl, hm.1, SymState.regsPreserved rfl s _, hm.2⟩

theorem gH_run_cold {o : Own} {h0 : BitVec 64} (hpc : s.pc = pcO 92) (c : Ctx o s) (h25 : s.getReg .x25 = h0) :
    ∃ t, ColdSteps s 6 6 t ∧ t.pc = SG_PC_run_chain ∧ t.getReg .x1 = pcO 98 ∧ t.getReg .x13 = h0 ∧ t.getReg .x14 = BitVec.ofNat 64 (bgsWord1 o.pos 0 o.ow) ∧
      t.getReg .x15 = BitVec.ofNat 64 0 ∧ t.getReg .x16 = BitVec.ofNat 64 19 ∧ t.getReg .x17 = 1#64 ∧ Fr [.x1, .x13, .x14, .x15, .x16, .x17] [] s t :=
  ⟨gH.res.toState s, blkC gH (by decide) hpc trivial, rfl, rfl, h25, c.x20, rfl, rfl, rfl, frR rfl rfl _⟩

theorem gI_run_cold {j : Nat} {nd : Node} (hpc : s.pc = pcO 98) (hj : j < 4) (h : NodeRegs s .x10 .x11 .x12 nd) (h24 : s.getReg .x24 = BitVec.ofNat 64 j) :
    ∃ t, ColdSteps s 10 10 t ∧ t.pc = (if j + 1 < 4 then pcO 58 else pcO 108) ∧ t.getReg .x24 = BitVec.ofNat 64 (j + 1) ∧
      Nd t (0x5c200 + 32 * j) nd ∧ Fr (.x24 :: callerClob) [(0x5c200 + 32 * j, 0x5c200 + 32 * j + 24)] s t := by
  have hm := store3 (s := s) (t := gI.res.toState s) (a := 0x5c200 + 32 * j) (nd := nd) (fun _ => rfl) (by omega)
    (by ev [h24, shl_nat, bv_ofNat_add]; congr 1; omega) (by ev [h24, shl_nat, bv_ofNat_add]; congr 1; omega)
    (by ev [h24, shl_nat, bv_ofNat_add]; congr 1; omega) h.1 h.2.1 h.2.2
  refine ⟨gI.res.toState s, blkC gI (by decide) hpc ?_, ?_, ?_, hm.1, SymState.regsPreserved rfl s _, hm.2⟩
  · evS [gI.res, h24, shl_nat, bv_ofNat_add]
    refine ⟨?_, ?_, ?_⟩ <;> exact sav8Lo (by omega) (by omega)
  · ev [gI.res, h24, bv_ofNat_add, ult_nat (show j + 1 < 2 ^ 64 by omega) (show 4 < 2 ^ 64 by omega), decide_eq_true_eq]
  · ev [gI.res, h24, bv_ofNat_add]

theorem guard_one_hyb {o : Own} (ok : o.Ok) (hr : o.r = 14) {j : Nat} {sd : Nat → Node} (hpc : s.pc = pcO 58) (c : Ctx o s) (hj : j < 4)
    (h24 : s.getReg .x24 = BitVec.ofNat 64 j) (hs : Seeds s o.ow sd) :
    TRun s (ftsChainSaveM o.pos 14 o.ow 2 j (o.ds.getD 2 0) (sd j)) 1304 19 fun t b =>
      t.pc = pcO 98 ∧ NodeRegs t .x10 .x11 .x12 b.1 ∧ t.getReg .x24 = BitVec.ofNat 64 j ∧ Fr gClob (if o.act ∧ j = o.lf then guR o else [hbR]) s t ∧
        (o.act → j = o.lf → Nd t 0x2000 b.2) := by
  obtain ⟨t1, s1, p1, n1, a1, f1⟩ := gD_run_cold hpc hj h24 hs
  have hlf : o.lf < 4 := by have h := ok.lf; rwa [hr] at h
  have he : o.ds.getD 2 0 ≤ 19 := by have h := ok.ds 2; rwa [hr] at h
  have hiff : BitVec.ofNat 64 j = s.getReg .x19 ↔ o.act = true ∧ j = o.lf := by
    rw [c.x19]
    cases o.act
    · simp only [Bool.false_eq_true, if_false, false_and, iff_false]
      rw [show (-1 : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 1) from rfl, ofNat_inj (by omega) (by omega)]; omega
    · simp only [if_true, true_and]; exact ofNat_inj (by omega) (by omega)
  have c1 : Ctx o t1 := c.frame ok f1 (by decide) (by simp [Sub])
  have sbh : Sub [hbR] (cWr o) := by simp [Sub, cWr]
  have a24 := (f1.1 .x24 (by decide)).trans h24
  by_cases hopen : o.act = true ∧ j = o.lf
  · rw [if_pos (hiff.mpr hopen)] at p1
    have hdig : t1.getMem 0x1250#64 = BitVec.ofNat 64 (o.ds.getD 2 0) := c1.dig 2 (by rw [hr]; decide)
    obtain ⟨t2, s2, p2, ra2, x13, x14, x15, x16, x17, x26, x27, f2⟩ := gE_run_cold p1 c1 he hdig a1
    have n2 : NodeRegs t2 .x10 .x11 .x12 (sd j) := ⟨(f2.1 _ (by decide)).trans n1.1, (f2.1 _ (by decide)).trans n1.2.1, (f2.1 _ (by decide)).trans n1.2.2⟩
    have c2 : Ctx o t2 := c1.frame ok f2 (by decide) (by simp [Sub])
    rw [if_pos hopen]
    unfold ftsChainSaveM
    rw [show cap 14 2 = 19 from rfl]
    refine (TRun.steps (c := 252) s1 (by decide) (by decide)
      (TRun.steps (c := 231) s2 (by decide) (by decide)
        (TRun.bind (chainCall_hyb p2 (R := pcO 81) (by rw [ra2]; decide) o.pos 14 o.ow 2 j 0 _ _ (by omega) n2 x13 x14 x15 x16 x17)
          (K' := 210 + (86 + 22 * o.ds.getD 2 0 + (21 + 0))) (B' := o.ds.getD 2 0 + 0) fun t3 mid h3 => ?_))).mono (by omega) (by omega) fun _ _ h => h
    obtain ⟨p3, n3, f3⟩ := h3
    have c3 : Ctx o t3 := c2.frame ok f3 (by decide) sbh
    obtain ⟨t4, s4, p4, ra4, y13, y14, y15, y16, y17, N4, f4⟩ := gF_run_cold (h0 := packHdr0 0 KIND_BGS_GUARD 14 j 2 0 0) p3 c3 (by rw [f3.1 _ (by decide), f2.1 _ (by decide)]; exact a1)
      ((f3.1 _ (by decide)).trans x26) ((f3.1 _ (by decide)).trans x27) n3
    have n4 : NodeRegs t4 .x10 .x11 .x12 mid := ⟨(f4.1 _ (by decide)).trans n3.1, (f4.1 _ (by decide)).trans n3.2.1, (f4.1 _ (by decide)).trans n3.2.2⟩
    refine TRun.steps (c := 210) s4 (by decide) (by decide)
      (TRun.bind (chainCall_hyb p4 (R := pcO 91) (by rw [ra4]; decide) o.pos 14 o.ow 2 j _ _ mid (by omega) n4 y13 y14 y15 y16 y17) fun t5 fin h5 => ?_)
    obtain ⟨p5, n5, f5⟩ := h5
    have hb : Sub [hbR] (guR o) := by simp [Sub, guR]
    have hcl : ∀ r ∈ callerClob, r ∈ gClob := by decide
    refine TRun.steps (c := 21) (blkC gG (by decide) p5 trivial) (by decide) (by decide)
      (TRun.ret ⟨rfl, n5, ?_, ((((f1.weaken (by decide) (by simp [Sub])).trans (f2.weaken (by decide) (by simp [Sub]))).trans
        (f3.weaken hcl hb)).trans (f4.weaken (by decide) (by simp [Sub, guR, hopen.1]))).trans ((f5.weaken hcl hb).trans (frR rfl rfl _)), fun _ _ => ?_⟩)
    · change t5.getReg .x24 = _
      rw [f5.1 _ (by decide), f4.1 _ (by decide), f3.1 _ (by decide), f2.1 _ (by decide)]; exact a24
    · exact (N4.frame f5.2 (by decide) (by simp)).frame (frR rfl rfl [] : Fr callerClob [] t5 (gG.res.toState t5)).2 (by decide) (by simp)
  · rw [if_neg (fun h => hopen (hiff.mp h))] at p1
    obtain ⟨t2, s2, p2, ra2, x13, x14, x15, x16, x17, f2⟩ := gH_run_cold p1 c1 a1
    have n2 : NodeRegs t2 .x10 .x11 .x12 (sd j) := ⟨(f2.1 _ (by decide)).trans n1.1, (f2.1 _ (by decide)).trans n1.2.1, (f2.1 _ (by decide)).trans n1.2.2⟩
    rw [if_neg hopen]
    refine (TRun.steps (c := 252) s1 (by decide) (by decide)
      (TRun.steps (c := 126) s2 (by decide) (by decide)
        (chain_full_hyb he (chainCall_hyb p2 (R := pcO 98) (by rw [ra2]; decide) o.pos 14 o.ow 2 j 0 19 _ (by omega) n2
          x13 x14 x15 x16 x17)))).mono (by omega) le_rfl ?_
    rintro t ⟨b, m⟩ ⟨h1, h2, h3⟩
    exact ⟨h1, h2, by rw [h3.1 _ (by decide), f2.1 _ (by decide)]; exact a24,
      ((f1.weaken (by decide) (by simp [Sub])).trans (f2.weaken (by decide) (by simp [Sub]))).trans (h3.weaken (by decide) (Sub.refl _)), fun h h' => absurd ⟨h, h'⟩ hopen⟩

theorem guards_run_hyb {o : Own} (ok : o.Ok) (hr : o.r = 14) {sd : Nat → Node} (hpc : s.pc = pcO 58) (c : Ctx o s) (h24 : s.getReg .x24 = BitVec.ofNat 64 0) (hs : Seeds s o.ow sd) :
    TRun s (seqM (fun x => ftsChainSaveM o.pos 14 o.ow 2 x (o.ds.getD 2 0) (sd x)) 4 0) (4 * 1514) (4 * 19) fun t as =>
      as.length = 4 ∧ t.pc = pcO 108 ∧ Fr gClob (g14R o) s t ∧ (Arr t 0x5c200 4 fun j => (as.getD j 0).1) ∧ (o.act → Nd t 0x2000 (as.getD o.lf 0).2) := by
  have hlf : o.lf < 4 := by have h := ok.lf; rwa [hr] at h
  have hF0 := ok.F0
  have hsub : Sub (g14R o) (cWr o) := by
    cases h : o.act <;> simp [Sub, g14R, cWr, h]
  have hsub1 : ∀ j, Sub (if o.act ∧ j = o.lf then guR o else [hbR]) (g14R o) := fun j => by split <;> simp [Sub, g14R, guR]
  refine (TRun.seq (fun i as u => u.pc = (if i < 4 then pcO 58 else pcO 108) ∧ u.getReg .x24 = BitVec.ofNat 64 i ∧ Fr gClob (g14R o) s u ∧
    (Arr u 0x5c200 i fun j => (as.getD j 0).1) ∧ (o.act → o.lf < i → Nd u 0x2000 (as.getD o.lf 0).2)) ?_ ?_).mono le_rfl le_rfl ?_
  · rintro i as u hi hl ⟨hupc, hu24, hf, harr, hed⟩
    rw [if_pos hi] at hupc
    have hs' : Seeds u o.ow sd := by
      refine ⟨(hf.1 _ (by decide)).trans hs.1, hs.2.1, fun x hx => ?_⟩
      have hb : seedBase o.ow + 64 ≤ 0x619000 ∧ 0x611000 ≤ seedBase o.ow := by have := hs.2.1; unfold seedBase; omega
      have key : ∀ a, 0x611000 ≤ a → a < 0x619000 → u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a h1 h2 => mem_nat hf.2 (by omega) (by
        cases h : o.act <;> simp [g14R, h] <;> omega)
      exact ⟨(key _ (by omega) (by omega)).trans (hs.2.2 x hx).1, (key _ (by omega) (by omega)).trans (hs.2.2 x hx).2.1, (hs.2.2 x hx).2.2⟩
    refine (TRun.andThen (c := 210) (guard_one_hyb ok hr hupc (c.frame ok hf (by decide) hsub) hi hu24 hs') ?_).mono (by omega) le_rfl fun _ _ h => h
    rintro t1 b ⟨p1, n1, q1, f1, e1⟩
    obtain ⟨t2, s2, p2, q2, N2, f2⟩ := gI_run_cold p1 hi n1 q1
    refine ⟨t2, 10, 10, by decide, by decide, s2, p2, q2, hf.trans ((f1.weaken (fun _ h => h) (hsub1 i)).trans (f2.weaken (by decide) ?_)), ?_, fun ha hs => ?_⟩
    · simp [Sub, g14R]; omega
    · have harr1 : Arr t1 0x5c200 i fun j => (as.getD j 0).1 := harr.frame f1.2 (by omega) (by
        cases h : o.act
        · simp
        · by_cases h' : i = o.lf <;> simp [guR, h, h'])
      exact harr1.push hl (by omega) N2 f2.2 (by simp)
    · have hend : ∀ r ∈ [(0x5c200 + 32 * i, 0x5c200 + 32 * i + 24)], 0x2000 + 24 ≤ r.1 ∨ r.2 ≤ 0x2000 := by simp; omega
      rw [getD_push]
      rcases (show o.lf < i ∨ i = o.lf by omega) with h | h
      · rw [if_pos (by omega)]
        refine ((hed ha h).frame f1.2 (by omega) ?_).frame f2.2 (by omega) hend
        rw [if_neg (by omega)]; simp
      · rw [if_neg (by omega), if_pos (by omega)]
        exact (e1 ha h).frame f2.2 (by omega) hend
  · exact ⟨by rw [if_pos (by omega)]; exact hpc, h24, Fr.refl _ _ _, fun j hj => absurd hj (by omega), fun _ h => absurd h (by omega)⟩
  · rintro t as ⟨hl, h1, _, h3, h4, h5⟩
    exact ⟨hl, by simpa using h1, h3, h4, fun h => h5 h hlf⟩

bbo_block kD2 151 2

theorem cold_of_lbu {s : MachineState} {rd rs1 : Reg} {off : BitVec 12}
    (hf : fetch sgGuestImage s = some (.base (.LBU rd rs1 off)))
    (hv : accessValid (s.getReg rs1 + signExtend12 off) 1 = true)
    (hsafe : SafeWord (s.getReg rs1 + signExtend12 off))
    (hcold : ColdPC s.pc) :
    ColdSteps s 1 1
      ((s.setReg rd ((s.getByte (s.getReg rs1 + signExtend12 off)).zeroExtend 64)).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.LBU rd rs1 off)) =
      some ((s.setReg rd ((s.getByte (s.getReg rs1 + signExtend12 off)).zeroExtend 64)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, hv, execInstrBr]
  exact (PSteps.step hf hs (by simpa [SafeInstr, memAccess] using hsafe) hcold (PSteps.refl _)).of_eq (k' := 1) (c' := 1) rfl (by simp [instructionCycles])

/-- Cold level setup stopping at `pcO 153` (entry to native `NAT_CODE_bgs_climb`). -/
theorem level_start_cold {o : Own} (ok : o.OkSafe) {d : Nat} (hpc : s.pc = pcO 144) (c : Ctx o s) (hd : d < roundL o.r)
    (h23 : s.getReg .x23 = BitVec.ofNat 64 (roundL o.r - 1 - d)) :
    ∃ t k, k ≤ (if o.act then 9 else 7) ∧ ColdSteps s k k t ∧ t.pc = pcO 153 ∧ t.getReg .x24 = BitVec.ofNat 64 d ∧ t.getReg .x25 = BitVec.ofNat 64 (cap o.r d) ∧
      t.getReg .x26 = (if o.act then BitVec.ofNat 64 (o.sib d) else -1) ∧ Fr [.x5, .x24, .x25, .x26, .x27] [] s t := by
  have h1 := ok.1.r; have h2 := (shape o.r ok.1.r).1; have h3 := ok.1.F0; have h4 := ok.1.F1; have h5 := ok.1.F8; have h6 := ok.1.lf; have hFhi := ok.2
  have h16 : 2 ^ roundL o.r ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) h2
  have hx24 : BitVec.ofNat 64 (roundL o.r) - BitVec.ofNat 64 (roundL o.r - 1 - d) + 18446744073709551615#64 = BitVec.ofNat 64 d := by
    rw [bv_ofNat_sub (by omega) (by omega), show roundL o.r - (roundL o.r - 1 - d) = d + 1 by omega]; exact bv_add_neg_one (by omega)
  have s1 := blkC kA (by decide) hpc (by evS [kA.res, c.x2, bv_ofNat_add]; exact sav8Hi (by omega) (by unfold VM_HI at *; omega) (by omega))
  have f1 : Fr [.x5, .x24, .x25, .x26, .x27] [] s (kA.res.toState s) := frR rfl rfl _
  have a5 : (kA.res.toState s).getReg .x5 = BitVec.ofNat 64 (0xfffd38 + 8 * o.r + d) := by
    ev [kA.res, c.x2, c.x21, h23, bv_ofNat_add, c.rowP]
    rw [BitVec.add_assoc, hx24, bv_ofNat_add]
  have a24 : (kA.res.toState s).getReg .x24 = BitVec.ofNat 64 d := by ev [kA.res, c.x21, h23, hx24]
  have p1 : (kA.res.toState s).pc = pcO 148 := rfl
  generalize kA.res.toState s = t1 at *
  have ha5 : t1.getReg .x5 + signExtend12 0#12 = BitVec.ofNat 64 (0xfffd38 + 8 * o.r + d) := by rw [a5]; exact BitVec.add_zero _
  have s2 := cold_of_lbu (s := t1) (rd := .x25) (rs1 := .x5) (off := 0#12)
    (by rw [CodeAt.fetch_at (codeAt_sgGuest_of_sign codeAt_SG_bgs_build_owner) 148 0x0002cc83#32 rfl t1 p1]; rfl)
    (by rw [ha5]; exact av1 (by omega))
    (by rw [ha5]; exact Or.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold VM_HI; omega))
    (by rw [p1]; unfold ColdPC; decide)
  have hcap : (t1.getByte (t1.getReg .x5 + signExtend12 0#12)).zeroExtend 64 = BitVec.ofNat 64 (cap o.r d) := by
    rw [ha5, getByte_nat (by omega) (by omega) (by omega), f1.2 _ (by simp), c.row]; exact (row_facts o.r ok.1.r).1 d hd
  rw [hcap] at s2
  have f2 : Fr [.x5, .x24, .x25, .x26, .x27] [] t1 ((t1.setReg .x25 (BitVec.ofNat 64 (cap o.r d))).setPC (t1.pc + 4#64)) :=
    ⟨fun r hr => MachineState.getReg_setPC.trans (setReg_regsPreserved (by decide) _ _ r hr), fun _ _ => rfl⟩
  have b24 : ((t1.setReg .x25 (BitVec.ofNat 64 (cap o.r d))).setPC (t1.pc + 4#64)).getReg .x24 = BitVec.ofNat 64 d := a24
  have b25 : ((t1.setReg .x25 (BitVec.ofNat 64 (cap o.r d))).setPC (t1.pc + 4#64)).getReg .x25 = BitVec.ofNat 64 (cap o.r d) := rfl
  have p2 : ((t1.setReg .x25 (BitVec.ofNat 64 (cap o.r d))).setPC (t1.pc + 4#64)).pc = pcO 149 := by change t1.pc + 4#64 = _; rw [p1]; rfl
  generalize ((t1.setReg .x25 (BitVec.ofNat 64 (cap o.r d))).setPC (t1.pc + 4#64)) = t2 at *
  have f12 := f1.trans f2
  have s3 := blkC kC (by decide) p2 trivial
  have f3 : Fr [.x5, .x24, .x25, .x26, .x27] [] t2 (kC.res.toState t2) := frR rfl rfl _
  have h19 : t2.getReg .x19 = if o.act then BitVec.ofNat 64 o.lf else -1 := (f12.1 _ (by decide)).trans c.x19
  have p3 : (kC.res.toState t2).pc = if o.act then pcO 151 else pcO 153 := by
    ev [kC.res, h19]
    cases o.act
    · rfl
    · have : ∀ n < 16, (BitVec.ofNat 64 n).slt 0#64 = false := by decide
      simp only [if_true]; rw [this _ (by omega)]; rfl
  cases hact : o.act
  · simp only [hact, Bool.false_eq_true, if_false] at p3 ⊢
    exact ⟨kC.res.toState t2, 7, by decide, ((s1.trans s2).trans s3).of_eq rfl rfl, p3, b24, b25, rfl, f12.trans f3⟩
  · simp only [hact, if_true] at p3 h19 ⊢
    have s4 := blkC kD2 (by decide) p3 trivial
    have b23 : t2.getReg .x23 = BitVec.ofNat 64 (roundL o.r - 1 - d) := (f12.1 _ (by decide)).trans h23
    refine ⟨kD2.res.toState (kC.res.toState t2), 9, le_rfl, (((s1.trans s2).trans s3).trans s4).of_eq rfl rfl, rfl, b24, b25, ?_,
      (f12.trans f3).trans (frR rfl rfl _)⟩
    have e1 : (kC.res.toState t2).getReg .x19 = BitVec.ofNat 64 o.lf := h19
    have e2 : (kC.res.toState t2).getReg .x23 = BitVec.ofNat 64 (roundL o.r - 1 - d) := b23
    rw [Result.toState_getReg]
    simp only [kD2.res, RegFile.get, E.eval, BinOp.eval, e1, e2]
    have hdv : o.lf / 2 ^ (roundL o.r - 1 - d) ≤ o.lf := Nat.div_le_self _ _
    rw [bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega), shr_nat _ (by omega), xor1_nat (by omega)]; rfl

def midKHyb (r d : Nat) : Nat :=
  if r = 0 then (if d = 2 then 168 else 147) else if d = 0 then 84 else 105

theorem mid_run_cold {o : Own} (ok : o.Ok) {d : Nat} (hpc : s.pc = pcO 212) (hd : d < roundL o.r)
    (hd' : skipD o.r ≤ d) (h8 : s.getReg .x8 = BitVec.ofNat 64 o.r)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 (2 ^ (d + 1))) (h24 : s.getReg .x24 = BitVec.ofNat 64 d) :
    ∃ t k, 21 * k ≤ midKHyb o.r d ∧ ColdSteps s k k t ∧ t.pc = (if d = skipD o.r then pcO 215 else pcO 225) ∧
      t.getReg .x22 = BitVec.ofNat 64 (2 ^ d) ∧ t.getReg .x27 = BitVec.ofNat 64 0 ∧ Fr [.x5, .x22, .x27] [] s t := by
  have h2 := (shape o.r ok.r).1
  have hs16 : 2 ^ (d + 1) ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) (by omega)
  have st := blkC mA (by decide) hpc trivial
  have a22 : (mA.res.toState s).getReg .x22 = BitVec.ofNat 64 (2 ^ d) := by
    ev [mA.res, h22]; rw [shr_nat _ (by omega), pow_succ]; simp
  have su := blkC mB (by decide) (s := mA.res.toState s) rfl trivial
  let u := mB.res.toState (mA.res.toState s)
  have pu : u.pc = if d = 0 then pcO 215 else pcO 53 := by
    unfold u; ev [mB.res, mA.res, h24]
    have : d < 4 := by omega
    clear * - this; revert d; decide +kernel
  have fu : Fr [.x5, .x22, .x27] [] s u := (frR (r := mA.res) rfl rfl _).trans (frR rfl rfl _)
  by_cases h : d = 0
  · rw [if_pos h] at pu
    exact ⟨_, 4, by unfold midKHyb; split_ifs <;> decide, st.trans su, by rw [if_pos (by omega)]; exact pu, a22, rfl, fu⟩
  rw [if_neg h] at pu
  have sv := blkC mD (by decide) pu trivial
  let v := mD.res.toState u
  have pv : v.pc = if o.r = 0 then pcO 54 else pcO 225 := by
    have u8 : u.getReg .x8 = BitVec.ofNat 64 o.r := (fu.1 _ (by decide)).trans h8
    unfold v; ev [mD.res, u8]
    have hr := ok.r
    generalize o.r = r at *
    clear * - hr; revert r; decide +kernel
  have fv : Fr [.x5, .x22, .x27] [] s v := fu.trans (frR rfl rfl _)
  by_cases hr : o.r = 0
  · rw [if_pos hr] at pv
    have sw := blkC mE (by decide) pv trivial
    let w := mE.res.toState v
    have pw : w.pc = if d = 2 then pcO 56 else pcO 225 := by
      have v24 : v.getReg .x24 = BitVec.ofNat 64 d := h24
      unfold w; ev [mE.res, v24]
      have : d < 4 := by omega
      clear * - this; revert d; decide +kernel
    have fw : Fr [.x5, .x22, .x27] [] s w := fv.trans (frR rfl rfl _)
    simp only [skipD, hr, if_true]
    by_cases he : d = 2
    · rw [if_pos he] at pw
      exact ⟨_, 8, by simp [midKHyb, hr, he], (((st.trans su).trans sv).trans sw).trans (blkC mF (by decide) pw trivial),
        by rw [if_pos he]; rfl, a22, rfl, fw.trans (frR rfl rfl _)⟩
    · exact ⟨_, 7, by simp [midKHyb, hr, he], ((st.trans su).trans sv).trans sw, by simpa only [if_neg he] using pw, a22, rfl, fw⟩
  · rw [if_neg hr] at pv
    exact ⟨_, 5, by simp [midKHyb, hr, h], (st.trans su).trans sv, by rw [skipD, if_neg hr, if_neg h]; exact pv, a22, rfl, fv⟩

theorem qA_run_cold {n : Nat} (hpc : s.pc = pcO 255) (h23 : s.getReg .x23 = BitVec.ofNat 64 n) :
    ∃ t, ColdSteps s 2 2 t ∧ t.pc = pcO 144 ∧ t.getReg .x23 = BitVec.ofNat 64 (n + 1) ∧ Fr [.x23] [] s t :=
  ⟨qA.res.toState s, blkC qA (by decide) hpc trivial, rfl, by ev [qA.res, h23, bv_ofNat_add], frR rfl rfl _⟩

/-- Hybrid non-oracle cycle and step cost of `d` climb levels. -/
def climbKHyb (r : Nat) (act : Bool) : Nat → Nat
  | 0 => 0
  | d + 1 => (if act then 189 else 147) + (21 + (if act then 590 else 0) + 2 ^ (d + 1) * (695 + 22 * cap r d)) + midKHyb r d +
      if d = skipD r then 0 else 2 ^ d * 947 + 42 + climbKHyb r act d

theorem climb_step_hyb {o : Own} (ok : o.OkSafe) (d : Nat)
    (ih : ∀ e, d = e + 1 → skipD o.r ≤ e → ∀ (cur : List Node) (s : MachineState), s.pc = pcO 144 → Ctx o s →
      s.getReg .x22 = BitVec.ofNat 64 (2 ^ d) → s.getReg .x23 = BitVec.ofNat 64 (roundL o.r - d) → (Arr s 0x5c200 (2 ^ d) fun j => cur.getD j 0) →
      TRun s (ftsClimbM o.pos o.r o.ow o.lf o.ds d cur) (climbKHyb o.r o.act d) (climbB o.r d) fun t x => TopAt o s t d x)
    (cur : List Node) (hs : skipD o.r ≤ d) (hd : d < roundL o.r) (hpc : s.pc = pcO 144) (c : Ctx o s)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 (2 ^ (d + 1))) (h23 : s.getReg .x23 = BitVec.ofNat 64 (roundL o.r - 1 - d)) (hcur : Arr s 0x5c200 (2 ^ (d + 1)) fun j => cur.getD j 0) :
    TRun s (ftsClimbM o.pos o.r o.ow o.lf o.ds (d + 1) cur) (climbKHyb o.r o.act (d + 1)) (climbB o.r (d + 1)) fun t x => TopAt o s t (d + 1) x := by
  have hsm := ok.1.slot_le hd; have hF0 := ok.1.F0; have hF1 := ok.1.F1; have hd0 := ok.1.d0; have hd1 := ok.1.d1
  have hL := (shape o.r ok.1.r).1
  have hs16 : 2 ^ (d + 1) ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) (by omega)
  have h2d : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ]; omega
  have hW1 := subW1 o d hs
  have hW0 : Sub [] (climbW o (d + 1)) := by simp [Sub]
  have hW3 : Sub [hbR, (0x5c200, 0x5c400)] (climbW o (d + 1)) := by simp [Sub, climbW]
  have hcw : Sub (endR :: edR o d) (cWr o) := by
    intro r hr
    simp only [edR, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨(0x5c200, 0x5c600), by simp [cWr], by simp, by simp⟩
    · exact ⟨hbR, by simp [cWr], le_rfl, le_rfl⟩
    · exact ⟨(o.F + 120, o.F + 144), by simp [cWr], le_rfl, le_rfl⟩
    · split
      · exact ⟨(0x2000, 0x2600), by simp [cWr], by simp only; omega, by simp only; omega⟩
      · exact ⟨hbR, by simp [cWr], le_rfl, le_rfl⟩
  obtain ⟨t1, k1, hk1, s1, p1, a24, a25, a26, f1⟩ := level_start_cold ok hpc c hd h23
  have C1 : Ctx o t1 := c.frame ok.1 f1 (by decide) (by simp [Sub])
  rw [ftsClimbM]
  refine (TRun.steps (c := if o.act then 189 else 147) s1 (by split_ifs at hk1 ⊢ <;> omega) (by split_ifs at hk1 ⊢ <;> omega)
    (TRun.bind (chains_run_hyb ok p1 C1 hd ((f1.1 _ (by decide)).trans h22) a24 a25 a26 (hcur.frame f1.2 (by omega) (by simp)))
      (K' := midKHyb o.r d + if d = skipD o.r then 0 else 2 ^ d * 947 + 42 + climbKHyb o.r o.act d)
      (B' := if d = skipD o.r then 0 else 2 ^ d + climbB o.r d) fun t2 ch h2 => ?_)).mono (by rw [climbKHyb]; omega) le_rfl fun _ _ h => h
  obtain ⟨_, p2, f2, e2, ed2⟩ := h2
  have C2 : Ctx o t2 := C1.frame ok.1 f2 (by decide) hcw
  obtain ⟨t3, k3, hk3, s3, p3, b22, b27, f3⟩ := mid_run_cold ok.1 p2 hd hs C2.x8 (by rw [f2.1 _ (by decide), f1.1 _ (by decide)]; exact h22) ((f2.1 _ (by decide)).trans a24)
  have C3 : Ctx o t3 := C2.frame ok.1 f3 (by decide) (by simp [Sub])
  have F3 : Fr cClob (climbW o (d + 1)) s t3 := ((f1.weaken (by decide) hW0).trans (f2.weaken (by decide) hW1)).trans (f3.weaken (by decide) hW0)
  have ed3 : o.act → Nd t3 (o.slot d) (ch.getD (o.sib d) 0).2 := fun h => (ed2 h).frame f3.2 (by omega) (by simp)
  have e3 : Arr t3 0x5c400 (2 ^ (d + 1)) fun j => (ch.map Prod.fst).getD j 0 := fun j hj => by
    simp only [getD_fst]; exact (e2.frame f3.2 (by omega) (by simp)) j hj
  refine TRun.steps (c := midKHyb o.r d) s3 (by omega) (by omega) ?_
  have stop : (d = 0 ∨ o.r = 0 ∧ d = 2) ↔ d = skipD o.r := by unfold skipD at *; split_ifs at * <;> omega
  by_cases h : d = skipD o.r
  · rw [if_pos h] at p3
    simp only [if_pos (stop.mpr h), if_pos h]
    have count : 2 ^ d = ownerPairs o.r := by rw [h]; unfold skipD ownerPairs; split <;> rfl
    rw [h2d, count] at e3
    rw [count] at b22
    refine TRun.ret ⟨p3, F3, b22, e3, by simp [h], fun ha e he => ?_⟩
    obtain rfl : e = 0 := by omega
    rw [Nat.add_zero, ← h]
    exact ed3 ha
  · rw [if_neg h] at p3
    simp only [if_neg (mt stop.mp h), if_neg h]
    refine (TRun.bind (nodes_run_hyb ok.1 p3 C3 hd b22 (by rw [f3.1 _ (by decide), f2.1 _ (by decide)]; exact a24) b27 e3)
      (K' := 42 + climbKHyb o.r o.act d) (B' := climbB o.r d) fun t4 nxt h4 => ?_).mono (by omega) (by omega) fun _ _ h => h
    obtain ⟨_, p4, f4, e4⟩ := h4
    have C4 : Ctx o t4 := C3.frame ok.1 f4 (by decide) (by simp [Sub, cWr])
    obtain ⟨t5, s5, p5, a23, f5⟩ := qA_run_cold p4 (by rw [f4.1 _ (by decide), f3.1 _ (by decide), f2.1 _ (by decide), f1.1 _ (by decide)]; exact h23)
    rw [show roundL o.r - 1 - d + 1 = roundL o.r - d by omega] at a23
    have C5 : Ctx o t5 := C4.frame ok.1 f5 (by decide) (by simp [Sub])
    have F5 : Fr cClob (climbW o (d + 1)) s t5 := (F3.trans (f4.weaken (by decide) hW3)).trans (f5.weaken (by decide) hW0)
    have ed5 : o.act → Nd t5 (o.slot d) (ch.getD (o.sib d) 0).2 := fun h => ((ed3 h).frame f4.2 (by omega) (by simp; omega)).frame f5.2 (by omega) (by simp)
    have e5 := e4.frame f5.2 (by omega) (by simp)
    refine (TRun.steps (c := 42) s5 (by decide) (by decide)
      (TRun.bind (ih (d - 1) (by omega) (by omega) nxt t5 p5 C5 (by rw [f5.1 _ (by decide), f4.1 _ (by decide)]; exact b22) a23 e5) (K' := 0) (B' := 0)
        fun t6 x h6 => TRun.ret ?_)).mono (by omega) le_rfl fun _ _ h => h
    refine ⟨h6.pc, F5.trans (h6.fr.weaken (fun _ h => h) (subW2 o d)), h6.count, h6.arr, by simp only [List.length_append, List.length_singleton, h6.len]; omega, fun ha e he => ?_⟩
    simp only [getD_push, h6.len]
    rcases (show e < d - skipD o.r ∨ e = d - skipD o.r by omega) with he' | rfl
    · rw [if_pos he']; exact h6.eds ha e he'
    · rw [if_neg (by omega), if_pos rfl, Nat.add_sub_of_le hs]
      exact (ed5 ha).frame h6.fr.2 (by omega) (slot_out ok.1 hd)

theorem climb_run_hyb {o : Own} (ok : o.OkSafe) : ∀ (d : Nat) (cur : List Node) (s : MachineState), skipD o.r ≤ d → d < roundL o.r → s.pc = pcO 144 → Ctx o s →
    s.getReg .x22 = BitVec.ofNat 64 (2 ^ (d + 1)) → s.getReg .x23 = BitVec.ofNat 64 (roundL o.r - 1 - d) → (Arr s 0x5c200 (2 ^ (d + 1)) fun j => cur.getD j 0) →
    TRun s (ftsClimbM o.pos o.r o.ow o.lf o.ds (d + 1) cur) (climbKHyb o.r o.act (d + 1)) (climbB o.r (d + 1)) fun t x => TopAt o s t (d + 1) x
  | 0, cur, _, hs, hd, hpc, c, h22, h23, hcur => climb_step_hyb ok 0 (fun e he => by omega) cur hs hd hpc c h22 h23 hcur
  | d + 1, cur, _, hs, hd, hpc, c, h22, h23, hcur => climb_step_hyb ok (d + 1) (fun e he he' cur s hpc c h22 h23 hcur => by
      refine climb_run_hyb ok d cur s (by omega) (by omega) hpc c h22 ?_ hcur
      rw [h23]; congr 1; omega) cur hs hd hpc c h22 h23 hcur

theorem eA_run_cold {F dst : Nat} (hpc : s.pc = pcO 0) (hF8 : F % 8 = 0) (hFhi : VM_HI ≤ F) (hF1 : F + 144 ≤ 0x1000000) (h2 : s.getReg .x2 = BitVec.ofNat 64 (F + 144))
    (h14 : s.getReg .x14 = BitVec.ofNat 64 dst) :
    ∃ t, ColdSteps s 19 19 t ∧ t.pc = pcO 19 ∧ t.getReg .x2 = BitVec.ofNat 64 F ∧ t.getReg .x8 = s.getReg .x10 ∧ t.getReg .x9 = s.getReg .x11 ∧
      t.getReg .x18 = s.getReg .x12 ∧ t.getReg .x19 = s.getReg .x13 ∧ t.getReg .x3 = s.getReg .x3 ∧ t.getReg .x4 = s.getReg .x4 ∧ Saved s F t ∧
      t.getMem (BitVec.ofNat 64 (F + 104)) = BitVec.ofNat 64 dst ∧ MemEqOutside [(F, F + 112)] s t := by
  have hF : F + 144 ≤ 2 ^ 63 := by omega
  have hm : ∀ x, (eA.res.toState s).getMem x = memEval s eA.res.st.mem x := fun _ => rfl
  refine ⟨eA.res.toState s, blkC eA (by decide) hpc ?_, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · evS [eA.res, h2, wrap144, Nat.reduceSub, Nat.reduceLeDiff, Nat.reduceLT, Nat.add_zero]
    repeat' apply And.intro
    all_goals exact sav8Hi (by omega) (by unfold VM_HI at *; omega) (by omega)
  · ev [eA.res, h2, wrap144, Nat.reduceSub, Nat.reduceLeDiff, Nat.reduceLT, Nat.add_zero]
  · intro q hq
    simp only [savedL, List.mem_cons, List.not_mem_nil, or_false] at hq
    rw [hm]
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [eA.res, memEval, Addr.eval, E.eval, h2, wrap144, Nat.reduceSub, Nat.reduceLeDiff, Nat.reduceLT, off_inj hF, Nat.reduceEqDiff, if_true, if_false]
  · rw [hm]
    simp only [eA.res, memEval, Addr.eval, E.eval, h2, h14, wrap144, Nat.reduceSub, Nat.reduceLeDiff, Nat.reduceLT, off_inj hF, Nat.reduceEqDiff, if_true, if_false]
  · refine SymState.memEqOutside s _ fun kv hkv a ha => ?_
    have h0 := ha _ (List.mem_singleton.mpr rfl)
    have hn : ∀ k, k < 112 → a ≠ BitVec.ofNat 64 (F + k) := by
      rintro k hk rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at h0; simp only at h0; omega
    simp only [eA.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Addr.eval, E.eval, h2, wrap144, Nat.reduceSub, Nat.reduceLeDiff, Nat.reduceLT] <;> exact hn _ (by decide)

theorem eB_run_cold {F r ow pos : Nat} (hpc : s.pc = pcO 19) (hF8 : F % 8 = 0) (hFhi : VM_HI ≤ F) (hF1 : F + 144 ≤ 0xfffa70) (hr : r < 15) (how : ow < 2 ^ 16) (hp : pos < 2 ^ 40)
    (h2 : s.getReg .x2 = BitVec.ofNat 64 F) (h8 : s.getReg .x8 = BitVec.ofNat 64 r) (h9 : s.getReg .x9 = BitVec.ofNat 64 ow)
    (hpos : s.getMem 0x10e0#64 = BitVec.ofNat 64 pos) (hrow : s.getMem (BitVec.ofNat 64 (0xfffd38 + 8 * r)) = rowW r) :
    ∃ t, ColdSteps s 13 13 t ∧ t.pc = (if r = 14 then pcO 32 else pcO 110) ∧ t.getReg .x20 = BitVec.ofNat 64 (bgsWord1 pos 0 ow) ∧
      (r ≠ 14 → t.getReg .x21 = BitVec.ofNat 64 (roundL r)) ∧ t.getMem (BitVec.ofNat 64 (F + 112)) = BitVec.ofNat 64 (0xfffd38 + 8 * r) ∧
      Fr [.x5, .x6, .x7, .x20, .x21] [(F + 112, F + 120)] s t := by
  have hA : r * 8 + 0xfffd38 = 0xfffd38 + 8 * r := by omega
  have hw : BitVec.ofNat 64 pos ||| BitVec.ofNat 64 ow <<< 48 = BitVec.ofNat 64 (bgsWord1 pos 0 ow) := by
    rw [bv_or_shift_eq_add (by omega) (by decide) (by omega)]; congr 1; unfold bgsWord1; omega
  have hm : ∀ x, (eB.res.toState s).getMem x = if x = BitVec.ofNat 64 (F + 112) then BitVec.ofNat 64 (0xfffd38 + 8 * r) else s.getMem x := fun x => by
    rw [Result.toState_getMem]; ev [eB.res, memEval, h2, h8, shl_nat, bv_ofNat_add, hA]
  refine ⟨eB.res.toState s, blkC eB (by decide) hpc ?_, ?_, ?_, fun h14 => ?_, by rw [hm, if_pos rfl], SymState.regsPreserved rfl s _, fun x hx => ?_⟩
  · evS [eB.res, h2, h8, shl_nat, bv_ofNat_add]
    repeat' apply And.intro
    all_goals first | omega | (rw [Ne, ofNat_inj (by omega) (by omega)]; omega) | exact sav1Hi (by omega) (by omega) | exact sav8Hi (by omega) (by unfold VM_HI at *; omega) (by omega)
  · ev [eB.res, h8]
    by_cases h : r = 14
    · subst h; rfl
    · rw [if_neg h, if_pos (by simpa using fun e => h ((ofNat_inj (a := r) (b := 14) (by omega) (by omega)).mp e))]; rfl
  · ev [eB.res, h9, hpos]; exact hw
  · ev [eB.res, h8, shl_nat, bv_ofNat_add, hA, hrow]; exact (row_facts r hr).2.1 h14
  · have hx := hx _ (List.mem_singleton.mpr rfl)
    rw [hm, if_neg]
    rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at hx; simp only at hx; omega

theorem copy_one_cold {p dst n : Nat} {nd : Node} (hpc : s.pc = pcO 257)
    (h5 : s.getReg .x5 = BitVec.ofNat 64 p) (h29 : s.getReg .x29 = BitVec.ofNat 64 dst)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 (n + 1)) (hn : n < 8)
    (hp8 : p % 8 = 0) (hp : p + 24 ≤ 0x5c600) (hd8 : dst % 8 = 0) (hd : dst + 24 ≤ 0xd0000) (hnod : Nd s p nd) :
    ∃ t, ColdSteps s 11 11 t ∧ t.pc = (if n = 0 then pcO 224 else pcO 257) ∧
      t.getReg .x5 = BitVec.ofNat 64 (p + 32) ∧ t.getReg .x29 = BitVec.ofNat 64 (dst + 32) ∧
      t.getReg .x22 = BitVec.ofNat 64 n ∧ Nd t dst nd ∧ Fr cClob [(dst, dst + 24)] s t := by
  have hm := store3 (s := s) (t := eC.res.toState s) (a := dst) (nd := nd) (fun _ => rfl) (by omega)
    (by ev [h29]; simp) (by ev [h29, bv_ofNat_add]) (by ev [h29, bv_ofNat_add])
    (by ev [h5]; exact hnod.1) (by ev [h5, bv_ofNat_add]; exact hnod.2.1) (by ev [h5, bv_ofNat_add]; exact hnod.2.2)
  have st := blkC eC (by decide) hpc (by
    evS [eC.res, h5, h29, bv_ofNat_add, BitVec.add_zero]
    repeat' apply And.intro
    all_goals exact sav8Lo (by omega) (by omega))
  have su := blkC outNext (by decide) (s := eC.res.toState s) rfl trivial
  have ft : Fr cClob [(dst, dst + 24)] s (eC.res.toState s) := ⟨SymState.regsPreserved rfl _ _, hm.2⟩
  have fu : Fr cClob [] (eC.res.toState s) (outNext.res.toState (eC.res.toState s)) := frR rfl rfl _
  refine ⟨_, st.trans su, ?_, ?_, ?_, ?_, hm.1.frame fu.2 (by omega) (by simp), ft.trans (fu.weaken (fun _ h => h) (by simp [Sub]))⟩
  · ev [outNext.res, eC.res, h22]
    clear * - hn; revert n; decide +kernel
  · ev [outNext.res, eC.res, h5, bv_ofNat_add]
  · ev [outNext.res, eC.res, h29, bv_ofNat_add]
  · ev [outNext.res, eC.res, h22]
    clear * - hn; revert n; decide +kernel

theorem copy_all_cold {o : Own} (ok : o.OkSafe) {xs : List Node} (hpc : s.pc = pcO 215) (h2 : s.getReg .x2 = BitVec.ofNat 64 o.F)
    (hout : s.getMem (BitVec.ofNat 64 (o.F + 104)) = BitVec.ofNat 64 o.dst)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 (ownerPairs o.r))
    (arr : Arr s 0x5c400 (2 * ownerPairs o.r) fun j => xs.getD j 0) :
    ∃ t, ColdSteps s (5 + 2 * ownerPairs o.r * 11) (5 + 2 * ownerPairs o.r * 11) t ∧
      t.pc = pcO 224 ∧ Fr cClob [(o.dst, o.dst + 64 * ownerPairs o.r)] s t ∧
      Arr t o.dst (2 * ownerPairs o.r) fun j => xs.getD j 0 := by
  let N := 2 * ownerPairs o.r
  have hn : N = 2 ∨ N = 8 := by unfold N ownerPairs; split <;> decide
  have h8 := ok.1.F8; have hF := ok.1.F1; have hd0 := ok.1.d0; have hd1 := ok.1.d1; have hd8 := ok.1.d8; have hFhi := ok.2
  have st := blkC outInit (by decide) hpc (by
    evS [outInit.res, h2, bv_ofNat_add]
    exact sav8Hi (by omega) (by unfold VM_HI at *; omega) (by omega))
  have loop : ∀ i ≤ N, ∃ t, ColdSteps s (5 + i * 11) (5 + i * 11) t ∧
      t.pc = (if i = N then pcO 224 else pcO 257) ∧
      t.getReg .x5 = BitVec.ofNat 64 (0x5c400 + 32 * i) ∧
      t.getReg .x29 = BitVec.ofNat 64 (o.dst + 32 * i) ∧
      t.getReg .x22 = BitVec.ofNat 64 (N - i) ∧
      Fr cClob [(o.dst, o.dst + 32 * N)] s t ∧ Arr t o.dst i fun j => xs.getD j 0 := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨_, st, by rw [if_neg (by omega)]; rfl, rfl, ?_, ?_, frR rfl rfl _, fun _ hj => by omega⟩
      · ev [outInit.res, h2, bv_ofNat_add, hout, Nat.mul_zero, Nat.add_zero]
      · ev [outInit.res, h22, shl_nat, Nat.sub_zero, N, mul_comm]
    | succ i ih =>
      intro hi
      obtain ⟨u, su, pu, u5, u29, u22, fu, au⟩ := ih (by omega)
      rw [if_neg (by omega)] at pu
      rw [show N - i = N - (i + 1) + 1 by omega] at u22
      have hu := (arr i hi).frame fu.2 (by omega) (by simp; omega)
      obtain ⟨v, sv, pv, v5, v29, v22, nv, fv⟩ := copy_one_cold pu u5 u29 u22 (by omega) (by omega) (by omega) (by omega) (by omega) hu
      refine ⟨v, (su.trans sv).of_eq (by omega) (by omega), ?_, ?_, ?_, v22, fu.trans (fv.weaken (fun _ h => h) (by simp [Sub]; omega)), ?_⟩
      · rw [pv]; split_ifs <;> first | rfl | omega
      · rw [v5]; congr 1
      · rw [v29]; congr 1
      · intro j hj
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
        · exact (au j h).frame fv.2 (by omega) (by simp; omega)
        · exact nv
  obtain ⟨u, su, pu, _, _, _, fu, au⟩ := loop N le_rfl
  rw [if_pos rfl] at pu
  rw [show 32 * N = 64 * ownerPairs o.r by unfold N; omega] at fu
  exact ⟨u, su, pu, fu, au⟩

theorem end_run_cold {u : MachineState} {F : Nat} (hpc : u.pc = pcO 224) (hF8 : F % 8 = 0) (hFhi : VM_HI ≤ F) (hF1 : F + 144 ≤ 0x1000000)
    (h2 : u.getReg .x2 = BitVec.ofNat 64 F) (hs : Saved s F u) :
    ∃ t, ColdSteps u 19 19 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x2 = BitVec.ofNat 64 (F + 144) ∧ t.getReg .x3 = u.getReg .x3 ∧
      t.getReg .x4 = u.getReg .x4 ∧ (∀ q ∈ savedL, t.getReg q.2 = s.getReg q.2) ∧ MemEqOutside [] u t := by
  have a := blkC outDone (by decide) hpc trivial
  have b := blkC outStack (by decide) (s := outDone.res.toState u) rfl trivial
  have d := blkC outJ (by decide) (s := outStack.res.toState (outDone.res.toState u)) rfl trivial
  let v := outJ.res.toState (outStack.res.toState (outDone.res.toState u))
  have v2 : v.getReg .x2 = BitVec.ofNat 64 F := h2
  have v5 : v.getReg .x5 = BitVec.ofNat 64 (F + 144) := by
    unfold v; ev [outJ.res, outStack.res, outDone.res, h2, bv_ofNat_add]
  have s2 := symRun_cold_sound eD codeAt_SG_restore v rfl (by
    evS [eD.res, v2, bv_ofNat_add, BitVec.add_zero]
    repeat' apply And.intro
    all_goals exact sav8Hi (by omega) (by unfold VM_HI at *; omega) (by omega))
  refine ⟨_, ((a.trans b).trans d).trans s2, ?_, v5, rfl, rfl, fun q hq => ?_, fun _ _ => rfl⟩
  · ev [eD.res, v2]
    have h := hs (0, .x1) (by decide)
    simp only [Nat.add_zero] at h
    exact congrArg (· &&& ~~~1#64) h
  · have h : v.getMem (BitVec.ofNat 64 (F + q.1)) = s.getReg q.2 := hs q hq
    simp only [savedL, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      ev [eD.res, v2, bv_ofNat_add] <;> exact h

/-- Hybrid non-oracle cycle and step cost of the leaf stage per round. -/
def leafKHyb (r : Nat) : Nat :=
  if r = 14 then 6245 else if r = 0 then 15251 else if r = 1 then 9891 else 4683

theorem leavesA_hyb {o : Own} {mg : List (List Node)} (row : RowAt s o.r mg) (ok : o.Ok) (hr : o.r ≠ 14) {src : Nat} {tops : List (Node × Node)} (seed : List Node)
    {U : Nat} (hlen : mg.length = smGroups U o.r) (howU : o.ow < nOwners U o.r) (hu : U = 16 ∨ U = 32 ∨ U = 64) (hpc : s.pc = pcO 110) (c : Ctx o s)
    (how : o.ow < 512) (h9 : s.getReg .x9 = BitVec.ofNat 64 o.ow) (h18 : s.getReg .x18 = BitVec.ofNat 64 src) (hs8 : src % 8 = 0) (hlo : 0xa0000 ≤ src) (hhi : src + 0x8000 ≤ 0xb0000)
    (ht : ∀ x < 2 ^ roundL o.r, Nd s (src + 64 * child o.r o.ow x) (tops.getD (child o.r o.ow x) 0).1 ∧ Nd s (src + 64 * child o.r o.ow x + 32) (tops.getD (child o.r o.ow x) 0).2) :
    TRun s (ftsLeavesM seed o.pos o.r o.ow tops mg (o.ds.getD 2 0)) (leafKHyb o.r) (leafB o.r) (LeavesAt o s) := by
  have hr14 : o.r < 14 := by have := ok.r; omega
  have hL := (shape o.r ok.r).1
  have hL16 : 2 ^ roundL o.r ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) hL
  have hbc : ∀ x < 2 ^ roundL o.r, child o.r o.ow x = o.ow * 2 ^ roundL o.r % 512 + x := fun x hx => child_eq hr14 hx
  have hbm : o.ow * 2 ^ roundL o.r % 512 + 16 ≤ 512 + 16 := by omega
  have s1 := blkC iA (by decide) hpc trivial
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
  have hK : 105 + ((if 1 ≤ o.r then 2 ^ roundL o.r * (if o.r = 1 then 609 else 567) else 2 ^ roundL o.r * 944) + 42) ≤ leafKHyb o.r := by
    unfold leafKHyb roundL; split_ifs <;> omega
  refine (TRun.steps (c := 105) s1 (by decide) (by decide) (K := (if 1 ≤ o.r then 2 ^ roundL o.r * (if o.r = 1 then 609 else 567) else 2 ^ roundL o.r * 944) + 42) (B := leafB o.r) ?_).mono
    hK le_rfl fun _ _ h => h
  generalize iA.res.toState s = t1 at *
  have hT : ∀ x < 2 ^ roundL o.r, Nd t1 (src + 64 * (o.ow * 2 ^ roundL o.r % 512 + x)) (tops.getD (o.ow * 2 ^ roundL o.r % 512 + x) 0).1 ∧
      Nd t1 (src + 64 * (o.ow * 2 ^ roundL o.r % 512 + x) + 32) (tops.getD (o.ow * 2 ^ roundL o.r % 512 + x) 0).2 := fun x hx => by
    have h := ht x hx
    rw [hbc x hx] at h
    exact ⟨h.1.frame f1.2 (by omega) (by simp), h.2.frame f1.2 (by omega) (by simp)⟩
  refine TRun.andThen (c := 42) (P := fun t as => as.length = 2 ^ roundL o.r ∧ t.pc = pcO 142 ∧
    Fr (.x24 :: callerClob) [hbR, curR] t1 t ∧ Arr t 0x5c200 (2 ^ roundL o.r) fun j => (as.getD j 0).1) ?_ ?_
  · rw [leafB, if_neg hr]
    by_cases hm : 1 ≤ o.r
    · rw [if_pos hm, if_pos hm, if_pos hm]
      have hmg : mg.length ≤ 1024 := by have := (owner_room hu o.r ok.r).2.1; omega
      exact lookup_loop_hyb hr14 hm how hlen howU hu hbc (row_frame hmg row f1.2 (by simp)) p1
        ((f1.1 _ (by decide)).trans c.x8) ((f1.1 _ (by decide)).trans h9) a23 a24 a25
    · rw [if_neg hm, if_neg hm, if_neg hm]
      simpa only [Nat.mul_one] using gl_loop_hyb (r := o.r) (ow := o.ow) (pos := o.pos) (tops := tops) p1 (by omega) hL
        ((f1.1 _ (by decide)).trans c.x8) ((f1.1 _ (by decide)).trans h18)
        ((f1.1 _ (by decide)).trans c.x20) a23 a24 a25 hs8 (by omega) (by omega) hbc hT
  rintro t2 lv ⟨_, p2, f2, e2⟩
  have f3 : Fr lClob (leafW o) t2 (iB.res.toState t2) := frR rfl rfl _
  have F2 : Fr lClob (leafW o) s t2 := (f1.weaken (by decide) (by simp [Sub])).trans (f2.weaken (by decide) (by simp [Sub, leafW]))
  have C2 : Ctx o t2 := (c.frame ok f1 (by decide) (by simp [Sub])).frame ok f2 (by decide) (by simp [Sub, cWr])
  have f3' : Fr cClob [] t2 (iB.res.toState t2) := frR rfl rfl _
  exact ⟨iB.res.toState t2, 2, 2, by decide, by decide, blkC iB (by decide) p2 trivial, rfl, C2.frame ok f3' (fun _ h => h) (by simp [Sub]),
    (f2.1 .x25 (by decide)).trans a25, rfl, F2.trans f3, e2.frame f3'.2 (by omega) (by simp), fun _ h => absurd h hr⟩

theorem leavesB_hyb (mg : List (List Node)) {o : Own} (ok : o.Ok) (hr : o.r = 14) (tops : List (Node × Node)) {seed : List Node}
    (hpc : s.pc = pcO 33) (c : Ctx o s) (hseed : SeedsAt s seed) (how : o.ow < 512) (h9 : s.getReg .x9 = BitVec.ofNat 64 o.ow) :
    TRun s (ftsLeavesM seed o.pos o.r o.ow tops mg (o.ds.getD 2 0)) 6224 (leafB o.r) (LeavesAt o s) := by
  have hL : roundL o.r = 2 := (shape o.r ok.r).2.2.1 hr
  unfold ftsLeavesM
  rw [if_pos hr]
  have sa := blkC gA (by decide) hpc trivial
  have sc := blkC gC (by decide) (s := gA.res.toState s) rfl trivial
  let t1 := gC.res.toState (gA.res.toState s)
  have f1 : Fr [.x5, .x23, .x24] [] s t1 := (frR (r := gA.res) rfl rfl _).trans (frR rfl rfl _)
  have hs : Seeds t1 o.ow (fun x => seed.getD (4 * o.ow + x) 0) := by
    refine ⟨?_, how, fun j hj => ?_⟩
    · unfold t1; ev [gC.res, gA.res, h9, shl_nat, bv_ofNat_add, seedBase]; congr 1; omega
    · obtain ⟨⟨h0, h1⟩, hb⟩ := hseed (4 * o.ow + j) (by omega)
      rw [bv_ofNat_add] at h1
      rw [show seedBase o.ow + 16 * j = 0x611000 + 16 * (4 * o.ow + j) by unfold seedBase; omega]
      refine ⟨(f1.2 _ (by simp)).trans (h0.trans ?_), (f1.2 _ (by simp)).trans (h1.trans ?_), ?_⟩
      · apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, nodeLo0, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
      · apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, nodeLo1, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
      · rw [nodeHiBit, ← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
        simp only [decide_eq_true_eq]
        split <;> omega
  have gs := guards_run_hyb ok hr (s := t1) rfl (c.frame ok f1 (by decide) (by simp [Sub])) rfl hs
  refine (TRun.steps (c := 105) (sa.trans sc) (by decide) (by decide) (TRun.andThen (c := 63) gs ?_)).mono
    (by decide) (by rw [leafB, if_pos hr]) fun _ _ h => h
  rintro t2 lv ⟨_, p2, f2, e2, g2⟩
  have hsub : Sub (g14R o) (cWr o) := by cases h : o.act <;> simp [Sub, g14R, cWr, h]
  have C2 : Ctx o t2 := (c.frame ok f1 (by decide) (by simp [Sub, cWr])).frame ok f2 (by decide) hsub
  have s3 := blkC gJ (by decide) p2 trivial
  have p3 : (gJ.res.toState t2).pc = pcO 143 := rfl
  have s4 := blkC iC (by decide) p3 trivial
  have f3 : Fr cClob [] t2 (iC.res.toState (gJ.res.toState t2)) := (frR rfl rfl [] : Fr cClob [] t2 (gJ.res.toState t2)).trans (frR rfl rfl _)
  have F2 : Fr lClob (leafW o) s t2 := (f1.weaken (by decide) (by simp [Sub, leafW])).trans (f2.weaken (by decide) (by
    cases h : o.act <;> simp [Sub, g14R, leafW, h, hr]))
  refine ⟨iC.res.toState (gJ.res.toState t2), 3, 3, by decide, by decide, (s3.trans s4).of_eq rfl rfl, rfl, C2.frame ok f3 (fun _ h => h) (by simp [Sub]), by rw [hL]; rfl, rfl,
    F2.trans (f3.weaken (by decide) (by simp [Sub])), by rw [hL]; exact e2.frame f3.2 (by decide) (by simp), fun ha _ => (g2 ha).frame f3.2 (by decide) (by simp)⟩

theorem cost_all_hyb : ∀ r < 15, ∀ act,
    672 + (leafKHyb r + (climbKHyb r act (roundL r) + (5 + 2 * ownerPairs r * 11 + 19) * 21)) ≤ ownCHyb r act ∧
    leafB r + climbB r (roundL r) ≤ ownB r := by decide +kernel

theorem owner_run_hyb {o : Own} {mg : List (List Node)} (row : RowAt s o.r mg) (ok : o.OkSafe) {src : Nat} {tops : List (Node × Node)} {seed : List Node}
    {U : Nat} (hlen : mg.length = smGroups U o.r) (howU : o.ow < nOwners U o.r) (hu : U = 16 ∨ U = 32 ∨ U = 64)
    (hpc : s.pc = SG_PC_bgs_build_owner) (how : o.ow < 512) (hp : o.pos < 2 ^ 40)
    (h2 : s.getReg .x2 = BitVec.ofNat 64 (o.F + 144)) (h10 : s.getReg .x10 = BitVec.ofNat 64 o.r) (h11 : s.getReg .x11 = BitVec.ofNat 64 o.ow)
    (h12 : s.getReg .x12 = BitVec.ofNat 64 src) (h13 : s.getReg .x13 = if o.act then BitVec.ofNat 64 o.lf else -1) (h14 : s.getReg .x14 = BitVec.ofNat 64 o.dst)
    (hpos : s.getMem 0x10e0#64 = BitVec.ofNat 64 o.pos) (hrow : s.getMem (BitVec.ofNat 64 (0xfffd38 + 8 * o.r)) = rowW o.r)
    (hdig : ∀ d < (caps o.r).length, s.getMem (BitVec.ofNat 64 (0x1240 + 8 * d)) = BitVec.ofNat 64 (o.ds.getD d 0)) (hseed : o.r = 14 → SeedsAt s seed)
    (hs8 : src % 8 = 0) (hlo : 0xa0000 ≤ src) (hhi : src + 0x8000 ≤ 0xb0000)
    (ht : o.r ≠ 14 → ∀ x < 2 ^ roundL o.r, Nd s (src + 64 * child o.r o.ow x) (tops.getD (child o.r o.ow x) 0).1 ∧
      Nd s (src + 64 * child o.r o.ow x + 32) (tops.getD (child o.r o.ow x) 0).2) :
    TRun s (ftsOwnerM seed o.pos o.r tops mg o.lf o.ds o.ow) (ownCHyb o.r o.act) (ownB o.r) (Done o s) := by
  have h1 := ok.1.r; have hF8 := ok.1.F8; have hF0 := ok.1.F0; have hF1 := ok.1.F1; have hd8 := ok.1.d8; have hd0 := ok.1.d0; have hd1 := ok.1.d1; have hFhi := ok.2
  have hstack : 0xdd3000 ≤ o.F := by unfold VM_HI at hFhi; omega
  have hc4 : (caps o.r).length ≤ 4 := by unfold caps; split_ifs <;> decide
  have hL := shape o.r ok.1.r
  have hL16 : 2 ^ roundL o.r ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) hL.1
  obtain ⟨t1, s1, p1, a2, a8, a9, a18, a19, a3, a4, sv1, o1, m1⟩ := eA_run_cold hpc hF8 hFhi (by omega) h2 h14
  have key1 : ∀ a, a + 8 ≤ 0x1000000 → (a < 0x200000 ∨ 0xfffa70 ≤ a) → t1.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a ha h => mem_nat m1 (by omega) (by simp; omega)
  obtain ⟨t2, s2, p2, b20, b21, r2, f2⟩ := eB_run_cold (r := o.r) (ow := o.ow) (pos := o.pos) p1 hF8 hFhi hF1 h1 (by omega) hp a2 (a8.trans h10) (a9.trans h11)
    ((key1 0x10e0 (by decide) (by decide)).trans hpos) ((key1 _ (by omega) (by omega)).trans hrow)
  have m2 : MemEqOutside [(o.F, o.F + 144)] s t2 := fun a ha => by
    have ha := ha _ (List.mem_singleton.mpr rfl)
    simp only at ha
    exact (f2.2 a (by simp; omega)).trans (m1 a (by simp; omega))
  have key2 : ∀ a, a + 8 ≤ 0x1000000 → (a < 0x200000 ∨ 0xfffa70 ≤ a) → t2.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a ha h => mem_nat m2 (by omega) (by simp; omega)
  have sv2 : Saved s o.F t2 := fun q hq => by
    have hq' : q.1 < 112 := by revert q; decide
    exact (mem_nat f2.2 (by omega) (by simp; omega)).trans (sv1 q hq)
  have mk : ∀ u, Fr [.x21] [] t2 u → u.getReg .x21 = BitVec.ofNat 64 (roundL o.r) → Ctx o u := fun u hu h21 => by
    have hm : ∀ a, u.getMem a = t2.getMem a := fun a => hu.2 a (by simp)
    refine ⟨?_, ?_, ?_, (hu.1 _ (by decide)).trans b20, h21, ?_, (hm _).trans r2, ?_, fun d hd => ?_⟩
    · rw [hu.1 _ (by decide), f2.1 _ (by decide)]; exact a2
    · rw [hu.1 _ (by decide), f2.1 _ (by decide)]; exact a8.trans h10
    · rw [hu.1 _ (by decide), f2.1 _ (by decide)]; exact a19.trans h13
    · rw [hm]; exact (mem_nat f2.2 (by omega) (by simp)).trans o1
    · rw [hm]; exact (key2 _ (by omega) (by omega)).trans hrow
    · rw [hm]; exact (key2 _ (by omega) (by omega)).trans (hdig d hd)
  have leaves : TRun t2 (ftsLeavesM seed o.pos o.r o.ow tops mg (o.ds.getD 2 0)) (leafKHyb o.r) (leafB o.r) (LeavesAt o t2) := by
    by_cases hr : o.r = 14
    · rw [if_pos hr] at p2
      have f3 : Fr [.x21] [] t2 (iZ.res.toState t2) := frR rfl rfl _
      refine (TRun.steps (c := 21) (blkC iZ (by decide) p2 trivial) (by decide) (by decide)
        (leavesB_hyb mg (s := iZ.res.toState t2) (seed := seed) ok.1 hr tops rfl (mk _ f3 (by rw [hL.2.2.1 hr]; rfl)) ?_ how ?_)).mono
        (by rw [leafKHyb, if_pos hr]) le_rfl
        fun t lv h => ⟨h.pc, h.ctx, h.x22, h.x23, (f3.weaken (by decide) (by simp [Sub])).trans h.fr, h.arr, h.guard⟩
      · intro i hi
        obtain ⟨⟨a, b⟩, hb⟩ := hseed hr i hi
        rw [bv_ofNat_add] at b
        refine ⟨⟨(f3.2 _ (by simp)).trans ((mem_nat m2 (by omega) (by simp; omega)).trans a), ?_⟩, hb⟩
        rw [bv_ofNat_add]
        exact (f3.2 _ (by simp)).trans ((mem_nat m2 (by omega) (by simp; omega)).trans b)
      · rw [f3.1 _ (by decide), f2.1 _ (by decide), a9, h11]
    · rw [if_neg hr] at p2
      have hmg : mg.length ≤ 1024 := by have := (owner_room hu o.r ok.1.r).2.1; omega
      refine leavesA_hyb (row_frame hmg row m2 (by simp; omega)) ok.1 hr seed hlen howU hu p2 (mk _ (Fr.refl _ _ _) (b21 hr)) how ((f2.1 _ (by decide)).trans (a9.trans h11)) ((f2.1 _ (by decide)).trans (a18.trans h12)) hs8 hlo hhi fun x hx => ?_
      have hch : child o.r o.ow x < 512 := Nat.mod_lt _ (by decide)
      exact ⟨(ht hr x hx).1.frame m2 (by omega) (by simp; omega), (ht hr x hx).2.frame m2 (by omega) (by simp; omega)⟩
  obtain ⟨d, hd⟩ : ∃ d, roundL o.r = d + 1 := ⟨roundL o.r - 1, by omega⟩
  have hcost := cost_all_hyb o.r h1 o.act
  unfold ftsOwnerM
  refine (TRun.steps (c := 399) s1 (by decide) (by decide)
    (TRun.steps (c := 273) s2 (by decide) (by decide)
      (TRun.bind leaves (K' := climbKHyb o.r o.act (roundL o.r) + (5 + 2 * ownerPairs o.r * 11 + 19) * 21) (B' := climbB o.r (roundL o.r)) fun t3 lv h3 => ?_))).mono
    (by omega) hcost.2 fun _ _ h => h
  have hsk : skipD o.r ≤ d := by unfold skipD; split <;> first | omega | (rename_i h; rw [h] at hd; change 4 = _ at hd; omega)
  have hcl := climb_run_hyb ok d (lv.map Prod.fst) t3 hsk (by omega) h3.pc h3.ctx (by rw [← hd]; exact h3.x22) (by rw [h3.x23]; congr 1; omega)
    (by rw [← hd]; intro j hj; simp only [getD_fst]; exact h3.arr j hj)
  rw [← hd] at hcl
  refine TRun.bind hcl (K' := (5 + 2 * ownerPairs o.r * 11 + 19) * 21) (B' := 0) fun t4 x h4 => ?_
  have hslot : ∀ d < roundL o.r, 0x2020 ≤ o.slot d ∧ o.slot d + 32 ≤ 0x2600 := fun d hd => by have := (ok.1.slot_le hd).2.2; refine ⟨?_, this⟩; unfold Own.slot slotA; omega
  have hs0 := hslot 0 (by omega)
  have hskip := hslot (skipD o.r) (by omega)
  have key4 : ∀ a, o.F ≤ a → a < o.F + 120 → t4.getMem (BitVec.ofNat 64 a) = t2.getMem (BitVec.ofNat 64 a) := fun a ha ha' => by
    refine (mem_nat h4.fr.2 (by omega) fun r hr => ?_).trans (mem_nat h3.fr.2 (by omega) fun r hr => ?_)
    · simp only [climbW, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · right; simp only; omega
      · right; simp only; omega
      · left; simp only; omega
      · right; split <;> simp only <;> omega
      · right; simp only; omega
    · simp only [leafW, List.mem_cons, List.not_mem_nil, or_false] at hr
      right; rcases hr with rfl | rfl | rfl | rfl <;> (try split) <;> simp only <;> omega
  have sv4 : Saved s o.F t4 := fun q hq => by
    have hq' : q.1 < 112 := by revert q; decide
    exact (key4 _ (by omega) (by omega)).trans (sv2 q hq)
  have a2' := (h4.fr.1 .x2 (by decide)).trans h3.ctx.x2
  have out : t4.getMem (BitVec.ofNat 64 (o.F + 104)) = BitVec.ofNat 64 o.dst := by
    refine (key4 _ (by omega) (by omega)).trans ?_
    exact (mem_nat f2.2 (by omega) (by simp)).trans o1
  obtain ⟨u, su, pu, fu, au⟩ := copy_all_cold ok h4.pc a2' out h4.count h4.arr
  have svu : Saved s o.F u := fun q hq => by
    have hq' : q.1 < 112 := by revert q; decide
    exact (mem_nat fu.2 (by omega) (by simp; omega)).trans (sv4 q hq)
  obtain ⟨t5, s5, p5, c2, c3, c4, cs, m6⟩ := end_run_cold pu hF8 hFhi (by omega) ((fu.1 _ (by decide)).trans a2') svu
  have m5 := fu.2.trans (m6.mono (r₂ := [(o.dst, o.dst + 64 * ownerPairs o.r)]) (by simp))
  have keep : ∀ a nd, a + 24 ≤ 0x2600 → Nd t4 a nd → Nd t5 a nd := fun a nd h1 h => h.frame m5 (by omega) (by simp; omega)
  refine (TRun.steps (c := 21 * (5 + 2 * ownerPairs o.r * 11)) su le_rfl (by omega)
    (TRun.steps (c := 399) s5 (by decide) (by decide)
      (TRun.ret ⟨p5, fun r hr => ?_, ?_, by simp [ownerPairs], ?_, fun ha h => ?_, fun ha i hi => ?_⟩))).mono (by omega) le_rfl fun _ _ h => h
  · have e3 : t5.getReg .x3 = s.getReg .x3 := by rw [c3, fu.1 _ (by decide), h4.fr.1 _ (by decide), h3.fr.1 _ (by decide), f2.1 _ (by decide), a3]
    have e4 : t5.getReg .x4 = s.getReg .x4 := by rw [c4, fu.1 _ (by decide), h4.fr.1 _ (by decide), h3.fr.1 _ (by decide), f2.1 _ (by decide), a4]
    have hsv : ∀ r, r ∈ savedL.map Prod.snd → t5.getReg r = s.getReg r := fun r h => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h; exact cs q hq
    cases r <;> first | exact e3 | exact e4 | exact c2.trans h2.symm | exact hsv _ (by decide) | exact absurd (by decide) hr | rfl
  · refine (memW m2 ?_).trans ((memW h3.fr.2 (subL o)).trans ((memW h4.fr.2 (subC o)).trans (memW m5 ?_)))
    · simp [Sub, ownW]
    · exact fun r hr => ⟨r, by simp only [List.mem_singleton] at hr; rw [hr]; simp [ownW], le_rfl, le_rfl⟩
  · intro i hi
    have hi' : i < ownerPairs o.r := by simpa [ownerPairs] using hi
    have hl := au (2 * i) (by omega)
    have hr := au (2 * i + 1) (by omega)
    rw [show o.dst + 32 * (2 * i) = o.dst + 64 * i by omega] at hl
    rw [show o.dst + 32 * (2 * i + 1) = o.dst + 64 * i + 32 by omega] at hr
    rw [← List.getElem_eq_getD (h := hi), List.getElem_map, List.getElem_range]
    exact ⟨nd_iff.mpr (hl.frame m6 (by omega) (by simp)), nd_iff.mpr (hr.frame m6 (by omega) (by simp))⟩
  · refine keep _ _ (by decide) ((h3.guard ha h).frame h4.fr.2 (by omega) fun r hr => ?_)
    simp only [climbW, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · right; simp
    · left; simp
    · left; simp only; omega
    · rw [if_pos ha]; left; simp only; omega
    · left; simp only; omega
  · have := hslot (skipD o.r + i) (by omega)
    exact keep _ _ (by omega) (h4.eds ha i hi)

theorem bgsOwner_hyb : OwnerSpecHyb 56100 ownCHyb ownB := by
  intro s hpc seed gd r ow src dst tops mg act hr how hro hgd hseed hds hbuf htops hlen hmg hsp hhi ha0 ha1 ha2 ha3 ha4
  have hposl : gd.pos.nat < 2 ^ 40 := by
    have h0 : gd.pos.lf0.val < 512 := gd.pos.lf0.isLt; have h1 : gd.pos.lf1.val < 992 := gd.pos.lf1.isLt
    have h2 : gd.pos.lf2.val < 512 := gd.pos.lf2.isLt; have h3 : gd.pos.lf3.val < 412 := gd.pos.lf3.isLt
    unfold HTPos.nat; omega
  have hr2 : RODATA_LO = 0xfffa70 := rfl
  have hsp_hi : VM_HI + 144 ≤ (s.getReg .x2).toNat := hsp.2
  obtain ⟨hs8, hs0, -⟩ := hsp.stackMS.ok
  have hu : gd.pos.U = 16 ∨ gd.pos.U = 32 ∨ gd.pos.U = 64 := by unfold HTPos.U HTPos.uLog HTPos.sh shallow; split_ifs <;> decide
  have hU : gd.pos.U ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide) (by unfold HTPos.uLog HTPos.sh shallow; split_ifs <;> decide)
  have hU0 : 1 ≤ gd.pos.U := Nat.one_le_two_pow
  have hn : nOwners gd.pos.U r ≤ 512 ∧ (r = 0 → nOwners gd.pos.U r ≤ 64) := by unfold nOwners; split_ifs <;> omega
  have hw : r < 15 → ∀ d, (gd.ch.digits r).getD d 0 ≤ cap r d := fun hr d => by
    rw [CodeW.Choice.digits, dif_pos hr]
    have hk : (gd.ch.wd ⟨r, hr⟩).val < (CodeW.words r).length := by rw [CodeW.words_length r hr]; exact (gd.ch.wd ⟨r, hr⟩).isLt
    obtain ⟨_, _, h⟩ := CodeW.words_spec r hr (CodeW.digitsOf r (gd.ch.wd ⟨r, hr⟩).val) (by rw [CodeW.digitsOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; exact List.getElem_mem hk)
    by_cases hd : d < (CodeW.digitsOf r (gd.ch.wd ⟨r, hr⟩).val).length
    · exact h d hd
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; exact Nat.zero_le _
  have hd1 : 64 * ow + 64 ≤ 0x8000 ∧ 64 * ow % 8 = 0 := by omega
  obtain ⟨F, hF⟩ : ∃ F, (s.getReg .x2).toNat = F + 144 := ⟨(s.getReg .x2).toNat - 144, by omega⟩
  have h2 : s.getReg .x2 = BitVec.ofNat 64 (F + 144) := by rw [← hF]; simp
  let o : Own := ⟨r, ow, gd.pos.nat, F, ownerBase dst r ow, gd.ch.leaf r, act, gd.ch.digits r⟩
  have ok : o.OkSafe := ⟨{
    r := hr, F8 := by change F % 8 = 0; omega, F0 := by change _ ≤ F; omega, F1 := by change F + 144 ≤ _; omega
    d8 := by simp only [o, ownerBase, ownerPairs]; split_ifs at hbuf ⊢ <;> omega
    d0 := by simp only [o, ownerBase, ownerPairs]; split_ifs at hbuf ⊢ <;> omega
    d1 := by simp only [o, ownerBase, ownerPairs]; split_ifs at hbuf ⊢ <;> omega
    lf := by change gd.ch.leaf r < 2 ^ roundL r; rw [CodeW.Choice.leaf, dif_pos hr]; exact (gd.ch.lf ⟨r, hr⟩).isLt, ds := hw hr },
    by change VM_HI ≤ F; omega⟩
  have hrun := owner_run_hyb (o := o) (src := src) (tops := tops) (seed := seed) hmg ok hlen how hu hpc (lt_of_lt_of_le how hn.1) hposl h2 ha0 ha1 ha2 ha3 ha4
    hgd.pos (by have h := hro (89 + r) (by omega); rw [show RODATA_LO + 8 * (89 + r) = 0xfffd38 + 8 * r by omega] at h; exact h)
    (fun d hd => by have h := hds d (by rw [caps_len_eq r hr]; exact hd); rw [bv_ofNat_add] at h; exact h) hseed (by omega) (by omega) (by omega) (by
      intro hr14 x hx
      change r ≠ 14 at hr14; change x < 2 ^ roundL r at hx
      obtain ⟨hl, ht⟩ := htops.resolve_left hr14
      have hc : child r ow x < tops.length := by
        rw [hl, nOwners, if_neg (by omega)]
        have h5 : child r ow x < 512 := Nat.mod_lt _ (by decide)
        split_ifs with h
        · obtain rfl : r = 0 := by omega
          rw [nOwners, if_pos rfl] at how
          have hx : x < 16 := hx
          have h6 : child 0 ow x ≤ ow * 16 + x := Nat.mod_le _ _
          omega
        · exact h5
      exact ⟨nd_iff.mp (ht _ hc).1, nd_iff.mp (ht _ hc).2⟩)
  refine TopRun.conseq hrun (ownCHyb_bounds.1 r hr act) ?_
  rintro t x c ⟨h, hcy, hbl⟩ _
  refine ⟨⟨h.pc, h.regs, h.mem.mono fun a ha => ?_⟩, h.len, h.pairs, fun ha => ⟨fun h14 => nd_iff.mpr (h.guard ha h14), fun d hd => by
    have he := nd_iff.mpr (h.eds ha d hd)
    have eq : o.slot (skipD o.r + d) = slotA (1 + edgeStart r + d) := by
      simp only [o, Own.slot, skipD, edgeStart]; by_cases e : r = 0 <;> simp [e, Nat.add_assoc]; rw [show ftsEdgeOff 0 = 0 by rfl]; congr 1; omega
    rw [eq] at he; exact he⟩, hcy, hbl⟩
  · have hE : ownW o = [(0x1000, 0x1060), (0x4500, 0x4540), (0x5c200, 0x5c600), (ownerBase dst r ow, ownerBase dst r (ow + 1)), stk s 144] ++
        if act then edgeRange r else [] := by
      have e1 : stk s 144 = (F, F + 144) := by rw [stk, hF, Nat.add_sub_cancel]
      have e2 : ownerBase dst r (ow + 1) = ownerBase dst r ow + 64 * ownerPairs r := by unfold ownerBase; rw [Nat.mul_succ, Nat.add_assoc]
      have e3 : slotA (1 + ftsEdgeOff r + roundL r) = slotA (1 + ftsEdgeOff r + 0) + 32 * roundL r := by unfold slotA; omega
      have e4 : slotA (1 + edgeStart r) = o.slot (skipD o.r) := by
        simp only [o, Own.slot, skipD, edgeStart]; by_cases e : r = 0 <;> simp [e]; rfl
      rw [e1, e2, edgeRange, e3, e4]; rfl
    rw [hE]; exact ha

end Hyb

end ShrincsGolfCandidate.S2769.Machine.FtsOwn
