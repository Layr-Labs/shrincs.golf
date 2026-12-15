import Mathlib.Data.List.GetD
import ShrincsGolfCandidate.Match.Machine.FtsOwner1

/-! # `bgs_build_owner`, second part: round 14, the climb, entry and return, `buildOwner_spec` (`FtsOwner2.lean`)

New against 2,790: level 0 has no parent, so every owner writes its two top nodes. -/

set_option Elab.async false

namespace ShrincsGolfCandidate.S2769.Machine.FtsOwn

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2769.Machine.SgVm

set_option maxRecDepth 8000

variable {s t : MachineState}

/-! ### Leaf seeds of round 14 (PR 898: `SG_seed_d` writes them at `0x611000`) -/

abbrev prfR : Nat × Nat := (0x4500, 0x4540)

def seedBase (ow : Nat) := 0x611000 + 64 * ow

/-- Chain starts of owner `ow` in the seed table, and `x23` points at them. -/
def Seeds (s : MachineState) (ow : Nat) (sd : Nat → Node) : Prop :=
  s.getReg .x23 = BitVec.ofNat 64 (seedBase ow) ∧ ow < 512 ∧
  ∀ j < 4, s.getMem (BitVec.ofNat 64 (seedBase ow + 16 * j)) = nodeLo0 (sd j) ∧
    s.getMem (BitVec.ofNat 64 (seedBase ow + 16 * j + 8)) = nodeLo1 (sd j) ∧ nodeHiBit (sd j) = 0

bbo_block sA 32 4
bbo_block sB 57 1

/-! ### Guard chains -/

bbo_block gD 58 11
bbo_block gHeader 110 9
bbo_block gBridge 127 1
shrincs_block gSlot := symRun {} NAT_CODE_F1860 0x2520#64 40
bbo_block gWrite 134 5
bbo_block gI 69 2
bbo_block gBack 71 2
bbo_block gJ 73 1

theorem gD_run {ow j : Nat} {sd : Nat → Node} (hpc : s.pc = pcO 58) (hj : j < 4) (h24 : s.getReg .x27 = BitVec.ofNat 64 j) (hs : Seeds s ow sd) (h8 : s.getReg .x8 = 14#64) :
    ∃ t, Steps emuSignImage s 20 20 t ∧ t.pc = (if BitVec.ofNat 64 j = s.getReg .x19 then pcO 119 else pcO 138) ∧ NodeRegs t .x10 .x11 .x12 (sd j) ∧
      t.getReg .x13 = packHdr0 0 KIND_BGS_GUARD 14 j 2 0 0 ∧
      t.getReg .x15 = 0#64 ∧ t.getReg .x16 = 19#64 ∧ t.getReg .x22 = 0#64 ∧ t.getReg .x24 = 2#64 ∧ t.getReg .x25 = 19#64 ∧
      Fr (.x22 :: .x24 :: .x25 :: .x26 :: callerClob) [] s t := by
  have hb : seedBase ow + 64 ≤ 0x619000 ∧ seedBase ow % 8 = 0 := by have := hs.2.1; unfold seedBase; omega
  obtain ⟨lo,hi,z⟩ := hs.2.2 j hj
  let u := gD.res.toState s
  have st := blk gHeader (by decide) (s := u) rfl trivial
  have fa : Fr (.x22 :: .x24 :: .x25 :: .x26 :: callerClob) [] s u := frR rfl rfl _
  refine ⟨_, (blk gD (by decide) hpc ?_).trans st, ?_, ⟨?_, ?_, ?_⟩, ?_, rfl, rfl, rfl, rfl, rfl, fa.trans (frR rfl rfl _)⟩
  · ev [gD.res, h24, hs.1, shl_nat, bv_ofNat_add]
    refine ⟨?_, ?_⟩ <;> exact av8 (by omega) (by omega)
  · ev [gHeader.res, u,gD.res,h24]
    by_cases h : BitVec.ofNat 64 j = s.getReg .x19 <;> simp [h] <;> rfl
  · ev [gHeader.res,u,gD.res, h24, hs.1, shl_nat, bv_ofNat_add]; rw [← lo]; congr 2; omega
  · ev [gHeader.res,u,gD.res, h24, hs.1, shl_nat, bv_ofNat_add]; rw [← hi]; congr 2; omega
  · ev [gHeader.res,u,gD.res]; rw [z]
  · ev [gHeader.res,u,gD.res,h8,h24]
    clear * - hj; revert j; decide +kernel

private theorem gOn {s : MachineState} (hz : s.getReg .x22 = 0#64) : (jTail.res.toState s).getReg .x17 = 1#64 := by
  ev [jTail.res,hz]; rfl

private theorem gBits : ∀ j < 4, ∀ b ≤ 19,
    let v := packHdr0 0 KIND_BGS_GUARD 14 j 2 b 0
    v >>> 33 = BitVec.ofNat 64 b ∧ v ||| (BitVec.ofNat 64 b <<< 33) = v := by
  intro j hj b hb
  dsimp only
  rw [← packHdr0_or_step _ _ _ _ b (by omega)]
  constructor
  · let a := packHdr0 0 KIND_BGS_GUARD 14 j 2 0 0
    have ha : a.toNat < 2 ^ 33 := by
      unfold a; clear * - hj; revert j; decide +kernel
    have eq : a ||| (BitVec.ofNat 64 b <<< 33) = BitVec.ofNat 64 (a.toNat + b * 2 ^ 33) := by
      simpa using bv_or_shift_eq_add (b := b) ha (by decide) (by omega)
    rw [eq]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
  · rw [BitVec.or_assoc, BitVec.or_self]

private theorem guardResume (hpc : s.pc = NAT_PC_run_chain) {R : BitVec 64} (hR : s.getReg .x1 &&& ~~~1#64 = R) (pos ow j st n : Nat) (nd : Node)
    (hj : j < 4) (hb : st + n ≤ 19) (h : NodeRegs s .x10 .x11 .x12 nd) (h13 : s.getReg .x13 = packHdr0 0 KIND_BGS_GUARD 14 j 2 st 0)
    (h14 : s.getReg .x14 = BitVec.ofNat 64 (bgsWord1 pos 0 ow)) (h15 : s.getReg .x15 = BitVec.ofNat 64 st) (h16 : s.getReg .x16 = BitVec.ofNat 64 n)
    (h17 : s.getReg .x17 = 1#64) :
    Run s (ftsChainM pos 14 ow 2 j st n nd) (28 + 23 * n) n fun t x => t.pc = R ∧ NodeRegs t .x10 .x11 .x12 x ∧ (st = 0 → t.getReg .x13 = packHdr0 0 KIND_BGS_GUARD 14 j 2 n 0) ∧ Fr callerClob [hbR] s t := by
  rw [← chainIdeal_eq_ftsChainM]
  refine (SharedSign.runChainHeader codeAt_NAT_run_chain codeAt_NAT_worker s hpc KIND_BGS_GUARD 14 j 2 (bgsWord1 pos 0 ow) st n true nd
    st (by omega) (fun _ => rfl) (by omega) h.1 h.2.1 h.2.2 (by rw [h13, h15]; exact (gBits j hj st (by omega)).2) (by intro e; subst st; exact h13) h14 h15 h16 h17).toSimRun.conseq (by omega) ?_
  rintro t x c ⟨h1, h2, h3, h4, ha, h5, h6, h7, h8, h9, _⟩ _
  exact ⟨⟨h1.trans hR, ⟨h2,h3,h4⟩, ha, h5.mono (by decide), h6⟩, by rw [h9]; nlinarith, h9.le⟩

private theorem gPrep (hpc : s.pc = pcO 126) (hz : s.getReg .x22 = 0#64) :
    ∃ y, Steps emuSignImage s 5 5 y ∧ y.pc = pcO 134 ∧ y.getReg .x5 = 0x2000#64 ∧
      y.getReg .x15 = s.getReg .x13 >>> 33 ∧ Fr [.x5,.x15] [] s y := by
  have gate := blk jGate (by decide) hpc trivial
  let v := jGate.res.toState s
  have go := blk gBridge (by decide) (s := v) (by ev [v,jGate.res,hz] <;> decide) trivial
  let w := gBridge.res.toState v
  have slot := fragStep gSlot codeAt_NAT_F1860 (s := w) rfl trivial
  let y := gSlot.res.toState w
  refine ⟨_, (gate.trans go).trans slot, rfl, rfl, ?_, ((frR (r := jGate.res) rfl rfl _).trans (frR (r := gBridge.res) rfl rfl _)).trans (frR rfl rfl _)⟩
  ev [gSlot.res,w,gBridge.res,v,jGate.res]

theorem gF_run {o : Own} (ok : o.Ok) {a b j : Nat} {nd : Node} (hpc : s.pc = pcO 126) (c : Ctx o s)
    (hj : j < 4) (hb : b ≤ 19) (hz : s.getReg .x22 = 0#64) (h13 : s.getReg .x13 = packHdr0 0 KIND_BGS_GUARD 14 j 2 b 0)
    (hm1 : s.getMem (BitVec.ofNat 64 (o.F + 128)) = BitVec.ofNat 64 a) (h : NodeRegs s .x10 .x11 .x12 nd) :
    ∃ t, Steps emuSignImage s 13 13 t ∧ t.pc = NAT_PC_run_chain ∧ t.getReg .x1 = pcO 139 ∧ t.getReg .x13 = packHdr0 0 KIND_BGS_GUARD 14 j 2 b 0 ∧ t.getReg .x14 = BitVec.ofNat 64 (bgsWord1 o.pos 0 o.ow) ∧
      t.getReg .x15 = BitVec.ofNat 64 b ∧ t.getReg .x16 = BitVec.ofNat 64 a ∧ t.getReg .x17 = 1#64 ∧ Nd t 0x2000 nd ∧
      Fr [.x1, .x5, .x13, .x14, .x15, .x16, .x17] [(0x2000, 0x2000 + 24)] s t := by
  obtain ⟨y, prep, py, y5, y15, fy⟩ := gPrep hpc hz
  have fa : Fr [.x1, .x5, .x13, .x14, .x15, .x16, .x17] [(0x2000, 0x2000 + 24)] s y :=
    fy.weaken (by decide) (by simp [Sub])
  have y2 := (fy.1 .x2 (by decide)).trans c.x2
  have y13 := (fy.1 .x13 (by decide)).trans h13
  have yz := (fy.1 .x22 (by decide)).trans hz
  have y20 := (fy.1 .x20 (by decide)).trans c.x20
  have ym := (fy.2 _ (by simp)).trans hm1
  have h10 := (fy.1 .x10 (by decide)).trans h.1
  have h11 := (fy.1 .x11 (by decide)).trans h.2.1
  have h12 := (fy.1 .x12 (by decide)).trans h.2.2
  have hm := store3 (s := y) (t := gWrite.res.toState y) (a := 0x2000) (nd := nd) (fun _ => rfl) (by decide) (by ev [y5] <;> rfl) (by ev [y5] <;> rfl) (by ev [y5] <;> rfl) h10 h11 h12
  let u := gWrite.res.toState y
  have tail := fragStep jTail codeAt_NAT_F186c (s := u) rfl trivial
  have fb : Fr [.x1, .x5, .x13, .x14, .x15, .x16, .x17] [(0x2000, 0x2000 + 24)] y u := ⟨SymState.regsPreserved rfl y _, hm.2⟩
  have hx := ok.F0; have hy := ok.F1; have h8 := ok.F8
  refine ⟨_, ((prep.trans (blk gWrite (by decide) (s := y) py ?_)).trans tail), rfl, rfl, y13, y20, ?_, ?_, gOn (s := u) yz, hm.1, (fa.trans fb).trans (frR rfl rfl _)⟩
  · ev [gWrite.res, y2,y5,bv_ofNat_add]
    repeat' apply And.intro
    all_goals first | decide | exact av8 (by omega) (by omega) | (rw [Ne, ofNat_inj (by omega) (by omega)]; omega) | omega
  · change y.getReg .x15 = _
    rw [y15,h13]; exact (gBits j hj b hb).1
  · ev [jTail.res,u,gWrite.res,y2,bv_ofNat_add,ym]

theorem gI_run {j : Nat} {nd : Node} (hpc : s.pc = pcO 139) (hz : s.getReg .x22 = 0#64) (hj : j < 4) (h : NodeRegs s .x10 .x11 .x12 nd) (h24 : s.getReg .x27 = BitVec.ofNat 64 j) :
    ∃ t, Steps emuSignImage s 12 12 t ∧ t.pc = (if j + 1 < 4 then pcO 58 else pcO 73) ∧ t.getReg .x27 = BitVec.ofNat 64 (j + 1) ∧ t.getReg .x25 = 4#64 ∧
      Nd t (0x5c200 + 32 * j) nd ∧ Fr (.x25 :: .x27 :: callerClob) [(0x5c200 + 32 * j, 0x5c200 + 32 * j + 24)] s t := by
  have gate := blk jOut (by decide) hpc trivial
  let y := jOut.res.toState s
  have py : y.pc = pcO 69 := by ev [y,jOut.res,hz] <;> decide
  have fy : Fr (.x27 :: callerClob) [(0x5c200 + 32*j,0x5c200 + 32*j+24)] s y := frR rfl rfl _
  have sa := blk gI (by decide) py trivial
  have fa : Fr (.x27 :: callerClob) [(0x5c200 + 32*j, 0x5c200 + 32*j+24)] y (gI.res.toState y) := frR rfl rfl _
  obtain ⟨u,su,pu,u24,nu,fu⟩ := leafStore_run (s := gI.res.toState y) (nd := nd) (R := pcO 71)
    (x := j) rfl (by omega) ⟨h.1,h.2.1,h.2.2⟩ h24 rfl (by ev [gI.res]; decide)
  have s1 := blk gBack (by decide) pu trivial
  refine ⟨_, ((gate.trans sa).trans su).trans s1, ?_, u24, rfl, ⟨nu.1,nu.2.1,nu.2.2⟩,
    (((fy.trans fa).trans fu).weaken (by decide) (fun a ha => ⟨a,ha,le_rfl,le_rfl⟩)).trans (frR rfl rfl _)⟩
  ev [gBack.res,u24,ult_nat (show j+1 < 2^64 by omega) (show 4 < 2^64 by omega),decide_eq_true_eq]
  rfl

/-- Registers of the guard loop, and what one guard chain may write besides its end. -/
def gClob : List Reg := callerClob ++ [.x22, .x27, .x25, .x26, .x24]
def guR (o : Own) : List (Nat × Nat) := [(o.F + 120, o.F + 144), hbR, if o.act then (0x2000, 0x2000 + 24) else hbR]

theorem guard_one {o : Own} (ok : o.Ok) (hr : o.r = 14) {j : Nat} {sd : Nat → Node} (hpc : s.pc = pcO 58) (c : Ctx o s) (hj : j < 4)
    (h24 : s.getReg .x27 = BitVec.ofNat 64 j) (hs : Seeds s o.ow sd) :
    Run s (ftsChainSaveM o.pos 14 o.ow 2 j (o.ds.getD 2 0) (sd j)) (550 + 1) 19 fun t b =>
      t.pc = pcO 139 ∧ t.getReg .x22 = 0#64 ∧ NodeRegs t .x10 .x11 .x12 b.1 ∧ t.getReg .x27 = BitVec.ofNat 64 j ∧ Fr gClob (if o.act ∧ j = o.lf then guR o else [hbR]) s t ∧
        (o.act → j = o.lf → Nd t 0x2000 b.2) := by
  obtain ⟨t1, s1, p1, n1, a1, z15, z16, z22, d24, d25, f1⟩ := gD_run hpc hj h24 hs (by rw [c.x8, hr])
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
  have a24 := (f1.1 .x27 (by decide)).trans h24
  by_cases hopen : o.act = true ∧ j = o.lf
  · rw [if_pos (hiff.mpr hopen)] at p1
    have hF0 := ok.F0; have hF1 := ok.F1
    obtain ⟨t2, s2, p2, ra2, x14, x15, x16, x17, m1, f2⟩ :=
      jB_run ok (d := 2) p1 c1 (gOn z22) z15 (by rw [hr]; decide) (by decide) (by rw [hr]; decide) d24 (by rw [hr]; exact d25)
    have x13 := (f2.1 .x13 (by decide)).trans a1
    rw [hr, show cap 14 2 = 19 from rfl] at x16
    have n2 : NodeRegs t2 .x10 .x11 .x12 (sd j) := ⟨(f2.1 _ (by decide)).trans n1.1, (f2.1 _ (by decide)).trans n1.2.1, (f2.1 _ (by decide)).trans n1.2.2⟩
    have c2 : Ctx o t2 := c1.frame ok f2 (by decide) (by simp [Sub,cWr])
    rw [if_pos hopen]
    unfold ftsChainSaveM
    rw [show cap 14 2 = 19 from rfl]
    refine (Run.steps s1 le_rfl (Run.steps s2 le_rfl (Run.bind (guardResume p2 (R := pcO 126) (by rw [ra2]; decide) o.pos o.ow j 0 _ _ hj (by omega) n2 x13 x14 x15 x16 x17)
      (K' := 13 + (28 + 23 * o.ds.getD 2 0 + 0)) (B' := o.ds.getD 2 0 + 0) fun t3 mid h3 => ?_))).mono (by omega) (by omega) fun _ _ h => h
    obtain ⟨p3, n3, a3, f3⟩ := h3
    have c3 : Ctx o t3 := c2.frame ok f3 (by decide) sbh
    have hk : t3.getMem (BitVec.ofNat 64 (o.F + 128)) = t2.getMem (BitVec.ofNat 64 (o.F + 128)) :=
      mem_nat f3.2 (by omega) (by simp only [List.mem_singleton, forall_eq]; omega)
    obtain ⟨t4, s4, p4, ra4, y13, y14, y15, y16, y17, N4, f4⟩ :=
      gF_run ok p3 c3 hj (b := 19 - o.ds.getD 2 0) (by omega)
        (by rw [f3.1 _ (by decide), f2.1 _ (by decide)]; exact z22) (a3 rfl) (hk.trans m1) n3
    have n4 : NodeRegs t4 .x10 .x11 .x12 mid := ⟨(f4.1 _ (by decide)).trans n3.1, (f4.1 _ (by decide)).trans n3.2.1, (f4.1 _ (by decide)).trans n3.2.2⟩
    refine Run.steps s4 le_rfl (Run.bind (guardResume p4 (R := pcO 139) (by rw [ra4]; decide) o.pos o.ow j (19 - o.ds.getD 2 0) _ mid hj (by omega) n4 y13 y14 y15 y16 y17) fun t5 fin h5 => ?_)
    obtain ⟨p5, n5, _, f5⟩ := h5
    have hb : Sub [hbR] (guR o) := by simp [Sub, guR]
    have hcl : ∀ r ∈ callerClob, r ∈ gClob := by decide
    refine Run.ret ⟨p5, ?_, n5, ?_, ((((f1.weaken (by decide) (by simp [Sub])).trans (f2.weaken (by decide) (by simp [Sub,guR]))).trans
      (f3.weaken hcl hb)).trans (f4.weaken (by decide) (by simp [Sub, guR, hopen.1]))).trans (f5.weaken hcl hb), fun _ _ => ?_⟩
    · rw [f5.1 _ (by decide), f4.1 _ (by decide), f3.1 _ (by decide), f2.1 _ (by decide)]; exact z22
    · change t5.getReg .x27 = _
      rw [f5.1 _ (by decide), f4.1 _ (by decide), f3.1 _ (by decide), f2.1 _ (by decide)]; exact a24
    · exact N4.frame f5.2 (by decide) (by simp)
  · rw [if_neg (fun h => hopen (hiff.mp h))] at p1
    obtain ⟨t2, s2, p2, ra2, x14, x15, x16, x17, f2⟩ := jE_run (cp := 19) p1 c1 (gOn z22) z15 z16
    have x13 := (f2.1 .x13 (by decide)).trans a1
    have n2 : NodeRegs t2 .x10 .x11 .x12 (sd j) := ⟨(f2.1 _ (by decide)).trans n1.1, (f2.1 _ (by decide)).trans n1.2.1, (f2.1 _ (by decide)).trans n1.2.2⟩
    rw [if_neg hopen]
    refine (Run.steps s1 le_rfl (Run.steps s2 le_rfl (chain_full he (chainCall p2 (R := pcO 139) (by rw [ra2]; decide) o.pos 14 o.ow 2 j 0 19 _ (by omega) n2
      x13 x14 x15 x16 x17)))).mono (by omega) le_rfl ?_
    rintro t ⟨b, m⟩ ⟨h1, h2, h3⟩
    exact ⟨h1, by rw [h3.1 _ (by decide), f2.1 _ (by decide)]; exact z22, h2, by rw [h3.1 _ (by decide), f2.1 _ (by decide)]; exact a24,
      ((f1.weaken (by decide) (by simp [Sub])).trans (f2.weaken (by decide) (by simp [Sub]))).trans (h3.weaken (by decide) (Sub.refl _)), fun h h' => absurd ⟨h, h'⟩ hopen⟩

/-- What the last round writes before the climb. -/
def g14R (o : Own) : List (Nat × Nat) := [(o.F + 120, o.F + 144), hbR, (0x5c200, 0x5c400), if o.act then (0x2000, 0x2000 + 24) else hbR]

theorem guards_run {o : Own} (ok : o.Ok) (hr : o.r = 14) {sd : Nat → Node} (hpc : s.pc = pcO 58) (c : Ctx o s) (h24 : s.getReg .x27 = BitVec.ofNat 64 0) (hs : Seeds s o.ow sd)
    (hF : 0x619000 ≤ o.F) :
    Run s (seqM (fun x => ftsChainSaveM o.pos 14 o.ow 2 x (o.ds.getD 2 0) (sd x)) 4 0) (4 * 563) (4 * 19) fun t as =>
      as.length = 4 ∧ t.pc = pcO 73 ∧ t.getReg .x25 = 4#64 ∧ Fr gClob (g14R o) s t ∧ (Arr t 0x5c200 4 fun j => (as.getD j 0).1) ∧ (o.act → Nd t 0x2000 (as.getD o.lf 0).2) := by
  have hlf : o.lf < 4 := by have h := ok.lf; rwa [hr] at h
  have hF0 := ok.F0
  have hsub : Sub (g14R o) (cWr o) := by
    cases h : o.act <;> simp [Sub, g14R, cWr, h]
  have hsub1 : ∀ j, Sub (if o.act ∧ j = o.lf then guR o else [hbR]) (g14R o) := fun j => by split <;> simp [Sub, g14R, guR]
  refine (Run.seq (fun i as u => u.pc = (if i < 4 then pcO 58 else pcO 73) ∧ u.getReg .x27 = BitVec.ofNat 64 i ∧ (i = 0 ∨ u.getReg .x25 = 4#64) ∧ Fr gClob (g14R o) s u ∧
    (Arr u 0x5c200 i fun j => (as.getD j 0).1) ∧ (o.act → o.lf < i → Nd u 0x2000 (as.getD o.lf 0).2)) ?_ ?_).mono le_rfl le_rfl ?_
  · rintro i as u hi hl ⟨hupc, hu24, _, hf, harr, hed⟩
    rw [if_pos hi] at hupc
    have hs' : Seeds u o.ow sd := by
      have key : ∀ a, 0x611000 ≤ a → a < 0x619000 → u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a h1 h2 => mem_nat hf.2 (by omega) (by
        cases h : o.act <;> simp [g14R, h] <;> omega)
      have hb := hs.2.1
      refine ⟨(hf.1 _ (by decide)).trans hs.1, hb, fun x hx => ?_⟩
      obtain ⟨lo, hi, z⟩ := hs.2.2 x hx
      exact ⟨(key _ (by unfold seedBase; omega) (by unfold seedBase; omega)).trans lo,
        (key _ (by unfold seedBase; omega) (by unfold seedBase; omega)).trans hi, z⟩
    refine (Run.andThen (c := 12) (guard_one ok hr hupc (c.frame ok hf (by decide) hsub) hi hu24 hs') ?_).mono (by omega) le_rfl fun _ _ h => h
    rintro t1 b ⟨p1, hz1, n1, q1, f1, e1⟩
    obtain ⟨t2, s2, p2, q2, x25, N2, f2⟩ := gI_run p1 hz1 hi n1 q1
    refine ⟨t2, 12, le_rfl, s2, p2, q2, Or.inr x25, hf.trans ((f1.weaken (fun _ h => h) (hsub1 i)).trans (f2.weaken (by decide) ?_)), ?_, fun ha hs => ?_⟩
    · simp [Sub, g14R]; omega
    · have harr1 : Arr t1 0x5c200 i fun j => (as.getD j 0).1 := harr.frame f1.2 (by omega) (by
        cases h : o.act
        · simp
        · by_cases h' : i = o.lf <;> simp [guR, h, h'] <;> omega)
      exact harr1.push hl (by omega) N2 f2.2 (by simp)
    · have hend : ∀ r ∈ [(0x5c200 + 32 * i, 0x5c200 + 32 * i + 24)], 0x2000 + 24 ≤ r.1 ∨ r.2 ≤ 0x2000 := by simp; omega
      rw [getD_push]
      rcases (show o.lf < i ∨ i = o.lf by omega) with h | h
      · rw [if_pos (by omega)]
        refine ((hed ha h).frame f1.2 (by omega) ?_).frame f2.2 (by omega) hend
        rw [if_neg (by omega)]; simp
      · rw [if_neg (by omega), if_pos (by omega)]
        exact (e1 ha h).frame f2.2 (by omega) hend
  · exact ⟨by rw [if_pos (by omega)]; exact hpc, h24, Or.inl rfl, Fr.refl _ _ _, fun j hj => absurd hj (by omega), fun _ h => absurd h (by omega)⟩
  · rintro t as ⟨hl, h1, _, hx25, h3, h4, h5⟩
    exact ⟨hl, by simpa using h1, hx25.resolve_left (by decide), h3, h4, fun h => h5 h hlf⟩

/-! ### Start of a level -/

bbo_block kA 94 4
bbo_block kC 99 2
bbo_block kD 101 3
bbo_block kE 103 1

theorem getByte_nat {A d : Nat} (hA : A % 8 = 0) (hd : d < 8) (h : A + d < 2 ^ 64) : s.getByte (BitVec.ofNat 64 (A + d)) = extractByte (s.getMem (BitVec.ofNat 64 A)) d := by
  have h1 : alignToDword (BitVec.ofNat 64 (A + d)) = BitVec.ofNat 64 A := by
    apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat, bv_ofNat_toNat_of_lt h, bv_ofNat_toNat_of_lt (by omega)]; omega
  have h2 : byteOffset (BitVec.ofNat 64 (A + d)) = d := by rw [byteOffset_eq, bv_ofNat_toNat_of_lt h]; omega
  rw [MachineState.getByte, h1, h2]

theorem xor1_nat {a : Nat} (ha : a < 2 ^ 63) : BitVec.ofNat 64 a ^^^ 1#64 = BitVec.ofNat 64 (a ^^^ 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_xor, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (lt_trans (Nat.xor_lt_two_pow ha (by decide)) (by decide))]; rfl

theorem level_start {o : Own} (ok : o.Ok) {d : Nat} (hpc : s.pc = pcO 94) (c : Ctx o s) (hd : d < roundL o.r)
    (h23 : s.getReg .x23 = BitVec.ofNat 64 (roundL o.r - 1 - d)) :
    ∃ t k c, k ≤ c ∧ c ≤ 10 ∧ Steps emuSignImage s k c t ∧ t.pc = pcO 104 ∧ t.getReg .x24 = BitVec.ofNat 64 d ∧ t.getReg .x25 = BitVec.ofNat 64 (cap o.r d) ∧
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
  have p1 : (kA.res.toState s).pc = pcO 98 := rfl
  generalize kA.res.toState s = t1 at *
  -- the cap
  have ha5 : t1.getReg .x5 + signExtend12 0#12 = BitVec.ofNat 64 (0xfffd38 + 8 * o.r + d) := by rw [a5]; exact BitVec.add_zero _
  have s2 := Steps.of_lbu (image := emuSignImage) (s := t1) (rd := .x25) (rs1 := .x5) (off := 0#12)
    (by rw [CodeAt.fetch_at codeAt_NAT_bbo 98 0x0002cc83#32 rfl t1 p1]; rfl) (by rw [ha5]; exact av1 (by omega))
  have hcap : (t1.getByte (t1.getReg .x5 + signExtend12 0#12)).zeroExtend 64 = BitVec.ofNat 64 (cap o.r d) := by
    rw [ha5, getByte_nat (by omega) (by omega) (by omega), f1.2 _ (by simp), c.row]; exact (row_facts o.r ok.r).1 d hd
  rw [hcap] at s2
  have f2 : Fr [.x5, .x24, .x25, .x26, .x27] [] t1 ((t1.setReg .x25 (BitVec.ofNat 64 (cap o.r d))).setPC (t1.pc + 4#64)) :=
    ⟨fun r hr => MachineState.getReg_setPC.trans (setReg_regsPreserved (by decide) _ _ r hr), fun _ _ => rfl⟩
  have b24 : ((t1.setReg .x25 (BitVec.ofNat 64 (cap o.r d))).setPC (t1.pc + 4#64)).getReg .x24 = BitVec.ofNat 64 d := a24
  have b25 : ((t1.setReg .x25 (BitVec.ofNat 64 (cap o.r d))).setPC (t1.pc + 4#64)).getReg .x25 = BitVec.ofNat 64 (cap o.r d) := rfl
  have p2 : ((t1.setReg .x25 (BitVec.ofNat 64 (cap o.r d))).setPC (t1.pc + 4#64)).pc = pcO 99 := by change t1.pc + 4#64 = _; rw [p1]; rfl
  generalize ((t1.setReg .x25 (BitVec.ofNat 64 (cap o.r d))).setPC (t1.pc + 4#64)) = t2 at *
  -- the sibling
  have f12 := f1.trans f2
  have s3 := blk kC (by decide) p2 trivial
  have f3 : Fr [.x5, .x24, .x25, .x26, .x27] [] t2 (kC.res.toState t2) := frR rfl rfl _
  have h19 : t2.getReg .x19 = if o.act then BitVec.ofNat 64 o.lf else -1 := (f12.1 _ (by decide)).trans c.x19
  have p3 : (kC.res.toState t2).pc = if o.act then pcO 101 else pcO 103 := by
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

bbo_block mA 144 2
bbo_block qA 166 2

theorem mid_run {o : Own} (ok : o.Ok) {d : Nat} (hpc : s.pc = pcO 144) (hd : d < roundL o.r) (h22 : s.getReg .x22 = BitVec.ofNat 64 (2 ^ (d + 1)))
    (h24 : s.getReg .x24 = BitVec.ofNat 64 d) :
    ∃ t, Steps emuSignImage s 2 2 t ∧ t.pc = pcO 146 ∧ t.getReg .x22 = BitVec.ofNat 64 (2 ^ d) ∧
      t.getReg .x27 = BitVec.ofNat 64 0 ∧ Fr [.x22, .x27] [] s t := by
  have h2 := (shape o.r ok.r).1
  have hs16 : 2 ^ (d + 1) ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨mA.res.toState s, blk mA (by decide) hpc trivial, rfl, ?_, rfl, frR rfl rfl _⟩
  · ev [mA.res, h22]; rw [shr_nat _ (by omega), pow_succ]; simp

/-- Next level. -/
theorem qA_run {n : Nat} (hpc : s.pc = pcO 166) (h23 : s.getReg .x23 = BitVec.ofNat 64 n) :
    ∃ t, Steps emuSignImage s 2 2 t ∧ t.pc = pcO 94 ∧ t.getReg .x23 = BitVec.ofNat 64 (n + 1) ∧ Fr [.x23] [] s t :=
  ⟨qA.res.toState s, blk qA (by decide) hpc trivial, rfl, by ev [qA.res, h23, bv_ofNat_add], frR rfl rfl _⟩

/-! ### Output (`stubOUT0`): copy the chain ends of the stopping level to the owner's slot -/

shrincs_block oH := symRun {} ((NAT_CODE_stubOUT0.drop 4).take 4) 0x24d8#64 40
shrincs_block oL := symRun {} ((NAT_CODE_stubOUT0.drop 8).take 10) 0x24e8#64 40
shrincs_block oJ := symRun {} ((NAT_CODE_stubOUT0.drop 18).take 1) 0x2510#64 40

/-- The copy loop: `m` nodes left, `k` done. -/
theorem copy_loop {n dst : Nat} {g : Nat → Node} (hn : n ≤ 16) (hd8 : dst % 8 = 0) (hlo : 0x5c600 ≤ dst)
    (hhi : dst + 32 * n ≤ 0xd0000) :
    ∀ m k (s : MachineState), k + m = n → 0 < m → s.pc = 0x24e8#64 → s.getReg .x5 = BitVec.ofNat 64 (0x5c400 + 32 * k) →
      s.getReg .x29 = BitVec.ofNat 64 (dst + 32 * k) → s.getReg .x22 = BitVec.ofNat 64 m →
      (∀ j < n, Nd s (0x5c400 + 32 * j) (g j)) → (∀ j < k, Nd s (dst + 32 * j) (g j)) →
      ∃ t, Steps emuSignImage s (10 * m) (10 * m) t ∧ t.pc = 0x2510#64 ∧ (∀ j < n, Nd t (dst + 32 * j) (g j)) ∧
        Fr [.x5, .x6, .x7, .x28, .x29, .x22] [(dst + 32 * k, dst + 32 * n)] s t := by
  intro m
  induction m with
  | zero => intro _ _ _ h; omega
  | succ m ih =>
    intro k s hk _ hpc h5 h29 h22 hsrc hdone
    have st := symRun_sound oL (CodeAt.sub codeAt_NAT_stubOUT0 8 10 (by decide)) s hpc (by
      ev [oL.res, h5, h29, bv_ofNat_add, BitVec.add_zero]
      repeat' apply And.intro
      all_goals exact av8 (by omega) (by omega))
    let u := oL.res.toState s
    have nk := hsrc k (by omega)
    have hm := store3 (s := s) (t := u) (a := dst + 32 * k) (nd := g k) (fun _ => rfl) (by omega)
      (by ev [h29, BitVec.add_zero]) (by ev [h29, bv_ofNat_add]) (by ev [h29, bv_ofNat_add])
      (by ev [h5, BitVec.add_zero]; exact nk.w0 (by omega)) (by ev [h5, bv_ofNat_add]; exact nk.w1 (by omega))
      (by ev [h5, bv_ofNat_add]; exact nk.w2 (by omega))
    have fu : Fr [.x5, .x6, .x7, .x28, .x29, .x22] [(dst + 32 * k, dst + 32 * n)] s u :=
      ⟨SymState.regsPreserved rfl s _, fun x hx => hm.2 x fun q hq => by
        simp only [List.mem_singleton] at hq; subst q; have := hx _ (List.mem_singleton_self _); omega⟩
    have u5 : u.getReg .x5 = BitVec.ofNat 64 (0x5c400 + 32 * (k + 1)) := by
      ev [u, oL.res, h5, bv_ofNat_add]; (congr 1) <;> omega
    have u29 : u.getReg .x29 = BitVec.ofNat 64 (dst + 32 * (k + 1)) := by
      ev [u, oL.res, h29, bv_ofNat_add]; (congr 1) <;> omega
    have u22 : u.getReg .x22 = BitVec.ofNat 64 m := by
      ev [u, oL.res, h22]; exact bv_add_neg_one (by omega)
    have pu : u.pc = if m = 0 then 0x2510#64 else 0x24e8#64 := by
      ev [u, oL.res, h22]
      have hm16 : m < 17 := by omega
      clear * - hm16; revert m; decide +kernel
    have usrc : ∀ j < n, Nd u (0x5c400 + 32 * j) (g j) := fun j hj => (hsrc j hj).frame fu.2 (by omega) (by simp; omega)
    have udone : ∀ j < k + 1, Nd u (dst + 32 * j) (g j) := fun j hj => by
      rcases (show j < k ∨ j = k by omega) with h | rfl
      · exact (hdone j h).frame hm.2 (by omega) (by simp; omega)
      · exact hm.1
    by_cases m0 : m = 0
    · subst m0
      rw [if_pos rfl] at pu
      exact ⟨u, st, pu, fun j hj => udone j (by omega), fu⟩
    · rw [if_neg m0] at pu
      obtain ⟨t, sv, pt, ot, ft⟩ := ih (k + 1) u (by omega) (by omega) pu u5 u29 u22 usrc udone
      refine ⟨t, (st.trans sv).of_eq (by change 10 + 10 * m = 10 * (m + 1); omega) (by change 10 + 10 * m = 10 * (m + 1); omega), pt, ot, fu.trans (ft.weaken (fun _ h => h) ?_)⟩
      intro q hq; simp only [List.mem_singleton] at hq; subst q
      exact ⟨_, List.mem_singleton_self _, by omega, le_rfl⟩

theorem pairs_eq {r d : Nat} (hst : d = 0 ∨ (r = 0 ∧ d = 2)) (hsk : (if r = 0 then 2 else 0) ≤ d) :
    2 ^ (d + 1) = 2 * ownerPairs r := by
  rcases hst with rfl | ⟨hr, rfl⟩ <;> by_cases h : r = 0 <;> simp_all [ownerPairs]

theorem skip_eq {r d : Nat} (hst : d = 0 ∨ (r = 0 ∧ d = 2)) (hsk : (if r = 0 then 2 else 0) ≤ d) :
    (if r = 0 then 2 else 0) = d := by
  rcases hst with rfl | ⟨hr, rfl⟩ <;> by_cases h : r = 0 <;> simp_all

/-- A stopping level: level 0, or level 2 of round 0. From word 146 (after the chains) to `0x18e0`, with the
`2 ^ (d + 1)` chain ends copied to the owner's slot. -/
theorem stop_run {o : Own} (ok : o.Ok) {d : Nat} {ends : List Node} (hpc : s.pc = pcO 146) (c : Ctx o s) (hd : d < roundL o.r)
    (hst : d = 0 ∨ (o.r = 0 ∧ d = 2)) (hsk : (if o.r = 0 then 2 else 0) ≤ d)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 (2 ^ d)) (h24 : s.getReg .x24 = BitVec.ofNat 64 d)
    (h27 : s.getReg .x27 = BitVec.ofNat 64 0) (hends : Arr s 0x5c400 (2 ^ (d + 1)) fun j => ends.getD j 0) :
    ∃ t k, k ≤ 24 + 10 * 2 ^ (d + 1) ∧ Steps emuSignImage s k k t ∧ t.pc = 0x18e0#64 ∧
      (∀ j < 2 ^ (d + 1), Nd t (o.dst + 32 * j) (ends.getD j 0)) ∧ Fr cClob [(o.dst, o.dst + 64 * ownerPairs o.r)] s t := by
  have h0 := ok.d0; have h1 := ok.d1; have h2 := ok.d8; have h3 := ok.F0; have h4 := ok.F1; have h5 := ok.F8
  have hn : 2 ^ (d + 1) = 2 * ownerPairs o.r := pairs_eq hst hsk
  have hp4 : ownerPairs o.r ≤ 4 := by unfold ownerPairs; split <;> omega
  have run := blk pA (by decide) hpc trivial
  let u := pA.res.toState s
  have loads := fragStep ownerLoad codeAt_NAT_F18a4 (s := u) rfl (by
    ev [u, ownerLoad.res, pA.res, h27]
    repeat' apply And.intro
    all_goals exact av8 (by decide) (by decide))
  let v := ownerLoad.res.toState u
  have test := blk pTest (by decide) (s := v) (by ev [v,u,ownerLoad.res,pA.res]; decide) trivial
  let z := pTest.res.toState v
  have fz : Fr callerClob [] s z := ((frR (r := pA.res) rfl rfl _).trans (frR (r := ownerLoad.res) rfl rfl _)).trans (frR rfl rfl _)
  have z24 : z.getReg .x24 = BitVec.ofNat 64 d := (fz.1 _ (by decide)).trans h24
  have z8 : z.getReg .x8 = BitVec.ofNat 64 o.r := (fz.1 _ (by decide)).trans c.x8
  have hr := ok.r
  have hdd : d < 16 := by have := (shape o.r ok.r).1; omega
  -- reach OUT (0x24d8)
  have reach : ∃ w k, k ≤ 4 ∧ Steps emuSignImage z k k w ∧ w.pc = 0x24d8#64 ∧ Fr [.x5] [] z w := by
    have s0 := symRun_sound o0 (CodeAt.sub codeAt_NAT_stubOUT0 0 1 (by decide)) z rfl trivial
    let a := o0.res.toState z
    have pa : a.pc = if d = 0 then 0x24d8#64 else 0x24cc#64 := by
      ev [a, o0.res, z24]; clear * - hdd; revert d; decide +kernel
    by_cases d0 : d = 0
    · rw [if_pos d0] at pa
      exact ⟨a, 1, by decide, s0, pa, frR rfl rfl _⟩
    · rw [if_neg d0] at pa
      obtain ⟨r0, d2⟩ := hst.resolve_left d0
      have s1 := symRun_sound o1 (CodeAt.sub codeAt_NAT_stubOUT0 1 1 (by decide)) a pa trivial
      let b := o1.res.toState a
      have pb : b.pc = 0x24d0#64 := by
        have a8 : a.getReg .x8 = BitVec.ofNat 64 o.r := z8
        ev [b, o1.res, a8, r0]; decide
      have s2 := symRun_sound o2 (CodeAt.sub codeAt_NAT_stubOUT0 2 2 (by decide)) b pb trivial
      refine ⟨_, 1+1+2, by decide, (s0.trans s1).trans s2, ?_, (frR (r := o0.res) rfl rfl _ |>.trans (frR (r := o1.res) rfl rfl _)).trans (frR rfl rfl _)⟩
      have b24 : b.getReg .x24 = BitVec.ofNat 64 d := z24
      ev [o2.res, b24, d2]; decide
  obtain ⟨w, kw, hkw, sw, pw, fw⟩ := reach
  have fsw : Fr callerClob [] s w := fz.trans (fw.weaken (by decide) (by simp [Sub]))
  have w2 : w.getReg .x2 = BitVec.ofNat 64 o.F := (fsw.1 _ (by decide)).trans c.x2
  have w22 : w.getReg .x22 = BitVec.ofNat 64 (2 ^ d) := (fsw.1 _ (by decide)).trans h22
  have wo : w.getMem (BitVec.ofNat 64 (o.F + 104)) = BitVec.ofNat 64 o.dst := (fsw.2 _ (by simp)).trans c.out
  have sh := symRun_sound oH (CodeAt.sub codeAt_NAT_stubOUT0 4 4 (by decide)) w pw (by
    ev [oH.res, w2, bv_ofNat_add]; exact av8 (by omega) (by omega))
  let y := oH.res.toState w
  have y5 : y.getReg .x5 = BitVec.ofNat 64 (0x5c400 + 32 * 0) := by ev [y, oH.res] <;> rfl
  have y29 : y.getReg .x29 = BitVec.ofNat 64 (o.dst + 32 * 0) := by
    ev [y, oH.res, w2, bv_ofNat_add, Result.toState_getMem, memEval]; exact wo
  have y22 : y.getReg .x22 = BitVec.ofNat 64 (2 ^ (d + 1)) := by
    ev [y, oH.res, w22, shl_nat]; first | (congr 1; done) | (congr 1; rw [pow_succ]) | (rw [pow_succ])
  have fy : Fr cClob [] s y := (fsw.weaken (by decide) (by simp [Sub])).trans (frR rfl rfl _)
  have ysrc : ∀ j < 2 ^ (d + 1), Nd y (0x5c400 + 32 * j) (ends.getD j 0) := fun j hj => (hends j hj).frame fy.2 (by omega) (by simp)
  obtain ⟨t, sc, pt, ot, ft⟩ := copy_loop (n := 2 ^ (d + 1)) (dst := o.dst) (g := fun j => ends.getD j 0) (by rw [hn]; omega) h2 (by omega)
    (by rw [hn]; omega) (2 ^ (d + 1)) 0 y (by omega) Nat.one_le_two_pow (by ev [y, oH.res] <;> rfl) y5 y29 y22 ysrc (fun j hj => by omega)
  have sj := symRun_sound oJ (CodeAt.sub codeAt_NAT_stubOUT0 18 1 (by decide)) t pt trivial
  refine ⟨_, 5 + 7 + 1 + kw + 4 + 10 * 2 ^ (d + 1) + 1, by omega, (((((run.trans loads).trans test).trans sw).trans sh).trans sc).trans sj,
    rfl, fun j hj => ⟨(ot j hj).1, (ot j hj).2.1, (ot j hj).2.2⟩, ?_⟩
  have hsub : Sub [(o.dst + 32 * 0, o.dst + 32 * 2 ^ (d + 1))] [(o.dst, o.dst + 64 * ownerPairs o.r)] := by
    intro q hq; simp only [List.mem_singleton] at hq; subst q
    exact ⟨_, List.mem_singleton_self _, by omega, by rw [hn]; omega⟩
  exact ((fy.weaken (fun _ h => h) (by simp [Sub])).trans (ft.weaken (by decide) hsub)).trans (frR rfl rfl _)

/-! ### The climb -/

/-- Levels below this one are not climbed (round 0 stops after the depth-two guards). -/
def skipD (r : Nat) : Nat := if r = 0 then 2 else 0

/-- Cost of `d` levels. -/
def climbK (r : Nat) : Nat → Nat
  | 0 => 0
  | d + 1 => 10 + (2 ^ (d + 1) * (111 + 23 * cap r d) + (2 + (if d = 0 ∨ (r = 0 ∧ d = 2) then 24 + 10 * 2 ^ (d + 1)
      else 2 ^ d * 77 + (2 + climbK r d))))
def climbB (r : Nat) : Nat → Nat
  | 0 => 0
  | d + 1 => 2 ^ (d + 1) * cap r d + (if d = 0 ∨ (r = 0 ∧ d = 2) then 0 else 2 ^ d + climbB r d)

/-- What `d` levels may write. -/
def climbW (o : Own) (d : Nat) : List (Nat × Nat) :=
  [hbR, (0x5c200, 0x5c600), (o.F + 120, o.F + 144), if o.act then (o.slot (skipD o.r), o.slot 0 + 32 * d) else hbR,
    (o.dst, o.dst + 64 * ownerPairs o.r)]

/-- State after the output copy. -/
structure TopAt (o : Own) (s t : MachineState) (d : Nat) (x : List Node × List Node) : Prop where
  pc : t.pc = 0x18e0#64
  fr : Fr cClob (climbW o d) s t
  len1 : x.1.length = 2 * ownerPairs o.r
  outs : ∀ k < x.1.length, Nd t (o.dst + 32 * k) (x.1.getD k 0)
  len : x.2.length = d - skipD o.r
  eds : o.act → ∀ e < x.2.length, Nd t (o.slot (e + skipD o.r)) (x.2.getD e 0)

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
  · have := slot_eq o d; have := slot_eq o (skipD o.r)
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
    (ih : ∀ e, d = e + 1 → skipD o.r ≤ e → ∀ (cur : List Node) (s : MachineState), s.pc = pcO 94 → Ctx o s →
      s.getReg .x22 = BitVec.ofNat 64 (2 ^ d) → s.getReg .x23 = BitVec.ofNat 64 (roundL o.r - d) → (Arr s 0x5c200 (2 ^ d) fun j => cur.getD j 0) →
      Run s (ftsClimbM o.pos o.r o.ow o.lf o.ds d cur) (climbK o.r d) (climbB o.r d) fun t x => TopAt o s t d x)
    (cur : List Node) (hd : d < roundL o.r) (hsk : skipD o.r ≤ d) (hpc : s.pc = pcO 94) (c : Ctx o s)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 (2 ^ (d + 1))) (h23 : s.getReg .x23 = BitVec.ofNat 64 (roundL o.r - 1 - d)) (hcur : Arr s 0x5c200 (2 ^ (d + 1)) fun j => cur.getD j 0) :
    Run s (ftsClimbM o.pos o.r o.ow o.lf o.ds (d + 1) cur) (climbK o.r (d + 1)) (climbB o.r (d + 1)) fun t x => TopAt o s t (d + 1) x := by
  have hsm := ok.slot_le hd; have hF0 := ok.F0; have hF1 := ok.F1; have hd0 := ok.d0; have hd1 := ok.d1
  have hL := (shape o.r ok.r).1
  have hs16 : 2 ^ (d + 1) ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) (by omega)
  have h2d : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ]; omega
  have hW1 := subW1 o d hsk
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
    (K' := 2 + (if d = 0 ∨ (o.r = 0 ∧ d = 2) then 24 + 10 * 2 ^ (d + 1) else 2 ^ d * 77 + (2 + climbK o.r d)))
    (B' := if d = 0 ∨ (o.r = 0 ∧ d = 2) then 0 else 2 ^ d + climbB o.r d) fun t2 ch h2 => ?_)).mono (by rw [climbK]; omega) (by rw [climbB]) fun _ _ h => h
  obtain ⟨hlen, p2, f2, e2, ed2⟩ := h2
  have C2 : Ctx o t2 := C1.frame ok f2 (by decide) hcw
  obtain ⟨t3, s3, p3, b22, b27, f3⟩ := mid_run ok p2 hd (by rw [f2.1 _ (by decide), f1.1 _ (by decide)]; exact h22) ((f2.1 _ (by decide)).trans a24)
  have C3 : Ctx o t3 := C2.frame ok f3 (by decide) (by simp [Sub])
  have F3 : Fr cClob (climbW o (d + 1)) s t3 := ((f1.weaken (by decide) hW0).trans (f2.weaken (by decide) hW1)).trans (f3.weaken (by decide) hW0)
  have ed3 : o.act → Nd t3 (o.slot d) (ch.getD (o.sib d) 0).2 := fun h => (ed2 h).frame f3.2 (by omega) (by simp)
  have e3 : Arr t3 0x5c400 (2 ^ (d + 1)) fun j => (ch.map Prod.fst).getD j 0 := fun j hj => by
    simp only [getD_fst]; exact (e2.frame f3.2 (by omega) (by simp)) j hj
  have t24 : t3.getReg .x24 = BitVec.ofNat 64 d := by rw [f3.1 _ (by decide), f2.1 _ (by decide)]; exact a24
  refine (Run.steps s3 le_rfl ?_).mono (K := 2 + (if d = 0 ∨ (o.r = 0 ∧ d = 2) then 24 + 10 * 2 ^ (d + 1) else 2 ^ d * 77 + (2 + climbK o.r d)))
    le_rfl le_rfl fun _ _ h => h
  by_cases hst : d = 0 ∨ (o.r = 0 ∧ d = 2)
  · -- stop: copy the chain ends out
    obtain ⟨t4, k4, hk4, s4, p4, o4, f4⟩ := stop_run (ends := ch.map Prod.fst) ok p3 C3 hd hst hsk b22 t24 b27 e3
    simp only [if_pos hst, pure_bind]
    refine (Run.steps s4 le_rfl (Run.ret ⟨p4, F3.trans (f4.weaken (fun _ h => h) ?_), ?_, fun k hk => ?_, ?_, fun ha e he => ?_⟩)).mono
      (by omega) (Nat.zero_le _) fun _ _ h => h
    · simp only [Sub, List.mem_singleton, forall_eq]; exact ⟨(o.dst, o.dst + 64 * ownerPairs o.r), by simp [climbW], le_rfl, le_rfl⟩
    · simp only [List.length_map, hlen]; exact pairs_eq hst hsk
    · simp only [List.length_map, hlen] at hk; exact o4 k hk
    · have := skip_eq hst hsk; simp only [List.length_singleton]; unfold skipD; omega
    · simp only [List.length_singleton] at he
      obtain rfl : e = 0 := by omega
      have hk : 0 + skipD o.r = d := by have := skip_eq hst hsk; unfold skipD; omega
      rw [hk]
      exact (ed3 ha).frame f4.2 (by omega) (by simp; omega)
  · -- parents, then the next level
    have h0 : d ≠ 0 := fun h => hst (Or.inl h)
    have hs2 : ¬ (o.r = 0 ∧ d = 2) := fun h => hst (Or.inr h)
    simp only [if_neg hst]
    refine (Run.bind (nodes_run ok p3 C3 hd (by omega) hs2 b22 t24 b27 e3) (K' := 2 + climbK o.r d) (B' := climbB o.r d)
      fun t4 nxt h4 => ?_).mono (by omega) (by omega) fun _ _ h => h
    obtain ⟨_, p4, f4, e4⟩ := h4
    have C4 : Ctx o t4 := C3.frame ok f4 (by decide) (by simp [Sub, cWr])
    obtain ⟨t5, s5, p5, a23, f5⟩ := qA_run p4 (by rw [f4.1 _ (by decide), f3.1 _ (by decide), f2.1 _ (by decide), f1.1 _ (by decide)]; exact h23)
    rw [show roundL o.r - 1 - d + 1 = roundL o.r - d by omega] at a23
    have C5 : Ctx o t5 := C4.frame ok f5 (by decide) (by simp [Sub])
    have F5 : Fr cClob (climbW o (d + 1)) s t5 := (F3.trans (f4.weaken (by decide) hW3)).trans (f5.weaken (by decide) hW0)
    have ed5 : o.act → Nd t5 (o.slot d) (ch.getD (o.sib d) 0).2 := fun h => ((ed3 h).frame f4.2 (by omega) (by simp; omega)).frame f5.2 (by omega) (by simp)
    have e5 := e4.frame f5.2 (by omega) (by simp)
    have hsk' : skipD o.r ≤ d - 1 := by
      unfold skipD at hsk ⊢; by_cases h : o.r = 0
      · rw [if_pos h] at hsk ⊢; have := fun e => hs2 ⟨h, e⟩; omega
      · rw [if_neg h]; omega
    refine (Run.steps s5 le_rfl (Run.bind (ih (d - 1) (by omega) hsk' nxt t5 p5 C5 (by rw [f5.1 _ (by decide), f4.1 _ (by decide)]; exact b22) a23 e5) (K' := 0) (B' := 0)
      fun t6 x h6 => Run.ret ?_)).mono (by omega) le_rfl fun _ _ h => h
    refine ⟨h6.pc, F5.trans (h6.fr.weaken (fun _ h => h) (subW2 o d)), h6.len1, h6.outs, by simp [h6.len]; omega, fun ha e he => ?_⟩
    simp only [List.length_append, List.length_singleton, h6.len] at he
    simp only [getD_push, h6.len]
    rcases (show e < d - skipD o.r ∨ e = d - skipD o.r by omega) with h | rfl
    · rw [if_pos h]; exact h6.eds ha e (by rw [h6.len]; exact h)
    · rw [if_neg (by omega), if_pos rfl, show d - skipD o.r + skipD o.r = d by omega]
      exact (ed5 ha).frame h6.fr.2 (by omega) (slot_out ok hd)

theorem climb_run {o : Own} (ok : o.Ok) : ∀ (d : Nat) (cur : List Node) (s : MachineState), d < roundL o.r → skipD o.r ≤ d → s.pc = pcO 94 → Ctx o s →
    s.getReg .x22 = BitVec.ofNat 64 (2 ^ (d + 1)) → s.getReg .x23 = BitVec.ofNat 64 (roundL o.r - 1 - d) → (Arr s 0x5c200 (2 ^ (d + 1)) fun j => cur.getD j 0) →
    Run s (ftsClimbM o.pos o.r o.ow o.lf o.ds (d + 1) cur) (climbK o.r (d + 1)) (climbB o.r (d + 1)) fun t x => TopAt o s t (d + 1) x
  | 0, cur, _, hd, hsk, hpc, c, h22, h23, hcur => climb_step ok 0 (fun e he => by omega) cur hd hsk hpc c h22 h23 hcur
  | d + 1, cur, _, hd, hsk, hpc, c, h22, h23, hcur => climb_step ok (d + 1) (fun e he hse cur s hpc c h22 h23 hcur => by
      obtain rfl : d = e := by omega
      refine climb_run ok d cur s (by omega) hse hpc c h22 ?_ hcur
      rw [h23]; congr 1; omega) cur hd hsk hpc c h22 h23 hcur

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

bbo_block eSP 9 2
shrincs_block ePush := symRun {} NAT_CODE_saveTen 0x2778#64 40
bbo_block eA 11 8
bbo_block eB 19 12
shrincs_block eCall := symRun {} (NAT_CODE_ownerPop.take 1) 0x18e0#64 40
shrincs_block eNine := symRun {} NAT_CODE_eNine 0x216c#64 40
shrincs_block eD := symRun {} (NAT_CODE_ownerPop.drop 1) 0x18e4#64 40

theorem eA_run {F dst : Nat} (hpc : s.pc = pcO 9) (hF8 : F % 8 = 0) (hF1 : F + 144 ≤ 0x1000000) (h2 : s.getReg .x2 = BitVec.ofNat 64 (F + 144))
    (h14 : s.getReg .x14 = BitVec.ofNat 64 dst) :
    ∃ t, Steps emuSignImage s 21 21 t ∧ t.pc = pcO 19 ∧ t.getReg .x2 = BitVec.ofNat 64 F ∧ t.getReg .x8 = s.getReg .x10 ∧ t.getReg .x9 = s.getReg .x11 ∧
      t.getReg .x18 = s.getReg .x12 ∧ t.getReg .x19 = s.getReg .x13 ∧ t.getReg .x3 = s.getReg .x3 ∧ t.getReg .x4 = s.getReg .x4 ∧ Saved s F t ∧
      t.getMem (BitVec.ofNat 64 (F + 104)) = BitVec.ofNat 64 dst ∧ MemEqOutside [(F, F + 112)] s t := by
  have hF : F + 144 ≤ 2 ^ 63 := by omega
  have sa := blk eSP (by decide) hpc trivial
  set u := eSP.res.toState s with hu
  have u2 : u.getReg .x2 = BitVec.ofNat 64 F := by
    ev [hu,eSP.res,h2,wrap144,Nat.reduceSub,Nat.reduceLeDiff,Nat.reduceLT,Nat.add_zero]
  have sb := symRun_sound ePush codeAt_NAT_saveTen u rfl (by
    ev [ePush.res,u2,bv_ofNat_add]
    repeat' apply And.intro
    all_goals exact av8 (by omega) (by omega))
  set v := ePush.res.toState u with hv
  have v2 : v.getReg .x2 = BitVec.ofNat 64 F := u2
  have sc := blk eA (by decide) (show v.pc = _ from by ev [hv,hu,ePush.res,eSP.res] <;> decide) (by
    ev [eA.res,v2,bv_ofNat_add]
    repeat' apply And.intro
    all_goals exact av8 (by omega) (by omega))
  have hm : ∀ x, (eA.res.toState v).getMem x =
      if x = BitVec.ofNat 64 (F + 104) then s.getReg .x14 else
      if x = BitVec.ofNat 64 (F + 96) then s.getReg .x27 else
      if x = BitVec.ofNat 64 (F + 88) then s.getReg .x26 else
      if x = BitVec.ofNat 64 (F + 80) then s.getReg .x25 else
      if x = BitVec.ofNat 64 (F + 72) then s.getReg .x24 else
      if x = BitVec.ofNat 64 (F + 64) then s.getReg .x23 else
      if x = BitVec.ofNat 64 (F + 56) then s.getReg .x22 else
      if x = BitVec.ofNat 64 (F + 48) then s.getReg .x21 else
      if x = BitVec.ofNat 64 (F + 40) then s.getReg .x20 else
      if x = BitVec.ofNat 64 (F + 32) then s.getReg .x19 else
      if x = BitVec.ofNat 64 (F + 24) then s.getReg .x18 else
      if x = BitVec.ofNat 64 (F + 16) then s.getReg .x9 else
      if x = BitVec.ofNat 64 (F + 8) then s.getReg .x8 else
      if x = BitVec.ofNat 64 (F + 0) then s.getReg .x1 else
      s.getMem x := by
    intro x
    simp only [Result.toState_getMem, eA.res, memEval, Addr.eval, E.eval, v2, bv_ofNat_add]
    simp only [hv, Result.toState_getMem, ePush.res, memEval, Addr.eval, E.eval, u2, bv_ofNat_add]
    rfl
  refine ⟨_, (sa.trans sb).trans sc, rfl, v2, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · intro q hq
    simp only [savedL, List.mem_cons, List.not_mem_nil, or_false] at hq
    rw [hm]
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [off_inj hF, Nat.reduceLT, Nat.reduceEqDiff, if_true, if_false]
  · rw [hm, if_pos rfl, h14]
  · intro a ha
    have h0 := ha _ (List.mem_singleton.mpr rfl)
    have hn : ∀ k, k < 112 → a ≠ BitVec.ofNat 64 (F + k) := by
      rintro k hk rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at h0; simp only at h0; omega
    rw [hm]
    repeat' rw [if_neg (hn _ (by decide))]

theorem eB_run {F r ow pos : Nat} (hpc : s.pc = pcO 19) (hF8 : F % 8 = 0) (hF0 : 0x200000 ≤ F) (hF1 : F + 144 ≤ 0xfffa70) (hr : r < 15) (how : ow < 2 ^ 16) (hp : pos < 2 ^ 40)
    (h2 : s.getReg .x2 = BitVec.ofNat 64 F) (h8 : s.getReg .x8 = BitVec.ofNat 64 r) (h9 : s.getReg .x9 = BitVec.ofNat 64 ow)
    (hpos : s.getMem 0x10e0#64 = BitVec.ofNat 64 pos) (hrow : s.getMem (BitVec.ofNat 64 (0xfffd38 + 8 * r)) = rowW r) :
    ∃ t, Steps emuSignImage s 12 12 t ∧ t.pc = (if r = 14 then pcO 31 else pcO 74) ∧ t.getReg .x20 = BitVec.ofNat 64 (bgsWord1 pos 0 ow) ∧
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

theorem end_run {u : MachineState} {F : Nat} (hpc : u.pc = 0x18e0#64) (hF8 : F % 8 = 0) (hF1 : F + 144 ≤ 0x1000000) (hF0 : 0x200000 ≤ F)
    (h2 : u.getReg .x2 = BitVec.ofNat 64 F) (hs : Saved s F u) :
    ∃ t, Steps emuSignImage u 17 17 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x2 = BitVec.ofNat 64 (F + 144) ∧ t.getReg .x3 = u.getReg .x3 ∧
      t.getReg .x4 = u.getReg .x4 ∧ (∀ q ∈ savedL, t.getReg q.2 = s.getReg q.2) ∧ ∀ x, t.getMem x = u.getMem x := by
  have a5 : u.getReg .x2 + 144#64 = BitVec.ofNat 64 (F + 144) := by rw [h2]; exact bv_ofNat_add F 144
  have sc := symRun_sound eCall (codeAt_NAT_ownerPop.piece 0 1 (by decide)) u hpc trivial
  let z := eCall.res.toState u
  have sz := symRun_sound eNine (codeAt_NAT_eNine) z rfl (by
    ev [z,eCall.res,eNine.res,h2,bv_ofNat_add,BitVec.add_zero]
    repeat' apply And.intro
    all_goals exact av8 (by omega) (by omega))
  let y := eNine.res.toState z
  have s2 := symRun_sound eD (codeAt_NAT_ownerPop.piece 1 6 (by decide)) y
      (by change (0x18e4#64 &&& ~~~1#64 : Word) = _; decide) (by
    ev [y,z,eNine.res,eCall.res,eD.res, h2, bv_ofNat_add, BitVec.add_zero]
    repeat' apply And.intro
    all_goals exact av8 (by omega) (by omega))
  have m1 : ∀ x, z.getMem x = u.getMem x := fun x => SymState.memEq_of_nil rfl u _ x
  have m2 : ∀ x, y.getMem x = z.getMem x := fun x => SymState.memEq_of_nil rfl z _ x
  have m3 : ∀ x, (eD.res.toState y).getMem x = y.getMem x := fun x => SymState.memEq_of_nil rfl y _ x
  refine ⟨eD.res.toState y, ((sc.trans sz).trans s2).of_eq rfl rfl, ?_, a5, rfl, rfl, fun q hq => ?_, fun x => ((m3 x).trans (m2 x)).trans (m1 x)⟩
  · ev [y,z,eNine.res,eCall.res,eD.res,Result.toState_getMem,memEval, h2]
    have h := hs (0, .x1) (by decide)
    simp only [Nat.add_zero] at h
    rw [h]; rfl
  · have h := hs q hq
    simp only [savedL, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      ev [y,z,eNine.res,eCall.res,eD.res,Result.toState_getMem,memEval, h2, bv_ofNat_add] <;> exact h

bbo_block iA 74 6
bbo_block iB 92 2
bbo_block iC 93 1
bbo_block iZ 31 1

/-- Registers that the leaves change, and what they may write. -/
def lClob : List Reg := .x21 :: cClob
def leafW (o : Own) : List (Nat × Nat) := [(o.F + 120, o.F + 144), hbR, prfR, (0x5c200, 0x5c400), if o.act ∧ o.r = 14 then (0x2000, 0x2000 + 24) else hbR]

/-- State between the leaves and the climb. -/
structure LeavesAt (o : Own) (s t : MachineState) (lv : List (Node × Node)) : Prop where
  pc : t.pc = pcO 94
  ctx : Ctx o t
  x22 : t.getReg .x22 = BitVec.ofNat 64 (2 ^ roundL o.r)
  x23 : t.getReg .x23 = BitVec.ofNat 64 0
  fr : Fr lClob (leafW o) s t
  arr : Arr t 0x5c200 (2 ^ roundL o.r) fun j => (lv.getD j 0).1
  guard : o.act → o.r = 14 → Nd t 0x2000 (lv.getD o.lf 0).2

def leafB (r : Nat) : Nat := if r = 14 then 76 else if 1 ≤ r then 0 else 2 ^ roundL r
def leafK (r : Nat) : Nat := if r = 14 then 2300 else 1200

theorem row_frame {r : Nat} {mg : List (List Node)} {rs : List (Nat × Nat)} (hmg : mg.length ≤ 1024)
    (row : RowAt s r mg) (hm : MemEqOutside rs s t) (hf : ∀ a ∈ rs, 0xf0000 ≤ a.1 ∨ a.2 ≤ 0xb0000) :
    RowAt t r mg := by
  intro hl hh i hi j hj
  exact nd_iff.mpr ((nd_iff.mp (row hl hh i hi j hj)).frame hm (by omega) fun a ha => by have := hf a ha; omega)

theorem child_eq {r ow x : Nat} (hr : r < 14) (hx : x < 2 ^ roundL r) : child r ow x = ow * 2 ^ roundL r % 512 + x := by
  unfold child
  rcases (show roundL r = 4 ∨ roundL r = 3 by unfold roundL; split_ifs <;> simp) with h | h <;> rw [h] at hx ⊢ <;> omega

/-- Rounds 0 to 13. -/
theorem leavesA {o : Own} {mg : List (List Node)} (row : RowAt s o.r mg) (ok : o.Ok) (hr : o.r ≠ 14) {src : Nat} {tops : List (Node × Node)} (seed : List Node)
    {U : Nat} (hlen : mg.length = smGroups U o.r) (howU : o.ow < nOwners U o.r) (hu : U = 16 ∨ U = 32 ∨ U = 64) (hpc : s.pc = pcO 74) (c : Ctx o s)
    (how : o.ow < 512) (h9 : s.getReg .x9 = BitVec.ofNat 64 o.ow) (h18 : s.getReg .x18 = BitVec.ofNat 64 src) (hs8 : src % 8 = 0) (hlo : 0xa0000 ≤ src) (hhi : src + 0x8000 ≤ 0xb0000)
    (ht : ∀ x < 2 ^ roundL o.r, Nd s (src + 64 * child o.r o.ow x) (tops.getD (child o.r o.ow x) 0).1 ∧ Nd s (src + 64 * child o.r o.ow x + 32) (tops.getD (child o.r o.ow x) 0).2) :
    Run s (ftsLeavesM seed o.pos o.r o.ow tops mg (o.ds.getD 2 0)) (leafK o.r) (leafB o.r) (LeavesAt o s) := by
  have hr14 : o.r < 14 := by have := ok.r; omega
  have hL := (shape o.r ok.r).1
  have hL16 : 2 ^ roundL o.r ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) hL
  have hbc : ∀ x < 2 ^ roundL o.r, child o.r o.ow x = o.ow * 2 ^ roundL o.r % 512 + x := fun x hx => child_eq hr14 hx
  have hbm : o.ow * 2 ^ roundL o.r % 512 + 16 ≤ 512 + 16 := by omega
  have s1 := blk iA (by decide) hpc trivial
  have f1 : Fr [.x24, .x23, .x27, .x25] [] s (iA.res.toState s) := frR rfl rfl _
  have hsh : (BitVec.ofNat 64 (roundL o.r)).toNat % 64 = roundL o.r := by rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  have a23 : (iA.res.toState s).getReg .x23 = BitVec.ofNat 64 (o.ow * 2 ^ roundL o.r % 512) := by
    rw [Result.toState_getReg]; simp only [iA.res, RegFile.get, E.eval, BinOp.eval, h9, c.x21, hsh, shl_nat]
    have hmul : o.ow * 2 ^ roundL o.r ≤ 512 * 2 ^ 4 := Nat.mul_le_mul how.le hL16
    have h := VfCommonHelpers.bv_and_mask_eq (BitVec.ofNat 64 (o.ow * 2 ^ roundL o.r)) 9 (by decide)
    rw [bv_ofNat_toNat_of_lt (by omega)] at h
    exact h
  have a25 : (iA.res.toState s).getReg .x25 = BitVec.ofNat 64 (2 ^ roundL o.r) := by
    rw [Result.toState_getReg]; simp only [iA.res, RegFile.get, E.eval, BinOp.eval, c.x21, hsh, shl_nat, Nat.one_mul]
  have a24 : (iA.res.toState s).getReg .x27 = BitVec.ofNat 64 0 := rfl
  have az : (iA.res.toState s).getReg .x24 = 0#64 := rfl
  have p1 : (iA.res.toState s).pc = pcO 80 := rfl
  unfold ftsLeavesM
  rw [if_neg hr]
  refine (Run.steps s1 (by decide) (K := 2 ^ roundL o.r * 70 + 2) (B := leafB o.r) ?_).mono
    (by simp only [iA.res, leafK, if_neg hr]; omega) le_rfl fun _ _ h => h
  generalize iA.res.toState s = t1 at *
  have hT : ∀ x < 2 ^ roundL o.r, Nd t1 (src + 64 * (o.ow * 2 ^ roundL o.r % 512 + x)) (tops.getD (o.ow * 2 ^ roundL o.r % 512 + x) 0).1 ∧
      Nd t1 (src + 64 * (o.ow * 2 ^ roundL o.r % 512 + x) + 32) (tops.getD (o.ow * 2 ^ roundL o.r % 512 + x) 0).2 := fun x hx => by
    have h := ht x hx
    rw [hbc x hx] at h
    exact ⟨h.1.frame f1.2 (by omega) (by simp), h.2.frame f1.2 (by omega) (by simp)⟩
  refine Run.andThen (P := fun t as => as.length = 2 ^ roundL o.r ∧ t.pc = pcO 92 ∧
    Fr (.x27 :: callerClob) [hbR, curR] t1 t ∧ Arr t 0x5c200 (2 ^ roundL o.r) fun j => (as.getD j 0).1) ?_ ?_
  · rw [leafB, if_neg hr]
    by_cases hm : 1 ≤ o.r
    · rw [if_pos hm, if_pos hm]
      have hmg : mg.length ≤ 1024 := by have := (owner_room hu o.r ok.r).2.1; omega
      exact lookup_loop hr14 hm how hlen howU hu hbc (row_frame hmg row f1.2 (by simp)) p1
        ((f1.1 _ (by decide)).trans c.x8) ((f1.1 _ (by decide)).trans h9) a23 a24 a25 az
    · rw [if_neg hm, if_neg hm]
      simpa only [Nat.mul_one] using gl_loop (r := o.r) (ow := o.ow) (pos := o.pos) (tops := tops) p1 (by omega) hL ((f1.1 _ (by decide)).trans c.x8) ((f1.1 _ (by decide)).trans h18)
        ((f1.1 _ (by decide)).trans c.x20) a23 a24 a25 az hs8 (by omega) (by omega) hbc hT
  rintro t2 lv ⟨_, p2, f2, e2⟩
  have f3 : Fr lClob (leafW o) t2 (iB.res.toState t2) := frR rfl rfl _
  have F2 : Fr lClob (leafW o) s t2 := (f1.weaken (by decide) (by simp [Sub])).trans (f2.weaken (by decide) (by simp [Sub, leafW]))
  have C2 : Ctx o t2 := (c.frame ok f1 (by decide) (by simp [Sub])).frame ok f2 (by decide) (by simp [Sub, cWr])
  have f3' : Fr cClob [] t2 (iB.res.toState t2) := frR rfl rfl _
  exact ⟨iB.res.toState t2, 2, le_rfl, blk iB (by decide) p2 trivial, rfl, C2.frame ok f3' (fun _ h => h) (by simp [Sub]), (f2.1 .x25 (by decide)).trans a25, rfl, F2.trans f3,
    e2.frame f3'.2 (by omega) (by simp), fun _ h => absurd h hr⟩

/-- Round 14: the four chain starts come from the seed table (`SG_seed_d`). -/
theorem leavesB (mg : List (List Node)) {o : Own} (ok : o.Ok) (hr : o.r = 14) (tops : List (Node × Node)) {seed : List Node} (hpc : s.pc = pcO 32) (c : Ctx o s)
    (hseed : SeedsAt s seed) (how : o.ow < 512) (h9 : s.getReg .x9 = BitVec.ofNat 64 o.ow) (hF : 0x619000 ≤ o.F) :
    Run s (ftsLeavesM seed o.pos o.r o.ow tops mg (o.ds.getD 2 0)) 2299 (leafB o.r) (LeavesAt o s) := by
  have hL : roundL o.r = 2 := (shape o.r ok.r).2.2.1 hr
  unfold ftsLeavesM
  rw [if_pos hr]
  have sa := blk sA (by decide) hpc trivial
  have sc := blk sB (by decide) (s := sA.res.toState s) rfl trivial
  let t1 := sB.res.toState (sA.res.toState s)
  have f1 : Fr [.x5,.x23,.x27] [] s t1 := (frR (r := sA.res) rfl rfl _).trans (frR rfl rfl _)
  have hs : Seeds t1 o.ow (fun x => seed.getD (4*o.ow+x) 0) := by
    refine ⟨?_,how,fun j hj => ?_⟩
    · unfold t1; ev [sB.res,sA.res,h9,shl_nat,bv_ofNat_add,seedBase]; congr 1; omega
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
  have gs := guards_run ok hr (s := t1) rfl (c.frame ok f1 (by decide) (by simp [Sub])) rfl hs hF
  refine (Run.steps (sa.trans sc) (by decide) (Run.andThen (c := 3) gs ?_)).mono
    (by decide) (by rw [leafB, if_pos hr]) fun _ _ h => h
  rintro t2 lv ⟨_, p2, a24f, f2, e2, g2⟩
  have hsub : Sub (g14R o) (cWr o) := by cases h : o.act <;> simp [Sub, g14R, cWr, h]
  have C2 : Ctx o t2 := (c.frame ok f1 (by decide) (by simp [Sub, cWr])).frame ok f2 (by decide) hsub
  have s3 := blk gJ (by decide) p2 trivial
  let u := gJ.res.toState t2
  have pu : u.pc = pcO 92 := rfl
  have s5 := blk iB (by decide) pu trivial
  have f3 : Fr cClob [] t2 (iB.res.toState u) :=
    (frR rfl rfl [] : Fr cClob [] t2 (gJ.res.toState t2)).trans (frR rfl rfl _)
  have F2 : Fr lClob (leafW o) s t2 := (f1.weaken (by decide) (by simp [Sub, leafW])).trans (f2.weaken (by decide) (by
    cases h : o.act <;> simp [Sub, g14R, leafW, h, hr]))
  refine ⟨iB.res.toState u, 3, by decide, s3.trans s5, rfl, C2.frame ok f3 (fun _ h => h) (by simp [Sub]), by rw [hL]; exact a24f, rfl,
    F2.trans (f3.weaken (by decide) (by simp [Sub])), by rw [hL]; exact e2.frame f3.2 (by decide) (by simp), fun ha _ => (g2 ha).frame f3.2 (by decide) (by simp)⟩

/-! ### The whole routine -/

theorem cost_all : ∀ r < 15, 34 + (leafK r + (climbK r (roundL r) + 22)) ≤ 11000 ∧ leafB r + climbB r (roundL r) ≤ ownB r := by decide +kernel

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
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(o.F,o.F+144), by simp [ownW], by simp, le_rfl⟩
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
  · exact ⟨(o.dst, o.dst + 64 * ownerPairs o.r), by simp [ownW], le_rfl, le_rfl⟩

theorem memW {rs : List (Nat × Nat)} {o : Own} (h : MemEqOutside rs s t) (hs : Sub rs (ownW o)) : MemEqOutside (ownW o) s t :=
  h.mono fun a ha r hr => by obtain ⟨r', h1, h2, h3⟩ := hs r hr; have := ha r' h1; omega

theorem owner_run {o : Own} {mg : List (List Node)} (row : RowAt s o.r mg) (ok : o.Ok) {src : Nat} {tops : List (Node × Node)} {seed : List Node} {U : Nat}
    (hlen : mg.length = smGroups U o.r) (howU : o.ow < nOwners U o.r) (hu : U = 16 ∨ U = 32 ∨ U = 64) (hstack : 0x619000 ≤ o.F)
    (hpc : s.pc = NAT_PC_bbo) (how : o.ow < 512) (hp : o.pos < 2 ^ 40)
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
  have hp4 : ownerPairs o.r ≤ 4 := by unfold ownerPairs; split <;> omega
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
      refine (Run.steps (blk iZ (by decide) p2 trivial) (by decide) (leavesB mg (s := iZ.res.toState t2) (seed := seed) ok hr tops rfl (mk _ f3 (by rw [hL.2.2.1 hr]; rfl)) ?_ how ?_ hstack)).mono (by rw [leafK, if_pos hr]; decide) le_rfl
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
  refine (Run.steps s1 le_rfl (Run.steps s2 le_rfl (Run.bind leaves (K' := climbK o.r (roundL o.r) + 21) (B' := climbB o.r (roundL o.r)) fun t3 lv h3 => ?_))).mono (by omega) hcost.2 fun _ _ h => h
  have hsk : skipD o.r ≤ d := by
    unfold skipD; by_cases h : o.r = 0
    · rw [if_pos h]; rw [h] at hd; change 4 = _ at hd; omega
    · rw [if_neg h]; omega
  have hcl := climb_run ok d (lv.map Prod.fst) t3 (by omega) hsk h3.pc h3.ctx (by rw [← hd]; exact h3.x22) (by rw [h3.x23]; congr 1; omega)
    (by rw [← hd]; intro j hj; simp only [getD_fst]; exact h3.arr j hj)
  rw [← hd] at hcl
  refine Run.bind hcl (K' := 21) (B' := 0) fun t4 x h4 => ?_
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
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · left; simp only; omega
      all_goals right; (try split) <;> simp only <;> omega
  have sv4 : Saved s o.F t4 := fun q hq => by
    have hq' : q.1 < 112 := by revert q; decide
    exact (key4 _ (by omega) (by omega)).trans (sv2 q hq)
  have a2' := (h4.fr.1 .x2 (by decide)).trans h3.ctx.x2
  obtain ⟨t5, s5, p5, c2, c3, c4, cs, m6⟩ := end_run h4.pc hF8 (by omega) hF0 a2' sv4
  have keep : ∀ a nd, Nd t4 a nd → Nd t5 a nd := fun a nd h => ⟨(m6 _).trans h.1, (m6 _).trans h.2.1, (m6 _).trans h.2.2⟩
  refine (Run.steps s5 le_rfl (Run.ret (P := Done o s) ⟨p5, fun r hr => ?_, ?_, by simp [ownerPairs], ?_, fun ha h => ?_, fun ha i hi => ?_⟩)).mono (by omega) le_rfl fun _ _ h => h
  · have e3 : t5.getReg .x3 = s.getReg .x3 := by rw [c3, h4.fr.1 _ (by decide), h3.fr.1 _ (by decide), f2.1 _ (by decide), a3]
    have e4 : t5.getReg .x4 = s.getReg .x4 := by rw [c4, h4.fr.1 _ (by decide), h3.fr.1 _ (by decide), f2.1 _ (by decide), a4]
    have hsv : ∀ r, r ∈ savedL.map Prod.snd → t5.getReg r = s.getReg r := fun r h => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h; exact cs q hq
    cases r <;> first | exact e3 | exact e4 | exact c2.trans h2.symm | exact hsv _ (by decide) | exact absurd (by decide) hr | rfl
  · refine (memW m2 ?_).trans ((memW h3.fr.2 (subL o)).trans ((memW h4.fr.2 (subC o)).trans (memW (rs := []) (fun x _ => m6 x) (by simp [Sub]))))
    simp [Sub, ownW]
  · intro i hi
    have hi' : i < ownerPairs o.r := by simpa [ownerPairs] using hi
    have hl := h4.outs (2*i) (by rw [h4.len1]; omega)
    have hr := h4.outs (2*i+1) (by rw [h4.len1]; omega)
    rw [show o.dst + 32 * (2*i) = o.dst + 64*i by omega] at hl
    rw [show o.dst + 32 * (2*i+1) = o.dst + 64*i + 32 by omega] at hr
    rw [← List.getElem_eq_getD (h := hi),List.getElem_map,List.getElem_range]
    exact ⟨nd_iff.mpr (keep _ _ hl),nd_iff.mpr (keep _ _ hr)⟩
  · refine keep _ _ ((h3.guard ha h).frame h4.fr.2 (by omega) fun r hr => ?_)
    simp only [climbW, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · right; simp
    · left; simp
    · left; simp only; omega
    · rw [if_pos ha]; left; simp only; omega
    · left; simp only; omega
  · rw [Nat.add_comm]
    exact keep _ _ (h4.eds ha i (by rw [h4.len]; omega))

/-- Round lengths of the two cap lists agree (round 14: `[9, 12, 19]` here, `[9, 14, 19]` in `S2795`). -/
theorem caps_len_eq : ∀ r < 15, (S2795.caps r).length = (CodeW.caps r).length := by decide

/-- **`bgs_build_owner`**, as `FtsOwnerSpec.lean` states it (PR 898 statement, native `bbo`). -/
theorem buildOwner_spec : OwnerSpec 11000 ownB := by
  intro s hpc seed gd r ow src dst tops mg act hr how hro hgd hseed hds hbuf htops hlen hmg hsp hhi ha0 ha1 ha2 ha3 ha4
  have hposl : gd.pos.nat < 2 ^ 40 := by
    have h0 : gd.pos.lf0.val < 512 := gd.pos.lf0.isLt; have h1 : gd.pos.lf1.val < 992 := gd.pos.lf1.isLt
    have h2 : gd.pos.lf2.val < 512 := gd.pos.lf2.isLt; have h3 : gd.pos.lf3.val < 412 := gd.pos.lf3.isLt
    unfold HTPos.nat; omega
  have hr2 : RODATA_LO = 0xfffa70 := rfl
  have hstack := hsp.1.2.1
  obtain ⟨hs8, hs0, -⟩ := hsp.1.ok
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
  obtain ⟨F, hF⟩ : ∃ F, (s.getReg .x2).toNat = F + 144 := ⟨(s.getReg .x2).toNat - 144, by omega⟩
  have h2 : s.getReg .x2 = BitVec.ofNat 64 (F + 144) := by rw [← hF]; simp
  have how' := lt_of_lt_of_le how hn.1
  have how0 : r = 0 → ow < 64 := fun h => lt_of_lt_of_le how (hn.2 h)
  let o : Own := ⟨r, ow, gd.pos.nat, F, ownerBase dst r ow, gd.ch.leaf r, act, gd.ch.digits r⟩
  have ok : o.Ok := {
    r := hr, F8 := by change F % 8 = 0; omega, F0 := by change _ ≤ F; omega, F1 := by change F + 144 ≤ _; omega
    d8 := by simp only [o,ownerBase,ownerPairs]; split_ifs at hbuf ⊢ <;> omega
    d0 := by simp only [o,ownerBase,ownerPairs]; split_ifs at hbuf ⊢ <;> omega
    d1 := by
      simp only [o,ownerBase,ownerPairs]; split_ifs at hbuf ⊢ with h
      · have := how0 h; omega
      · omega
    lf := by change gd.ch.leaf r < 2 ^ roundL r; rw [CodeW.Choice.leaf, dif_pos hr]; exact (gd.ch.lf ⟨r, hr⟩).isLt, ds := hw hr }
  have hrun := owner_run (o := o) (src := src) (tops := tops) (seed := seed) hmg ok hlen how hu (by change _ ≤ F; omega) hpc how' hposl h2 ha0 ha1 ha2 ha3 ha4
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

end ShrincsGolfCandidate.S2769.Machine.FtsOwn
