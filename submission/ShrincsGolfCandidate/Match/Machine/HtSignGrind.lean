import ShrincsGolfCandidate.Match.Machine.HtSignBase
import ShrincsGolfCandidate.Match.Machine.WotsDp
import ShrincsGolfCandidate.Match.Machine.FoldImg

/-! # the counter search of `ht_sign` -/

namespace ShrincsGolfCandidate.S2769.Machine.HtS

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff searchSkipM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

shrincs_block g1 := symRun {} (hsC 144 7) (hsP 144) 60
shrincs_block g2 := symRun {} (hsC 152 7) (hsP 152) 60
shrincs_block g3 := symRun {} (hsC 159 2) (hsP 159) 60
shrincs_block g4 := symRun {} (hsC 161 3) (hsP 161) 60
shrincs_block g5 := symRun {} (hsC 164 2) (hsP 164) 60
shrincs_block g6 := symRun {} (hsC 166 2) (hsP 166) 60
shrincs_block g7 := symRun {} (hsC 168 2) (hsP 168) 60
shrincs_block g8a := symRun {} (hsC 170 2) (hsP 170) 60
shrincs_block g8 := symRun {} (hsC 172 5) (hsP 172) 60
shrincs_block g9 := symRun {} (hsC 177 2) (hsP 177) 60
shrincs_block g10 := symRun {} (hsC 179 1) (hsP 179) 60
shrincs_block g11 := symRun {} (hsC 180 3) (hsP 180) 60
shrincs_block g12 := symRun {} (hsC 183 1) (hsP 183) 60
shrincs_block g13 := symRun {} (hsC 184 1) (hsP 184) 60
shrincs_block g14 := symRun {} (hsC 185 2) (hsP 185) 60

/-! ### Number of digits `w - 1` -/

theorem ofNat_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun h' => by
  have := congrArg BitVec.toNat h'; rw [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at this; exact h this

theorem ofNat_dec {n : Nat} (h : n + 1 < 2 ^ 64) : BitVec.ofNat 64 (n + 1) + 18446744073709551615#64 = BitVec.ofNat 64 n := by
  rw [BitVec.ofNat_add, BitVec.add_assoc, show BitVec.ofNat 64 1 + 18446744073709551615#64 = 0#64 by decide, BitVec.add_zero]

/-- The end of a round. -/
theorem cnt_tail (u : MachineState) (hu : u.pc = hsP 180) (c n : Nat) (hn : n + 1 < 100)
    (h5 : u.getReg .x5 = BitVec.ofNat 64 (0x1000 + 8 * c)) (h6 : u.getReg .x6 = BitVec.ofNat 64 (n + 1)) : ∃ t, Steps signImage u 3 3 t ∧
      t.pc = (if n = 0 then hsP 183 else hsP 177) ∧ t.getReg .x5 = BitVec.ofNat 64 (0x1000 + 8 * (c + 1)) ∧ t.getReg .x6 = BitVec.ofNat 64 n ∧
      RegsPreserved [.x5, .x6] u t ∧ ∀ a, t.getMem a = u.getMem a := by
  refine ⟨_, hs_steps 180 3 g11 (by decide) u hu (by simp [Result.obligs, g11.res, Oblig.all]), ?_, ?_, ?_, SymState.regsPreserved rfl u _, SymState.memEq_of_nil rfl u _⟩
  · simp only [Result.toState_pc, g11.res, E.eval, BinOp.eval, CmpOp.eval, h6, ofNat_dec (show n + 1 < 2 ^ 64 by omega), bne_iff_ne]
    by_cases h0 : n = 0
    · rw [if_pos h0, if_neg (by rw [h0]; exact fun h => h rfl)]; decide
    · rw [if_neg h0, if_pos (ofNat_ne (by omega) (by decide) h0)]; decide
  · change u.getReg .x5 + 8#64 = _
    rw [h5]; exact (BitVec.ofNat_add ..).symm
  · change u.getReg .x6 + 18446744073709551615#64 = _
    rw [h6, ofNat_dec (by omega)]

/-- The comparison. -/
theorem cnt_cmp (s : MachineState) (hpc : s.pc = hsP 177) (c d w1 : Nat) (hc : c < 22) (hd : d < 2 ^ 64) (hw : w1 < 2 ^ 64)
    (h5 : s.getReg .x5 = BitVec.ofNat 64 (0x1000 + 8 * c)) (h7 : s.getReg .x7 = BitVec.ofNat 64 w1) (hm : s.getMem (BitVec.ofNat 64 (0x1260 + 8 * c)) = BitVec.ofNat 64 d) :
    ∃ t, Steps signImage s 2 2 t ∧ t.pc = (if d = w1 then hsP 179 else hsP 180) ∧ RegsPreserved [.x29] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have e5 : s.getReg .x5 + 608#64 = BitVec.ofNat 64 (0x1260 + 8 * c) := by
    rw [h5, ← BitVec.ofNat_add, show 0x1000 + 8 * c + 608 = 0x1260 + 8 * c by omega]
  have hv : accessValid (s.getReg .x5 + 608#64) 8 = true := by
    rw [e5]; exact accessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  refine ⟨_, hs_steps 177 2 g9 (by decide) s hpc (by simpa [Result.obligs, g9.res, Oblig.all, Oblig.holds, Addr.eval, E.eval] using hv), ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  simp only [Result.toState_pc, g9.res, E.eval, BinOp.eval, CmpOp.eval, e5, h7, hm, bne_iff_ne]
  by_cases h : d = w1
  · rw [if_pos h, if_neg (by rw [h]; exact fun h => h rfl)]; decide
  · rw [if_neg h, if_pos (ofNat_ne hd hw h)]; decide

theorem cnt_inc (s : MachineState) (hpc : s.pc = hsP 179) : ∃ t, Steps signImage s 1 1 t ∧ t.pc = hsP 180 ∧ t.getReg .x28 = s.getReg .x28 + 1#64 ∧
    RegsPreserved [.x28] s t ∧ ∀ a, t.getMem a = s.getMem a :=
  ⟨_, hs_steps 179 1 g10 (by decide) s hpc (by simp [Result.obligs, g10.res, Oblig.all]), by simp only [Result.toState_pc, g10.res, E.eval]; decide, rfl,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

/-- One round of the count. -/
theorem cnt_step (s : MachineState) (hpc : s.pc = hsP 177) (c d w1 n k : Nat) (hc : c < 22) (hd : d < 2 ^ 64) (hw : w1 < 2 ^ 64) (hn : n + 1 < 100)
    (h5 : s.getReg .x5 = BitVec.ofNat 64 (0x1000 + 8 * c)) (h6 : s.getReg .x6 = BitVec.ofNat 64 (n + 1)) (h7 : s.getReg .x7 = BitVec.ofNat 64 w1)
    (h28 : s.getReg .x28 = BitVec.ofNat 64 k) (hm : s.getMem (BitVec.ofNat 64 (0x1260 + 8 * c)) = BitVec.ofNat 64 d) :
    ∃ t j, j ≤ 6 ∧ Steps signImage s j j t ∧ t.pc = (if n = 0 then hsP 183 else hsP 177) ∧ t.getReg .x5 = BitVec.ofNat 64 (0x1000 + 8 * (c + 1)) ∧
      t.getReg .x6 = BitVec.ofNat 64 n ∧ t.getReg .x28 = BitVec.ofNat 64 (k + if d = w1 then 1 else 0) ∧
      RegsPreserved [.x5, .x6, .x28, .x29] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨t1, s1, p1, r1, m1⟩ := cnt_cmp s hpc c d w1 hc hd hw h5 h7 hm
  by_cases h : d = w1
  · rw [if_pos h] at p1
    obtain ⟨t2, s2, p2, v2, r2, m2⟩ := cnt_inc t1 p1
    obtain ⟨t, s3, p3, v5, v6, r3, m3⟩ := cnt_tail t2 p2 c n hn (by rw [r2 _ (by decide), r1 _ (by decide), h5]) (by rw [r2 _ (by decide), r1 _ (by decide), h6])
    refine ⟨t, 6, le_rfl, (s1.trans s2).trans s3, p3, v5, v6, ?_, ?_, fun a => by rw [m3, m2, m1]⟩
    · rw [r3 _ (by decide), v2, r1 _ (by decide), h28, if_pos h]; exact (BitVec.ofNat_add ..).symm
    · exact (r1.trans r2 (c := [.x5, .x6, .x28, .x29]) (by decide) (by decide)).trans r3 (by decide) (by decide)
  · rw [if_neg h] at p1
    obtain ⟨t, s3, p3, v5, v6, r3, m3⟩ := cnt_tail t1 p1 c n hn (by rw [r1 _ (by decide), h5]) (by rw [r1 _ (by decide), h6])
    exact ⟨t, 5, by decide, s1.trans s3, p3, v5, v6, by rw [r3 _ (by decide), r1 _ (by decide), h28, if_neg h, Nat.add_zero],
      r1.trans r3 (by decide) (by decide), fun a => by rw [m3, m1]⟩

theorem cnt_loop (w1 : Nat) (hw : w1 < 2 ^ 64) (v : List Nat) (hv : v.length ≤ 22) (hd : ∀ d ∈ v, d < 2 ^ 64) : ∀ (n c k : Nat) (s : MachineState), c + (n + 1) = v.length → k ≤ c →
    s.pc = hsP 177 → (∀ c < v.length, s.getMem (BitVec.ofNat 64 (0x1260 + 8 * c)) = BitVec.ofNat 64 (v.getD c 0)) →
    s.getReg .x5 = BitVec.ofNat 64 (0x1000 + 8 * c) → s.getReg .x6 = BitVec.ofNat 64 (n + 1) → s.getReg .x7 = BitVec.ofNat 64 w1 →
    s.getReg .x28 = BitVec.ofNat 64 k →
    ∃ t j, j ≤ 6 * (n + 1) ∧ Steps signImage s j j t ∧ t.pc = hsP 183 ∧ t.getReg .x28 = BitVec.ofNat 64 (k + (v.drop c).count w1) ∧
      RegsPreserved [.x5, .x6, .x28, .x29] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  intro n
  induction n with
  | zero =>
    intro c k s hc hk hpc hm h5 h6 h7 h28
    have hcl : c < v.length := by omega
    obtain ⟨t, j, hj, st, p, v5, v6, v28, r, m⟩ := cnt_step s hpc c _ w1 0 k (by omega) (by rw [← List.getElem_eq_getD (h := hcl)]; exact hd _ (List.getElem_mem _)) hw (by omega) h5 h6 h7 h28 (hm c hcl)
    refine ⟨t, j, hj, st, p, ?_, r, m⟩
    rw [v28, List.drop_eq_getElem_cons hcl, List.drop_eq_nil_of_le (by omega), ← List.getElem_eq_getD (h := hcl)]
    simp [List.count_cons]
  | succ n ih =>
    intro c k s hc hk hpc hm h5 h6 h7 h28
    have hcl : c < v.length := by omega
    obtain ⟨t, j, hj, st, p, v5, v6, v28, r, m⟩ := cnt_step s hpc c _ w1 (n + 1) k (by omega) (by rw [← List.getElem_eq_getD (h := hcl)]; exact hd _ (List.getElem_mem _)) hw (by omega) h5 h6 h7 h28 (hm c hcl)
    obtain ⟨t', j', hj', st', p', w28, r', m'⟩ := ih (c + 1) _ t (by omega) (by split <;> omega) p (fun c h => (m _).trans (hm c h)) v5 v6 ((r _ (by decide)).trans h7) v28
    refine ⟨t', j + j', by omega, st.trans st', p', ?_, r.trans r' (fun _ h => h) (fun _ h => h), fun a => (m' a).trans (m a)⟩
    rw [w28, List.drop_eq_getElem_cons hcl, List.count_cons, ← List.getElem_eq_getD (h := hcl)]
    simp only [beq_iff_eq]; congr 1; omega

/-! ### What the search keeps -/

/-- Layer, frame and metadata row. -/
structure Geo (l : Nat) (sp m : Word) : Prop where
  l4 : l < 4
  m : m.toNat = RODATA_LO + 128 * l
  sp8 : sp.toNat % 8 = 0
  lo : 0x200000 + 272 ≤ sp.toNat
  hi : sp.toNat + 192 ≤ RODATA_LO

def gClob : List Reg := .x18 :: .x26 :: callerClob
def gR (sp : Word) : List (Nat × Nat) := [(0x1000, 0x1008), (0x1040, 0x1060), (0x1260, 0x1310), (sp.toNat - 48, sp.toNat)]

/-- The fixed words of the hash input. -/
def TailAt (s : MachineState) (tree : Nat) (a b : Node) : Prop :=
  s.getMem 0x1008#64 = BitVec.ofNat 64 tree ∧ s.getMem 0x1010#64 = nodeLo0 a ∧ s.getMem 0x1018#64 = nodeLo1 a ∧ s.getMem 0x1020#64 = nodeLo0 b ∧
    s.getMem 0x1028#64 = nodeLo1 b ∧ s.getMem 0x1030#64 = 0#64 ∧ s.getMem 0x1038#64 = 0#64

structure GI (s : MachineState) (l tree lf tgt : Nat) (a b : Node) (sp m : Word) : Prop where
  x2 : s.getReg .x2 = sp
  x8 : s.getReg .x8 = BitVec.ofNat 64 tgt
  x9 : s.getReg .x9 = BitVec.ofNat 64 (wHdr l lf a b)
  x19 : s.getReg .x19 = BitVec.ofNat 64 (htMaxCtr l)
  x20 : s.getReg .x20 = BitVec.ofNat 64 l
  x27 : s.getReg .x27 = m
  lim : s.getMem (sp + 152#64) = BitVec.ofNat 64 (K_HIT_144 * htCarryT l)
  tl : TailAt s tree a b
  dp : DpInMem s (dpA l) (htW l) (htV l)
  mt : MetaAt s m l
  x4 : s.getReg .x4 = 0x1000#64

theorem meta_frame {rs : List (Nat × Nat)} {s t : MachineState} {m : Word} {l : Nat} (hl : l < 4) (hm : m.toNat = RODATA_LO + 128 * l) (h : MetaAt s m l)
    (hf : MemEqOutside rs s t) (hr : ∀ rng ∈ rs, rng.2 ≤ RODATA_LO) : MetaAt t m l := fun i hi => by
  have hR : RODATA_LO = 0xfffa70 := rfl
  rw [hf _ fun rng hrng => Or.inr ((hr rng hrng).trans ?_), h i hi]
  rw [addN (by omega)]; omega

theorem dp_addr {l k x : Nat} (hl : l < 4) (hk : k ≤ 11) (hx : x ≤ htV l) : 0x10000 ≤ dpA l + 8192 * k + 512 + 8 * x ∧ dpA l + 8192 * k + 512 + 8 * x < 0x50000 := by
  have h1 : dpA l = 0x28000 ∨ dpA l = 0x10000 := by unfold dpA; split <;> simp
  have h2 : htV l ≤ 445 := by interval_cases l <;> decide
  omega

theorem dp_frame {rs : List (Nat × Nat)} {s t : MachineState} {l : Nat} (hl : l < 4) (h : DpInMem s (dpA l) (htW l) (htV l))
    (hf : MemEqOutside rs s t) (hr : ∀ rng ∈ rs, rng.2 ≤ 0x10000 ∨ 0x50000 ≤ rng.1) : DpInMem t (dpA l) (htW l) (htV l) := fun k hk x hx => by
  have := dp_addr hl hk hx
  rw [hf _ fun rng hrng => ?_, h k hk x hx]
  rw [bv_ofNat_toNat_of_lt (by omega)]; have := hr rng hrng; omega

theorem GI.frame {s t : MachineState} {l tree lf tgt : Nat} {a b : Node} {sp m : Word} (g : Geo l sp m) (h : GI s l tree lf tgt a b sp m)
    (hr : RegsPreserved gClob s t) (hm : MemEqOutside (gR sp) s t) : GI t l tree lf tgt a b sp m := by
  have := g.lo; have := g.hi
  have hR : RODATA_LO = 0xfffa70 := rfl
  have e : ∀ n : Nat, 0x1008 ≤ n → n < 0x1040 → t.getMem (BitVec.ofNat 64 n) = s.getMem (BitVec.ofNat 64 n) := fun n h1 h2 => hm _ (by
    rw [bv_ofNat_toNat_of_lt (by omega)]; simp only [gR, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)
  refine ⟨(hr _ (by decide)).trans h.x2, (hr _ (by decide)).trans h.x8, (hr _ (by decide)).trans h.x9, (hr _ (by decide)).trans h.x19, (hr _ (by decide)).trans h.x20,
    (hr _ (by decide)).trans h.x27, (hm _ ?_).trans h.lim, ?_, dp_frame g.l4 h.dp hm ?_, meta_frame g.l4 g.m h.mt hm ?_, (hr _ (by decide)).trans h.x4⟩
  · rw [show (152#64 : Word) = BitVec.ofNat 64 152 from rfl, addN (by omega)]; simp only [gR, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h.tl
    exact ⟨(e 0x1008 (by decide) (by decide)).trans h1, (e 0x1010 (by decide) (by decide)).trans h2, (e 0x1018 (by decide) (by decide)).trans h3,
      (e 0x1020 (by decide) (by decide)).trans h4, (e 0x1028 (by decide) (by decide)).trans h5, (e 0x1030 (by decide) (by decide)).trans h6,
      (e 0x1038 (by decide) (by decide)).trans h7⟩
  · simp only [gR, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega
  · simp only [gR, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega

/-! ### One hash call -/

theorem g1_run (s : MachineState) (hpc : s.pc = hsP 144) (h4 : s.getReg .x4 = 0x1000#64) : ∃ t, Steps signImage s 7 7 t ∧ t.pc = hsP 151 ∧ t.getReg .x5 = 0#64 ∧ t.getReg .x10 = 0x1000#64 ∧
    t.getReg .x11 = 64#64 ∧ t.getReg .x12 = 0x1040#64 ∧ RegsPreserved [.x5, .x6, .x10, .x11, .x12] s t ∧
    ∀ a, t.getMem a = if a = 0x1000#64 then s.getReg .x9 ||| s.getReg .x18 <<< 24 else s.getMem a :=
  ⟨_, hs_steps 144 7 g1 (by decide) s hpc (by simp [Result.obligs, g1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, accessValid, rangeValid, MEMORY_BYTES]),
    by simp only [Result.toState_pc, g1.res, E.eval]; decide, rfl, rfl, rfl, by simp only [Result.toState_getReg, g1.res, RegFile.get, E.eval, BinOp.eval, h4]; rfl,
    SymState.regsPreserved rfl s _, fun _ => rfl⟩

theorem g2_run (s : MachineState) (hpc : s.pc = hsP 152) (h12 : s.getReg .x12 = 0x1040#64) (hm8 : (s.getReg .x27).toNat % 8 = 0)
    (hhi : (s.getReg .x27).toNat + 128 ≤ 2 ^ 24) : ∃ t, Steps signImage s 7 7 t ∧ t.pc = SG_PC_divmod_144_nhtx ∧ t.getReg .x1 = hsP 159 ∧
    t.getReg .x10 = s.getMem 0x1040#64 ∧ t.getReg .x11 = s.getMem 0x1048#64 ∧ t.getReg .x12 = s.getMem 0x1050#64 ∧
    t.getReg .x13 = s.getMem (s.getReg .x27 + 72#64) ∧ t.getReg .x14 = s.getMem (s.getReg .x27 + 80#64) ∧ t.getReg .x15 = s.getMem (s.getReg .x27 + 88#64) ∧
    RegsPreserved [.x1, .x10, .x11, .x12, .x13, .x14, .x15] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, hs_steps 152 7 g2 (by decide) s hpc ?_, by simp only [Result.toState_pc, g2.res, E.eval], rfl, ?_, ?_, ?_, rfl, rfl, rfl,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · have a1 := acc8 (k := 72) hm8 (by decide) (by omega)
    have a2 := acc8 (k := 80) hm8 (by decide) (by omega)
    have a3 := acc8 (k := 88) hm8 (by decide) (by omega)
    simp only [Result.obligs, g2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h12]
    simp only [a1, a2, a3, and_true, true_and]
    decide
  all_goals simp only [Result.toState_getReg, g2.res, RegFile.get, E.eval, BinOp.eval, h12] <;> rfl

theorem try_run (s : MachineState) (hpc : s.pc = hsP 144) {l tree lf tgt ctr : Nat} {a b : Node} {sp m : Word} (g : Geo l sp m) (hlf : lf < 1024)
    (h : GI s l tree lf tgt a b sp m) (hc : ctr < 2 ^ 24) (h18 : s.getReg .x18 = BitVec.ofNat 64 ctr) :
    SimRun signImage s (hQuery (wireHWots l tree lf ctr a b)) 41 (fun t ans c => t.pc = hsP 159 ∧ t.getReg .x10 = BitVec.ofNat 64 (hWotsX ans / N_HTX l) ∧
      t.getReg .x11 = BitVec.ofNat 64 (hWotsX ans % N_HTX l) ∧ t.getReg .x12 = BitVec.ofNat 64 (hWotsX ans % N_HTX l / 2 ^ 64) ∧
      RegsPreserved callerClob s t ∧ MemEqOutside (gR sp) s t ∧ Cost c 52 1) := by
  obtain ⟨u, s1, p1, v5, v10, v11, v12, r1, m1⟩ := g1_run s hpc h.x4
  have hf : fetch signImage u = some (.base .ECALL) := by rw [CodeAt.fetch_at codeAt_SG_ht_sign 151 0x00000073#32 rfl u p1, decode_ecall]
  have hva : hashArgumentsValid u = true := hashArgumentsValid_of u _ _ 1 v10 v11 v12 le_rfl (by decide) (by decide) (by decide) (by decide)
  have hq : hashInput u = wireHWots l tree lf ctr a b := by
    unfold wireHWots
    apply hashInput_eq_mkQuery u _ 1 le_rfl _ v10 v11 (by decide) (by decide)
    obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := h.tl
    intro j hj
    rw [m1]
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [if_pos (by decide), h.x9, h18, wHdr_or l lf ctr a b g.l4 hlf hc]; rfl
    all_goals rw [if_neg (by decide)]
    exacts [t1, t2, t3, t4, t5, t6, t7]
  refine srun (m := 33) s1 ?_ (by omega)
  refine ((SimRun.of_hash hf v5 hva hq).then_steps_var (M := 32) ?_)
  rintro _ ans _ ⟨rfl, rfl⟩ _
  have hmm := g.m; have := g.l4
  have hR : RODATA_LO = 0xfffa70 := rfl
  have hw := writeHash_getMem_words u ans
  rw [v12] at hw
  have hwo : MemEqOutside [(0x1040, 0x1060)] u (writeHash u ans) := fun x hx => by
    have hx := hx (0x1040, 0x1060) (List.mem_cons_self ..)
    apply writeHash_getMem_ne <;> rw [v12] <;> rintro rfl <;> revert hx <;> decide
  have mt1 : MetaAt u m l := fun i hi => by
    rw [m1, if_neg, h.mt i hi]
    intro e; have := congrArg BitVec.toNat e; rw [addN (by omega)] at this; simp at this; omega
  have mt2 := metaV g.l4 (meta_frame g.l4 hmm mt1 hwo (by simp [RODATA_LO]))
  have e27 : u.getReg .x27 = m := (r1 _ (by decide)).trans h.x27
  have hzp : (writeHash u ans).pc = hsP 152 := by rw [writeHash_pc, p1]; decide
  have hzr : ∀ r, (writeHash u ans).getReg r = u.getReg r := writeHash_getReg u ans
  generalize writeHash u ans = z at *
  obtain ⟨v, s2, p2, w1, w10, w11, w12, w13, w14, w15, r2, m2⟩ := g2_run z hzp ((hzr _).trans v12) (by rw [hzr, e27]; omega) (by rw [hzr, e27]; omega)
  rw [hzr, e27] at w13 w14 w15
  obtain ⟨t, k, cyc, hk, hcyc, s3, p3, x10, x11, x12, r3, m3⟩ := divmod144_spec codeAt_SG_divmod_144_nhtx v p2 l _ _ _ (w10.trans hw.1) (w11.trans hw.2.1) (w12.trans hw.2.2.1)
    (w13.trans mt2.N0) (w14.trans mt2.N1) (w15.trans mt2.ba)
  rw [← hWotsX_words] at x10 x11 x12
  refine ⟨7 + k, 7 + cyc, t, by omega, s2.trans s3, ?_, x10, ?_, x12, ?_, ?_, ?_⟩
  · rw [p3, w1]; decide
  · rw [x11]; apply BitVec.eq_of_toNat_eq; simp
  · intro r hr
    rw [r3.mono (c₂ := callerClob) (by decide) r hr, r2.mono (c₂ := callerClob) (by decide) r hr, hzr, r1.mono (c₂ := callerClob) (by decide) r hr]
  · intro x hx
    simp only [gR, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hx
    rw [m3, m2, hwo x (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; exact hx.2.1), m1, if_neg]
    rintro rfl; revert hx; simp
  · have : (wireHWots l tree lf ctr a b).blocks = 1 := mkQuery_blocks _ _ _
    simp only [Cost, ExecCost.add, this]; omega

end ShrincsGolfCandidate.S2769.Machine.HtS
