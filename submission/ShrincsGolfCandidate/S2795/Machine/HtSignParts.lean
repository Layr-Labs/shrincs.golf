import ShrincsGolfCandidate.S2795.Machine.HtSignPath
import ShrincsGolfCandidate.S2795.Machine.TreeAll

/-! # Lane S3: one layer of `ht_sign`, parts -/

namespace ShrincsGolfCandidate.S2795.Machine.HtS

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.LeafMathSpecs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-- The frame of `ht_sign`. -/
structure Fr (F : Nat) : Prop where
  f8 : F % 8 = 0
  lo : 0x200110 ≤ F
  hi : F + 192 ≤ RODATA_LO

/-- Inside a layer that started at `s`. -/
structure ST (s t : MachineState) (seed : BitVec 128) (lv3 : List (List Node)) (gd : GoodDigest) (msg : Node × Node) (F l H : Nat) : Prop where
  lr : LR t F l H gd.pos
  env : Env t seed lv3 gd
  fm : FM t F msg
  regs : RegsPreserved allClob s t
  mem : MemEqOutside (wl gd.pos l F) s t

section
variable {seed : BitVec 128} {lv3 : List (List Node)} {gd : GoodDigest} {msg : Node × Node} {F l H : Nat}

/-- `rs` lies inside what the layer may write. -/
def Sub (gd : GoodDigest) (l F : Nat) (rs : List (Nat × Nat)) : Prop := ∀ a : Word, (∀ rng ∈ wl gd.pos l F, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat) → ∀ rng ∈ rs, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat

theorem ST.mono {s t u : MachineState} {rs : List (Nat × Nat)} (hF : Fr F) (hl : l < 4) (h : ST s t seed lv3 gd msg F l H) (hr : RegsPreserved pClob t u) (hm : MemEqOutside rs t u)
    (hs : Sub gd l F rs) (hf : ∀ rng ∈ rs, rng.2 ≤ F + 104 ∨ F + 152 ≤ rng.1) : ST s u seed lv3 gd msg F l H :=
  have hm' : MemEqOutside (wl gd.pos l F) t u := hm.mono hs
  have hR : RODATA_LO = 0xfffb20 := rfl
  ⟨h.lr.keep hr, h.env.frame hm' (wl_free gd.pos hl hF.lo hF.hi), h.fm.frame hm (by have := hF.hi; omega) hf, h.regs.trans hr (fun _ h => h) (by decide), h.mem.trans hm'⟩

theorem ST.eq {s t u : MachineState} (h : ST s t seed lv3 gd msg F l H) (hF : Fr F) (hl : l < 4) (hr : RegsPreserved pClob t u) (hm : ∀ a, u.getMem a = t.getMem a) : ST s u seed lv3 gd msg F l H :=
  h.mono (rs := []) hF hl hr (fun a _ => hm a) (by intro a _; simp) (by simp)

theorem ST.mt {s t : MachineState} (h : ST s t seed lv3 gd msg F l H) (hl : l < 4) : MetaV t (BitVec.ofNat 64 (RODATA_LO + 128 * l)) l := metaV hl (meta_of_ro h.env.ro hl)

/-! ### Start of the layer -/

theorem start_run {s : MachineState} (hF : Fr F) (hl : l < 4) (hpc : s.pc = hsP 21) (h2 : s.getReg .x2 = BitVec.ofNat 64 F) (h20 : s.getReg .x20 = BitVec.ofNat 64 l)
    (henv : Env s seed lv3 gd) (hfm : FM s F msg) :
    ∃ t, Steps signImage s 33 33 t ∧ t.pc = (if l = 3 then hsP 47 else hsP 55) ∧ ST s t seed lv3 gd msg F l 0x100000 ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨hlf, hsh, _⟩ := pos_nums gd.pos hl
  have mv := metaV hl (meta_of_ro henv.ro hl)
  obtain ⟨t1, s1, p1, v1, v10, v11, v21, v22, v27, r1, m1⟩ := b1_run hl hpc h20 mv henv.gd
  obtain ⟨t2, s2, v10', v11', p2, r2, m2⟩ := leafPos_spec codeAt_SG_leaf_pos t1 p1 l _ hl hlf v10 v11
  rw [v1, show hsP 38 &&& ~~~1#64 = hsP 38 by decide] at p2
  have m2' : ∀ a, t2.getMem a = s.getMem a := fun a => (m2 a (by simp)).trans (m1 a)
  have mv2 : MetaV t2 (BitVec.ofNat 64 (RODATA_LO + 128 * l)) l := metaV hl fun i hi => (m2' _).trans (meta_of_ro henv.ro hl i hi)
  obtain ⟨t3, s3, p3, v23, v24, v25, r3, m3⟩ := b2_run hl p2 (by rw [r2 _ (by decide), r1 _ (by decide), h20]) ((r2 _ (by decide)).trans v27) mv2 hsh v10' v11'
  have m : ∀ a, t3.getMem a = s.getMem a := fun a => (m3 a).trans (m2' a)
  refine ⟨t3, (s1.trans s2).trans s3, p3, ⟨⟨?_, ?_, ?_, ?_, v23, v24, v25, ?_⟩, henv.frame (rs := []) (fun a _ => m a) (by simp),
    hfm.frame (rs := []) (fun a _ => m a) (by have := hF.hi; have hR : RODATA_LO = 0xfffb20 := rfl; omega) (by simp), ?_, fun a _ => m a⟩, m⟩
  · rw [r3 _ (by decide), r2 _ (by decide), r1 _ (by decide), h2]
  · rw [r3 _ (by decide), r2 _ (by decide), r1 _ (by decide), h20]
  · rw [r3 _ (by decide), r2 _ (by decide), v21]
  · rw [r3 _ (by decide), r2 _ (by decide), v22]
  · rw [r3 _ (by decide), r2 _ (by decide), v27]
  · exact ((r1.trans r2 (c := allClob) (by decide) (by decide)).trans r3 (fun _ h => h) (by decide))

/-! ### From the sibling leaf to the search -/

theorem node_val {nd : Node} (h : nd.toNat < CARRY_RADIX) : (nodeLo0 nd).toNat + (nodeLo1 nd).toNat * 2 ^ 64 = nd.toNat := by
  simp only [nodeLo0, nodeLo1, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  simp only [CARRY_RADIX, HI_A, LO_A] at h
  omega

theorem wl_pre (hF : Fr F) (hl : l < 4) : Sub gd l F [(0x1360, 0x1378)] ∧ Sub gd l F [(0x10a0 + 16 * l, 0x10a0 + 16 * l + 16)] ∧ Sub gd l F [(0x1000, 0x1040)] ∧ Sub gd l F [(F + 152, F + 160)] ∧
    Sub gd l F (gR (BitVec.ofNat 64 F)) ∧ Sub gd l F [(0x1070 + 8 * l, 0x1070 + 8 * l + 8)] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro a ha <;> (try unfold gR) <;> rw [wl] at ha <;> rngat ha
  · omega
  · omega
  · omega
  · omega
  · have hR : RODATA_LO = 0xfffb20 := rfl
    have := hF.hi
    rw [bv_ofNat_toNat_of_lt (show F < 2 ^ 64 by omega)]
    omega
  · omega

/-- What `ht_sign` writes between the sibling leaf and the search. -/
def preR (l F : Nat) : List (Nat × Nat) := [(0x1360, 0x1378), (0x10a0 + 16 * l, 0x10a0 + 16 * l + 16), (0x1000, 0x1040), (F + 152, F + 160)]

theorem cT_bd (hl : l < 4) : 0 < htCarryT l ∧ htCarryT l < 2 ^ 63 := by interval_cases l <;> decide

theorem prep_run {s t : MachineState} {sib : Node} (hF : Fr F) (hl : l < 4) (h : ST s t seed lv3 gd msg F l H) (hpc : t.pc = hsP 66) (hn : NodeRegs t .x10 .x11 .x12 sib)
    (hr : sib.toNat < CARRY_RADIX) :
    ∃ u k c, k ≤ 690 ∧ c ≤ 696 ∧ Steps signImage t k c u ∧ u.pc = hsP 108 ∧ ST s u seed lv3 gd msg F l H ∧
      GI u l (htTree l gd.pos.nat) (gd.pos.leafAt l) (auth0Strip l sib).2 msg.1 msg.2 (BitVec.ofNat 64 F) (BitVec.ofNat 64 (RODATA_LO + 128 * l)) ∧
      u.getReg .x18 = 0#64 ∧ u.getReg .x26 = 13#64 ∧ NodeAt u ADDR_AUTH0 sib ∧ W2At u (ADDR_CARRY + BitVec.ofNat 64 (16 * (l + 1))) (auth0Strip l sib).1 ∧ MemEqOutside (preR l F) t u := by
  have hR : RODATA_LO = 0xfffb20 := rfl
  have hhi := hF.hi
  have hlo := hF.lo
  obtain ⟨w1, w2, w3, w4, _, _⟩ := wl_pre (gd := gd) hF hl
  have hlf : gd.pos.leafAt l < 1024 := lt_of_lt_of_le (pos_nums gd.pos hl).1 (by interval_cases l <;> decide)
  obtain ⟨cT0, cT1⟩ := cT_bd hl
  obtain ⟨t1, s1, p1, n1, r1, m1⟩ := b6_run hpc hn
  have h1 := h.mono hF hl (r1.mono (by decide)) m1 w1 (by rng; omega)
  obtain ⟨t2, s2, p2, v1, v12, r2, m2⟩ := b6a_run p1 hl h1.lr.x27 (h1.mt hl)
  have h2 := h1.eq hF hl (r2.mono (by decide)) m2
  obtain ⟨t3, k, c, hk, hc, s3, p3, v10, v11, w12, r3, m3⟩ := divmod128_64_spec codeAt_SG_divmod_128_64 t2 p2 (nodeLo0 sib) (nodeLo1 sib) (htCarryT l) cT0 cT1
    (by rw [r2 _ (by decide), r1 _ (by decide), hn.1]) (by rw [r2 _ (by decide), r1 _ (by decide), hn.2.1]) v12
  rw [v1, ret_hsP (by decide)] at p3
  rw [node_val hr] at v10 v11 w12
  have h3 := h2.eq hF hl (r3.mono (by decide)) m3
  obtain ⟨t4, s4, p4, v8, c0, c1, r4, m4⟩ := b7_run p3 hl h3.lr.x20
  have h4 := h3.mono hF hl (r4.mono (by decide)) m4 w2 (by rng; omega)
  obtain ⟨t5, s5, p5, v9, v18, tl, r5, m5⟩ := b7a_run p4 hl hlf hF.f8 (by omega) h4.lr.x2 h4.lr.x20 h4.lr.x21 h4.lr.x22 h4.fm
  have h5 := h4.mono hF hl (r5.mono (by decide)) m5 w3 (by rng; omega)
  obtain ⟨t6, s6, p6, v19, v26, lim, r6, m6⟩ := b7b_run p5 hl hF.f8 (by omega) h5.lr.x2 h5.lr.x27 (h5.mt hl)
  have h6 := h5.mono hF hl (r6.mono (by decide)) m6 w4 (by rng; omega)
  have e16 : ADDR_CARRY + BitVec.ofNat 64 (16 * (l + 1)) = BitVec.ofNat 64 (0x10a0 + 16 * l) := by
    rw [show ADDR_CARRY = BitVec.ofNat 64 0x1090 from rfl, bv_ofNat_add]; congr 1; omega
  refine ⟨t6, _, _, ?_, ?_, ((((s1.trans s2).trans s3).trans s4).trans s5).trans s6, p6, h6, ?_, ?_, v26, ?_, ⟨?_, ?_⟩, ?_⟩
  · omega
  · omega
  · refine ⟨h6.lr.x2, ?_, ?_, v19, h6.lr.x20, h6.lr.x27, ?_, ?_, h6.env.dp l hl, meta_of_ro h6.env.ro hl⟩
    · rw [r6 _ (by decide), r5 _ (by decide), v8, w12]; rfl
    · rw [r6 _ (by decide), v9]
    · rw [show (152#64 : Word) = BitVec.ofNat 64 152 from rfl, bv_ofNat_add]; exact lim
    · obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := tl
      have k : ∀ n : Nat, n < 0x1040 → t6.getMem (BitVec.ofNat 64 n) = t5.getMem (BitVec.ofNat 64 n) := fun n hn => fr m6 (by omega) (by rng; omega)
      exact ⟨(k _ (by decide)).trans q0, (k _ (by decide)).trans q1, (k _ (by decide)).trans q2, (k _ (by decide)).trans q3, (k _ (by decide)).trans q4, (k _ (by decide)).trans q5,
        (k _ (by decide)).trans q6⟩
  · rw [r6 _ (by decide), v18]
  · have e : ADDR_AUTH0 = BitVec.ofNat 64 0x1360 := rfl
    rw [e] at n1 ⊢
    have n3 := node_frame (rs := []) (fun a _ => (m3 a).trans (m2 a)) n1 (by decide) (by simp)
    exact node_frame m6 (node_frame m5 (node_frame m4 n3 (by decide) (by rng; omega)) (by decide) (by rng; omega)) (by decide) (by rng; omega)
  · rw [e16, fr m6 (by omega) (by rng; omega), fr m5 (by omega) (by rng; omega), c0, v10]
    apply BitVec.eq_of_toNat_eq; simp [auth0Strip]
  · rw [e16, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add, fr m6 (by omega) (by rng; omega), fr m5 (by omega) (by rng; omega), c1, v11]; rfl
  · intro a ha
    simp only [preR, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
    rw [m6 a (by rng; omega), m5 a (by rng; omega), m4 a (by rng; omega), m3, m2, m1 a (by rng; omega)]

/-! ### Coefficients -/

def coR (F : Nat) : List (Nat × Nat) := [(0x1000, 0x1040), (0x4000, 0x40a0), (0x4300, 0x4428), (F - 80, F)]

theorem coef_run {s t : MachineState} {i : Nat} (hi : i < 1000) (hF : Fr F) (hl : l < 4) (h : ST s t seed lv3 gd msg F l H) (hpc : t.pc = SG_PC_hs_coefs) (h1 : t.getReg .x1 = hsP i) :
    SimRun signImage t (coefsM seed l (htTree l gd.pos.nat) (gd.pos.leafAt l / 4)) 32007 (fun u cs c =>
      u.pc = hsP i ∧ ST s u seed lv3 gd msg F l H ∧ RegsPreserved callerClob t u ∧ MemEqOutside (coR F) t u ∧ CoefAt u ADDR_COEF_B cs ∧ Cost c 32007 5) := by
  have hR : RODATA_LO = 0xfffb20 := rfl
  have hhi := hF.hi
  have hlo := hF.lo
  have hf8 := hF.f8
  have hlfN := (pos_nums gd.pos hl).1
  have hlf : gd.pos.leafAt l < 1024 := lt_of_lt_of_le hlfN (by interval_cases l <;> decide)
  obtain ⟨t1, s1, p1, v10, v11, v12, v13, v14, r1, m1⟩ := b8_run hpc hl hlf h.lr.x20 h.lr.x21 h.lr.x22 h.lr.x27 (h.mt hl)
  have g1 := h.eq hF hl (r1.mono (by decide)) m1
  have x2 : (t1.getReg .x2).toNat = F := by rw [g1.lr.x2, bv_ofNat_toNat_of_lt (by omega)]
  refine srun s1 ((coefs_spec fieldAt_SG t1 p1 seed l _ _ ADDR_COEF_B hl (by unfold nGrps; omega) (Or.inr rfl) (by unfold StackOK MEMORY_BYTES; rw [x2]; omega) g1.env.seed
    v10 v11 v12 v13 v14).conseq le_rfl ?_) (by omega)
  rintro u cs c ⟨⟨pu, ru, mu⟩, hcs, _, hc⟩ _
  rw [r1 _ (by decide), h1, ret_hsP hi] at pu
  have mu' : MemEqOutside (coR F) t1 u := mu.mono fun a ha => by
    simp only [coR, stk, x2, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha ⊢
    have : ADDR_COEF_B.toNat = 0x4300 := rfl
    omega
  refine ⟨pu, g1.mono hF hl (ru.mono (by decide)) mu' ?_ (by unfold coR; rng; omega), r1.trans ru (by decide) (fun _ h => h), fun a ha => (mu' a ha).trans (m1 a), hcs, cost_mono (cost_pre hc) (by omega) le_rfl⟩
  intro a ha; unfold coR; rw [wl] at ha; rngat ha; omega

end
end ShrincsGolfCandidate.S2795.Machine.HtS
