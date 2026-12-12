import ShrincsGolfCandidate.Match.Machine.HtSignTreeR

/-!
# Top-down `CODE_ht_sign` completion (`HtSignTop3.lean`)

Proves:
- `a3_strip_run` (`hsP 39..55`): load `a3` from `ADDR_L3_HEAP_2757`, strip carry, build `UB` for `T2`
- `signTop_open_run` (`hsP 304..336`): `reopen3` + `hs_path` on `ADDR_L3_HEAP_2757` -> `signTopM`
- `openLayer2_run` (`hsP 336..391`): saved-flag dispatch (`extMids2` vs `reopen2`) -> `openLayerM 2`
- `openLayer1_run` (`hsP 391..446`): saved-flag dispatch (`extMids1` vs `reopen1`) -> `openLayerM 1`
- `openLayer0_epi_run` (`hsP 446..476`): `extMids0` + zero `ADDR_CTRS` + `x10 := -1` -> `openLayerM 0`
- `hs_ret_run` (`hsP 476..478`): `addi x5, x2, 256; j SG_PC_restore` via `sgRestore0_spec`
- `htSign_spec`: full top-down `CODE_ht_sign` specification simulating `htAttemptS` (and `signAttemptS`)
  with RAM caches `RamCache2` / `RamCache1` and `RegsPreserved callerClob`.
-/

namespace ShrincsGolfCandidate.S2769.Machine.HtS

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.TreeT
open ShrincsGolfCandidate.S2769.Machine.SgLeaf

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Ideal attempt decomposition and cycle/block budgets -/

/-- The work of `CODE_ht_sign`, returning either `(failLayer, tc2?, tc1?)` or `(ftsOut, [o0, o1, o2, o3])`. -/
def htAttemptS (U : WordFn) (seed : BitVec 128) (t3 : Scheme.Top) (c2 c1 : Option TreeCache) (gd : GoodDigest) :
    OracleComp HashSpec ((Nat × Option TreeCache × Option TreeCache) ⊕ (FtsOut × List LayerOut)) := do
  let a3 := (authPath 3 (gd.pos.leafAt 3) t3.pair).1.getD 0 0
  match ← getTreeS U seed gd.pos 2 a3 c2 with
  | .inl c => pure (.inl (c, none, none))
  | .inr t2 => do
    let tc2 : TreeCache := ⟨t2.pair, t2.dsUp⟩
    let a2 := (authPath 2 (gd.pos.leafAt 2) t2.pair).1.getD 0 0
    match ← getTreeS U seed gd.pos 1 a2 c1 with
    | .inl c => pure (.inl (c, some tc2, none))
    | .inr t1 => do
      let tc1 : TreeCache := ⟨t1.pair, t1.dsUp⟩
      let a1 := (authPath 1 (gd.pos.leafAt 1) t1.pair).1.getD 0 0
      match ← signTreeS U seed gd.pos 0 a1 with
      | .inl c => pure (.inl (c, some tc2, some tc1))
      | .inr t0 => do
        let a0 := (authPath 0 (gd.pos.leafAt 0) t0.pair).1.getD 0 0
        match ← ftsOfferU U seed gd a0 with
        | none => pure (.inl (0, some tc2, some tc1))
        | some (f, d0) => do
          let o3 ← signTopM seed t3 gd.pos t2.dsUp
          let o2 ← openLayerM seed gd.pos 2 t2 t1.dsUp
          let o1 ← openLayerM seed gd.pos 1 t1 t0.dsUp
          let o0 ← openLayerM seed gd.pos 0 t0 d0
          pure (.inr (f, [o0, o1, o2, o3]))

theorem signAttemptS_eq_htAttemptS (S : SearchFn) (U : WordFn) (seed : BitVec 128) (t3 : Scheme.Top)
    (c2 c1 : Option TreeCache) (r : RVal) (gd : GoodDigest) :
    signAttemptS S U seed t3 c2 c1 r gd =
      htAttemptS U seed t3 c2 c1 gd >>= fun res =>
        match res with
        | .inl x => pure (.inl x)
        | .inr (f, os) => pure (.inr (encodeSig (mkSig r gd.pos f fun l => os.getD l (os.getD 3 ⟨0, 0, [], [], (0, 0)⟩)))) := by
  unfold signAttemptS htAttemptS
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun r2 => ?_
  cases r2 with
  | inl c => simp only [pure_bind]
  | inr t2 =>
    simp only [bind_assoc, pure_bind]
    refine bind_congr fun r1 => ?_
    cases r1 with
    | inl c => simp only [pure_bind]
    | inr t1 =>
      simp only [bind_assoc, pure_bind]
      refine bind_congr fun r0 => ?_
      cases r0 with
      | inl c => simp only [pure_bind]
      | inr t0 =>
        simp only [bind_assoc, pure_bind]
        refine bind_congr fun rf => ?_
        cases rf with
        | none => simp only [pure_bind]
        | some fd =>
          rcases fd with ⟨f, d0⟩
          simp only [bind_assoc, pure_bind]
          refine bind_congr fun o3 => bind_congr fun o2 => bind_congr fun o1 => bind_congr fun o0 => rfl

/-- Exact own-cycle and block ceilings for one top-down `S = 2,757 B` attempt. -/
def ATT_OWN_2757 : Nat := 432500000
def ATT_CYC_2757 : Nat := ATT_OWN_2757 + msCyc 0 + msCyc 1 + msCyc 2 + 90000000 + msCyc 4 + PC * mTop 4
def ATT_BL_2757 : Nat := 7720000

theorem att_own_ok : trCyc 2 + PC * mTop 2 + trCyc 1 + PC * mTop 1 + trCyc 0 + PC * mTop 0 + 380000 ≤ ATT_OWN_2757 := by decide
theorem att_bl_ok : trBl 2 + mTop 2 + trBl 1 + mTop 1 + trBl 0 + mTop 0 + BG_BL + 5000 ≤ ATT_BL_2757 := by decide +kernel

private theorem nat_step_le {t2 c2 p2 b2 m2 t1 c1 p1 b1 m1 t0 c0 p0 b0 m0 c4 p4 bg ao ac ab k0 k1 : Nat}
    (hk0 : k0 ≤ 250) (hk1 : k1 ≤ 1010)
    (h1 : t2 + p2 + t1 + p1 + t0 + p0 + 380000 ≤ ao)
    (h2 : b2 + m2 + b1 + m1 + b0 + m0 + bg + 5000 ≤ ab)
    (h3 : ac = ao + c0 + c1 + c2 + 90000000 + c4 + p4) :
    k0 + k1 + ((t2 + c2 + p2 + b2 + m2 + 40000) +
      ((t1 + c1 + p1 + b1 + m1 + 65000) +
       ((t0 + c0 + p0 + b0 + m0 + 5000) +
        ((90000000 + c4 + p4 + bg + 300) + 230500)))) ≤ ac + ab := by linarith

private theorem nat_cyc_ok {t2 c2 p2 t1 c1 p1 t0 c0 p0 c4 p4 ao ac k0 c1s : Nat}
    (hk0 : k0 ≤ 250) (hc1 : c1s ≤ 1010)
    (h1 : t2 + p2 + t1 + p1 + t0 + p0 + 380000 ≤ ao)
    (h3 : ac = ao + c0 + c1 + c2 + 90000000 + c4 + p4) :
    (k0 + c1s) + ((t2 + c2 + p2 + 40000) +
      ((t1 + c1 + p1 + 65000) +
       ((t0 + c0 + p0 + 5000) +
        ((90000000 + c4 + p4 + 300) + (250000 + 17))))) ≤ ac := by linarith

private theorem nat_bl_sum {b2 m2 b1 m1 b0 m0 bg ab : Nat}
    (h2 : b2 + m2 + b1 + m1 + b0 + m0 + bg + 5000 ≤ ab) :
    (b2 + m2 + 1) + ((b1 + m1 + 1) + ((b0 + m0 + 1) + ((bg + 1) + (3500 + 0)))) ≤ ab := by omega

private theorem att_step_le {k0 k1 : Nat} (hk0 : k0 ≤ 250) (hk1 : k1 ≤ 1010) :
    k0 + k1 + ((trCyc 2 + msCyc 2 + PC * mTop 2 + trBl 2 + mTop 2 + 40000) +
      ((trCyc 1 + msCyc 1 + PC * mTop 1 + trBl 1 + mTop 1 + 65000) +
       ((trCyc 0 + msCyc 0 + PC * mTop 0 + trBl 0 + mTop 0 + 5000) +
        ((90000000 + msCyc 4 + PC * mTop 4 + BG_BL + 300) + 230500)))) ≤ ATT_CYC_2757 + ATT_BL_2757 :=
  nat_step_le (t2 := trCyc 2) (c2 := msCyc 2) (p2 := PC * mTop 2) (b2 := trBl 2) (m2 := mTop 2)
    (t1 := trCyc 1) (c1 := msCyc 1) (p1 := PC * mTop 1) (b1 := trBl 1) (m1 := mTop 1)
    (t0 := trCyc 0) (c0 := msCyc 0) (p0 := PC * mTop 0) (b0 := trBl 0) (m0 := mTop 0)
    (c4 := msCyc 4) (p4 := PC * mTop 4) (bg := BG_BL) (ao := ATT_OWN_2757) (ac := ATT_CYC_2757) (ab := ATT_BL_2757)
    hk0 hk1 att_own_ok att_bl_ok rfl

private theorem att_cyc_ok {k0 c1s : Nat} (hk0 : k0 ≤ 250) (hc1 : c1s ≤ 1010) :
    (k0 + c1s) + ((trCyc 2 + msCyc 2 + PC * mTop 2 + 40000) +
      ((trCyc 1 + msCyc 1 + PC * mTop 1 + 65000) +
       ((trCyc 0 + msCyc 0 + PC * mTop 0 + 5000) +
        ((90000000 + msCyc 4 + PC * mTop 4 + 300) + (250000 + 17))))) ≤ ATT_CYC_2757 :=
  nat_cyc_ok (t2 := trCyc 2) (c2 := msCyc 2) (p2 := PC * mTop 2)
    (t1 := trCyc 1) (c1 := msCyc 1) (p1 := PC * mTop 1)
    (t0 := trCyc 0) (c0 := msCyc 0) (p0 := PC * mTop 0)
    (c4 := msCyc 4) (p4 := PC * mTop 4) (ao := ATT_OWN_2757) (ac := ATT_CYC_2757)
    hk0 hc1 att_own_ok rfl

private theorem nat_le_4 {x a b c d e : Nat} : x + (a + 17) ≤ x + (a + (b + (c + (d + (e + 17))))) := by omega
private theorem nat_le_3 {x a b c d e : Nat} : x + (a + (b + 17)) ≤ x + (a + (b + (c + (d + (e + 17))))) := by omega
private theorem nat_le_2 {x a b c d e : Nat} : x + (a + (b + (c + 17))) ≤ x + (a + (b + (c + (d + (e + 17))))) := by omega
private theorem nat_le_1 {x a b c d e : Nat} : x + (a + (b + (c + (d + 17)))) ≤ x + (a + (b + (c + (d + (e + 17))))) := by omega

private theorem att_cyc_2 {k0 c1s : Nat} (hk0 : k0 ≤ 250) (hc1 : c1s ≤ 1010) :
    (k0 + c1s) + ((trCyc 2 + msCyc 2 + PC * mTop 2 + 40000) + 17) ≤ ATT_CYC_2757 :=
  le_trans nat_le_4 (att_cyc_ok hk0 hc1)

private theorem att_cyc_1 {k0 c1s : Nat} (hk0 : k0 ≤ 250) (hc1 : c1s ≤ 1010) :
    (k0 + c1s) + ((trCyc 2 + msCyc 2 + PC * mTop 2 + 40000) + ((trCyc 1 + msCyc 1 + PC * mTop 1 + 65000) + 17)) ≤ ATT_CYC_2757 :=
  le_trans nat_le_3 (att_cyc_ok hk0 hc1)

private theorem att_cyc_0 {k0 c1s : Nat} (hk0 : k0 ≤ 250) (hc1 : c1s ≤ 1010) :
    (k0 + c1s) + ((trCyc 2 + msCyc 2 + PC * mTop 2 + 40000) +
      ((trCyc 1 + msCyc 1 + PC * mTop 1 + 65000) + ((trCyc 0 + msCyc 0 + PC * mTop 0 + 5000) + 17))) ≤ ATT_CYC_2757 :=
  le_trans nat_le_2 (att_cyc_ok hk0 hc1)

private theorem att_cyc_f {k0 c1s : Nat} (hk0 : k0 ≤ 250) (hc1 : c1s ≤ 1010) :
    (k0 + c1s) + ((trCyc 2 + msCyc 2 + PC * mTop 2 + 40000) +
      ((trCyc 1 + msCyc 1 + PC * mTop 1 + 65000) +
       ((trCyc 0 + msCyc 0 + PC * mTop 0 + 5000) + ((90000000 + msCyc 4 + PC * mTop 4 + 300) + 17)))) ≤ ATT_CYC_2757 :=
  le_trans nat_le_1 (att_cyc_ok hk0 hc1)

private theorem att_bl_sum :
    (trBl 2 + mTop 2 + 1) + ((trBl 1 + mTop 1 + 1) + ((trBl 0 + mTop 0 + 1) + ((BG_BL + 1) + (3500 + 0)))) ≤ ATT_BL_2757 :=
  nat_bl_sum att_bl_ok

private theorem nat_b4 {a b c d e : Nat} : a + 0 ≤ a + (b + (c + (d + (e + 0)))) := by omega
private theorem nat_b3 {a b c d e : Nat} : a + (b + 0) ≤ a + (b + (c + (d + (e + 0)))) := by omega
private theorem nat_b2 {a b c d e : Nat} : a + (b + (c + 0)) ≤ a + (b + (c + (d + (e + 0)))) := by omega
private theorem nat_b1 {a b c d e : Nat} : a + (b + (c + (d + 0))) ≤ a + (b + (c + (d + (e + 0)))) := by omega

private theorem att_bl_2 : (trBl 2 + mTop 2 + 1) + 0 ≤ ATT_BL_2757 := le_trans nat_b4 att_bl_sum
private theorem att_bl_1 : (trBl 2 + mTop 2 + 1) + ((trBl 1 + mTop 1 + 1) + 0) ≤ ATT_BL_2757 := le_trans nat_b3 att_bl_sum
private theorem att_bl_0 : (trBl 2 + mTop 2 + 1) + ((trBl 1 + mTop 1 + 1) + ((trBl 0 + mTop 0 + 1) + 0)) ≤ ATT_BL_2757 := le_trans nat_b2 att_bl_sum
private theorem att_bl_f : (trBl 2 + mTop 2 + 1) + ((trBl 1 + mTop 1 + 1) + ((trBl 0 + mTop 0 + 1) + ((BG_BL + 1) + 0))) ≤ ATT_BL_2757 := le_trans nat_b1 att_bl_sum

theorem htTree3_zero (p : HTPos) : htTree 3 p.nat = 0 := by
  have h0 : p.lf0.val < 512 := p.lf0.isLt
  have h1 : p.lf1.val < 1024 := lt_of_lt_of_le p.lf1.isLt (by decide)
  have h2 : p.lf2.val < 512 := p.lf2.isLt
  have h3 : p.lf3.val < 512 := lt_of_lt_of_le p.lf3.isLt (by decide)
  refine Nat.div_eq_of_lt ?_
  show p.lf0.val + p.lf1.val * 2 ^ 9 + p.lf2.val * 2 ^ 19 + p.lf3.val * 2 ^ 28 < 2 ^ 37
  omega

/-! ### Stage 0b: `a3_strip_run` (`hsP 39..55`) -/

shrincs_block a3Ld := symRun {} (hsC 39 7) (hsP 39) 60

theorem a3_strip_run {s : MachineState} {F : Nat} {seed : BitVec 128} {t3 : Scheme.Top} {gd : GoodDigest}
    (hF8 : F % 8 = 0) (hFlo : 0xfa0000 ≤ F) (hFhi : F + 256 ≤ RO_R0)
    (hpc : s.pc = hsP 39) (hl : HsLocals F s gd.pos) (henv : Env s seed t3 gd) :
    let a3 := (authPath 3 (gd.pos.leafAt 3) t3.pair).1.getD 0 0
    ∃ t k cyc, k ≤ 1010 ∧ cyc ≤ 1010 ∧ Steps signImage s k cyc t ∧ t.pc = hsP 55 ∧
      W2At t (ADDR_CARRY + BitVec.ofNat 64 (16 * 4)) (auth0Strip 3 a3).1 ∧
      UBAt t 2 (htTree 3 gd.pos.nat) (gd.pos.leafAt 3) (auth0Strip 3 a3).2 (BitVec.ofNat 64 (RODATA_LO + 128 * 3)) ∧
      RegsPreserved hsClob s t ∧
      MemEqOutside [(0x10d0, 0x10e0), (ADDR_UB, ADDR_UB + 0xb8)] s t := by
  have hRO : RO_R0 = 0xffe4f0 := rfl
  have hFms : MS_TAB_END ≤ F := by unfold MS_TAB_END; omega
  have hlf3 : gd.pos.leafAt 3 < htN 3 := (pos_nums gd.pos (l := 3) (by decide)).1
  have hL3H : ADDR_L3_HEAP_2757.toNat = 0x40000 := rfl
  obtain ⟨_, _, _, hlfN3, _, _⟩ := route_ok 3 (by decide) (gd.pos.leafAt 3) hlf3
  have hx1 : lfN 3 (gd.pos.leafAt 3) ^^^ 1 < 2048 := xor1_lt (k := 11) hlfN3 (by decide)
  obtain ⟨_, _, ha3_mk, _, _, ha3_nd, _, _⟩ := path_of_pair (H := ADDR_L3_HEAP_2757.toNat) (by decide) hlf3 henv.top.pair
  have hsh5 : BitVec.ofNat 64 (lfN 3 (gd.pos.leafAt 3) ^^^ 1) <<< 5 = BitVec.ofNat 64 ((lfN 3 (gd.pos.leafAt 3) ^^^ 1) * 2 ^ 5) :=
    shlN (by decide) (by omega)
  have hmul32 : (lfN 3 (gd.pos.leafAt 3) ^^^ 1) * 2 ^ 5 = 32 * (lfN 3 (gd.pos.leafAt 3) ^^^ 1) := by omega
  have hsh32 : BitVec.ofNat 64 (lfN 3 (gd.pos.leafAt 3) ^^^ 1) <<< 5 = BitVec.ofNat 64 (32 * (lfN 3 (gd.pos.leafAt 3) ^^^ 1)) := by
    rw [hsh5, hmul32]
  have hhi3 := hl.heapIdx 3 (by decide)
  have hx1_bv := xor1N (n := lfN 3 (gd.pos.leafAt 3)) (by omega)
  have s0 := hs_steps 39 7 a3Ld (by decide) s hpc (by
    ev [a3Ld.res, hl.r2, hhi3, hx1_bv, sh5, hsh32]
    exact ⟨accN0 (by omega) (by omega), accN0 (by omega) (by omega), accN0 (by omega) (by omega)⟩)
  set u0 := a3Ld.res.toState s
  have p0 : u0.pc = hsP 46 := by dsimp only [u0]; ev [a3Ld.res]
  have r0 : RegsPreserved [.x5, .x6, .x10, .x11] s u0 := SymState.regsPreserved rfl s _
  have m0 : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have hl0 : HsLocals F u0 gd.pos := hl.frame (by omega) (r0 .x2 (by decide)) (r0 .x3 (by decide)) (r0 .x4 (by decide)) (rs := []) (fun a _ => m0 a) (by simp)
  have env0 : Env u0 seed t3 gd := henv.frame (rs := []) (fun a _ => m0 a) (by simp)
  have hadd0 : BitVec.ofNat 64 (32 * (lfN 3 (gd.pos.leafAt 3) ^^^ 1)) + 0x40000#64 =
      BitVec.ofNat 64 (0x40000 + 32 * (lfN 3 (gd.pos.leafAt 3) ^^^ 1)) := by
    rw [BitVec.add_comm]; exact bv_ofNat_add 0x40000 _
  have hadd8 : BitVec.ofNat 64 (32 * (lfN 3 (gd.pos.leafAt 3) ^^^ 1)) + 0x40008#64 =
      BitVec.ofNat 64 (0x40000 + 32 * (lfN 3 (gd.pos.leafAt 3) ^^^ 1)) + 8#64 := by
    rw [← hadd0, BitVec.add_assoc]; rfl
  have u0_10 : u0.getReg .x10 = nodeLo0 ((authPath 3 (gd.pos.leafAt 3) t3.pair).1.getD 0 0) := by
    rw [hL3H] at ha3_nd
    dsimp only [u0]; rw [Result.toState_getReg]
    dsimp only [a3Ld.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
    rw [hl.r2, bv_ofNat_add, hhi3, hx1_bv, sh5, hsh32, hadd0]
    exact ha3_nd.1
  have u0_11 : u0.getReg .x11 = nodeLo1 ((authPath 3 (gd.pos.leafAt 3) t3.pair).1.getD 0 0) := by
    rw [hL3H] at ha3_nd
    dsimp only [u0]; rw [Result.toState_getReg]
    dsimp only [a3Ld.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
    rw [hl.r2, bv_ofNat_add, hhi3, hx1_bv, sh5, hsh32, hadd8]
    exact ha3_nd.2.1
  obtain ⟨t, kt, ct, hkt, hct, st, pt, hw2, hub, rt, mt⟩ := stripUb3 hF8 hFms hFhi p0 hl0 env0 u0_10 u0_11 ha3_mk
  exact ⟨t, 7 + kt, 7 + ct, by omega, by omega, s0.trans st, pt, hw2, hub,
    r0.trans (c := hsClob) rt (by decide) (by decide), fun a ha => (mt a ha).trans (m0 a)⟩

/-! ### Stage 5a: `signTop_open_run` (`hsP 304..336`, `signTopM`) -/

shrincs_block t3PathPre := symRun {} (hsC 331 4) (hsP 331) 60

theorem signTop_open_run {s : MachineState} {F : Nat} {ds3 : List Nat} {seed : BitVec 128} {t3 : Scheme.Top} {gd : GoodDigest}
    (hF8 : F % 8 = 0) (hFlo : 0xfa0000 ≤ F) (hFhi : F + 256 ≤ RO_R0)
    (hpc : s.pc = hsP 304) (hl : HsLocals F s gd.pos) (henv : Env s seed t3 gd)
    (hds : DsAt s ADDR_DS3 ds3 (htL 3)) (hdsb : ∀ j, ds3.getD j 0 < htW 3) :
    SimRun signImage s (signTopM seed t3 gd.pos ds3) 76500 (fun t o3 cst =>
      t.pc = hsP 336 ∧
      o3.ctr = 0 ∧
      o3.path = (authPath 3 (gd.pos.leafAt 3) t3.pair).1 ∧
      NonceAt t 3 o3.nonce ∧
      (∀ c < htL 3, NodeAt t (BitVec.ofNat 64 (slotA (1 + htChainOff 3 + c))) (o3.chains.getD c 0)) ∧
      (∀ j < nP gd.pos 3, NodeAt t (BitVec.ofNat 64 (mnodeA (laySlot gd.pos 3 + j))) (o3.path.getD (j + 1) 0)) ∧
      RegsPreserved hsClob s t ∧
      MemEqOutside [(0x1000, 0x1060), (0x1260, 0x1310), (0x1600, 0x1780), (0x1a38, 0x1a40),
        (slotA (1 + htChainOff 3), slotA (1 + htChainOff 3) + 32 * htL 3),
        (mnodeA (laySlot gd.pos 3), mnodeA (laySlot gd.pos 3) + 32 * nP gd.pos 3),
        (0x3600, 0x38d0), (0x4000, 0x40a0), (0x4100, 0x4228), (F - 160, F)] s t ∧
      Cost cst 83000 1000) := by
  have hRO : RO_R0 = 0xffe4f0 := rfl
  have hFms : MS_TAB_END ≤ F := by unfold MS_TAB_END; omega
  have hL3 : htL 3 = 22 := rfl
  have hW3 : htW 3 = 43 := rfl
  have hCO3 : htChainOff 3 = 110 := rfl
  have hlf3 : gd.pos.leafAt 3 < htN 3 := (pos_nums gd.pos (l := 3) (by decide)).1
  obtain ⟨_, _, _, _, hpe3, _, hnp9, _, _, _⟩ := pos_nums gd.pos (l := 3) (by decide)
  have hmn3 : 0x30a0 ≤ mnodeA (laySlot gd.pos 3) ∧ mnodeA (laySlot gd.pos 3) + 32 * nP gd.pos 3 ≤ 0x3540 := by
    unfold mnodeA pEnd at *; omega
  have hrun := reopen3 hF8 hFms hFhi hpc hl henv hds hdsb
  rw [htTree3_zero] at hrun
  unfold signTopM
  rw [← bind_assoc]
  refine (SimRun.bind_flat (m₂ := 500) hrun fun u0 chains k0 ⟨p0, hch0, r0, m0, hk0⟩ _ => ?_).conseq (by decide) (fun _ _ _ h _ => h)
  have hl0 : HsLocals F u0 gd.pos := hl.frame (by omega) (r0 .x2 (by decide)) (r0 .x3 (by decide)) (r0 .x4 (by decide))
    m0 (by unfold slotA; rw [hL3, hCO3]; rng <;> omega)
  have env0 : Env u0 seed t3 gd := henv.frame m0 (by unfold Free slotA; rw [hL3, hCO3]; rng <;> omega)
  have s1 := hs_steps 331 4 t3PathPre (by decide) u0 p0 (by
    ev [t3PathPre.res, hl0.r2]; exact ⟨accN0 (by omega) (by omega), accN0 (by omega) (by omega)⟩)
  set u1 := t3PathPre.res.toState u0
  have p1 : u1.pc = hsP 335 := by dsimp only [u1]; ev [t3PathPre.res]
  have r1 : RegsPreserved [.x10, .x11, .x12, .x13] u0 u1 := SymState.regsPreserved rfl u0 _
  have m1 : ∀ a, u1.getMem a = u0.getMem a := SymState.memEq_of_nil rfl u0 _
  obtain ⟨u2, s2, p2, ra2, r2, m2⟩ := call_step
    (mk_hs_call (idx := 335) (w := 0x23c000ef#32) (tgt := SG_PC_hs_path) (by decide +kernel) (by decide +kernel) rfl (by decide)) u1 p1
  have m02 : ∀ a, u2.getMem a = u0.getMem a := fun a => (m2 a).trans (m1 a)
  obtain ⟨_, _, _, hmerD, olenDrop, ha0, hsib, hnon⟩ := path_of_pair (H := ADDR_L3_HEAP_2757.toNat) (by decide) hlf3
    (pair_frame (by decide) (by simp [ADDR_L3_HEAP_2757, htHeight]) env0.top.pair (rs := []) (fun a _ => m02 a) (by simp))
  obtain ⟨_, _, _, hlfN3, hdiv3, _⟩ := route_ok 3 (by decide) (gd.pos.leafAt 3) hlf3
  have hN3 : lfN 3 (gd.pos.leafAt 3) / 2 ^ (nP gd.pos 3 + 1) = 1 := by
    have : nP gd.pos 3 + 1 = pathLen 3 (gd.pos.leafAt 3) := by unfold nP; omega
    rwa [this]
  obtain ⟨u3, s3, p3, _, _, hnon3, hnd3, r3, m3⟩ := pathHT_run
    (l := 3) (H := ADDR_L3_HEAP_2757.toNat) (D := mnodeA (laySlot gd.pos 3)) (e := lfN 3 (gd.pos.leafAt 3))
    (N := nP gd.pos 3) (a0 := (authPath 3 (gd.pos.leafAt 3) t3.pair).1.getD 0 0)
    (hiSibs := (authPath 3 (gd.pos.leafAt 3) t3.pair).1.drop 1) (v := BitVec.ofNat 64 (authPath 3 (gd.pos.leafAt 3) t3.pair).2)
    (by decide) (by decide) (by decide) (by decide) (by unfold mnodeA; omega) (by unfold mnodeA; omega)
    (by omega) hlfN3 hN3 hmerD olenDrop p2
    (by rw [r2 .x10 (by decide)]; dsimp only [u1]; ev [t3PathPre.res])
    (by rw [r2 .x11 (by decide)]; dsimp only [u1]; ev [t3PathPre.res]; decide)
    (by rw [r2 .x12 (by decide)]; dsimp only [u1]; ev [t3PathPre.res, hl0.r2]; exact hl0.heapIdx 3 (by decide))
    (by rw [r2 .x13 (by decide)]; dsimp only [u1]; ev [t3PathPre.res, hl0.r2]; exact hl0.slotBase 3 (by decide))
    hnon ha0 hsib
  have p3' : u3.pc = hsP 336 := by rw [p3, ra2]; decide
  refine sdone ((s1.trans s2).trans s3) ⟨p3', rfl, rfl, ?_, fun c hc => ?_, fun j hj => ?_, ?_, fun a ha => ?_, ?_⟩
    (by simp only [t3PathPre.res]; omega)
  · unfold NonceAt
    rw [show ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (4 + 3)) = BitVec.ofNat 64 (0x1a20 + 8 * 3) from rfl]
    exact hnon3
  · exact node_frame m3 (node_frame (rs := []) (fun a _ => m02 a) (hch0 c hc) (by unfold slotA; rw [hCO3]; omega) (by simp))
      (by unfold slotA; rw [hCO3]; omega) (by unfold slotA; rw [hCO3]; rng <;> omega)
  · have hmn : mnodeA (laySlot gd.pos 3 + j) = mnodeA (laySlot gd.pos 3) + 32 * j := by unfold mnodeA; omega
    have hnd := hnd3 j hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_drop, show 1 + j = j + 1 from by omega, ← List.getD_eq_getElem?_getD, ← hmn] at hnd
    exact hnd
  · exact ((r0.trans (c := hsClob) r1 (by decide) (by decide)).trans (c := hsClob) r2 (fun _ h => h) (by decide)).trans r3 (fun _ h => h) (by decide)
  · rngat ha
    rw [m3 a (by rng <;> omega), m02, m0 a (by rng <;> omega)]
  · exact cost_mono (cost_add hk0 (show Cost ⟨4 + 1 + (19 + 12 * nP gd.pos 3), 4 + 1 + (19 + 12 * nP gd.pos 3), 0, 0⟩ (4 + 1 + (19 + 12 * nP gd.pos 3)) 0 from ⟨by simp, by simp⟩))
      (by omega) (by rw [hL3, hW3]; omega)

/-! ### Stage 5b: `openLayer2_run` (`hsP 336..391`, `openLayerM 2`) -/

shrincs_block op2Chk := symRun {} (hsC 336 2) (hsP 336) 60
shrincs_block op2Jmp := symRun {} (hsC 363 1) (hsP 363) 60

theorem openLayer2_run {s : MachineState} {F : Nat} {t2 : TreeSignOut} {ds2 : List Nat} {seed : BitVec 128} {t3 : Scheme.Top} {gd : GoodDigest}
    (hF8 : F % 8 = 0) (hFlo : 0xfa0000 ≤ F) (hFhi : F + 256 ≤ RO_R0)
    (hpc : s.pc = hsP 336) (hl : HsLocals F s gd.pos) (henv : Env s seed t3 gd)
    (hds : DsAt s ADDR_DS2 ds2 (htL 2)) (hdsb : ∀ j, ds2.getD j 0 < htW 2)
    (hsv : match t2.saved with
      | none => s.getMem (BitVec.ofNat 64 (F + 104)) = 0#64
      | some sv => s.getMem (BitVec.ofNat 64 (F + 104)) = 1#64 ∧ SavedAt s (BitVec.ofNat 64 ADDR_SAVED2) 2 sv) :
    SimRun signImage s (openLayerM seed gd.pos 2 t2 ds2) 76200 (fun t o2 cst =>
      t.pc = hsP 391 ∧
      o2.ctr = 0 ∧
      o2.nonce = (authPath 2 (gd.pos.leafAt 2) t2.pair).2 ∧
      o2.path = (authPath 2 (gd.pos.leafAt 2) t2.pair).1 ∧
      (∀ c < htL 2, NodeAt t (BitVec.ofNat 64 (slotA (1 + htChainOff 2 + c))) (o2.chains.getD c 0)) ∧
      RegsPreserved hsClob s t ∧
      MemEqOutside [(0x1000, 0x1060), (0x1260, 0x1310), (0x1600, 0x1780),
        (slotA (1 + htChainOff 2), slotA (1 + htChainOff 2) + 32 * htL 2),
        (0x3600, 0x38d0), (0x4000, 0x40a0), (0x4100, 0x4228), (F - 160, F)] s t ∧
      Cost cst 82500 1200) := by
  have hRO : RO_R0 = 0xffe4f0 := rfl
  have hFms : MS_TAB_END ≤ F := by unfold MS_TAB_END; omega
  have hL2 : htL 2 = 21 := rfl
  have hW2 : htW 2 = 54 := rfl
  have hCO2 : htChainOff 2 = 89 := rfl
  have s0 := hs_steps 336 2 op2Chk (by decide) s hpc (by ev [op2Chk.res, hl.r2]; exact accN0 (by omega) (by omega))
  set u0 := op2Chk.res.toState s
  have r0 : RegsPreserved [.x5] s u0 := SymState.regsPreserved rfl s _
  have m0 : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  unfold openLayerM
  cases hts : t2.saved with
  | none =>
      rw [hts] at hsv
      have p0 : u0.pc = hsP 364 := by dsimp only [u0]; ev [op2Chk.res, hl.r2, hsv]; decide
      have hl0 : HsLocals F u0 gd.pos := hl.frame (by omega) (r0 .x2 (by decide)) (r0 .x3 (by decide)) (r0 .x4 (by decide)) (rs := []) (fun a _ => m0 a) (by simp)
      have env0 : Env u0 seed t3 gd := henv.frame (rs := []) (fun a _ => m0 a) (by simp)
      have hrun := reopen2 hF8 hFms hFhi p0 hl0 env0 (hds.frame (rs := []) (fun a _ => m0 a) (by decide) (by simp)) hdsb
      rw [← bind_assoc]
      refine srun (m := 76100) s0 ?_ (by simp only [op2Chk.res]; omega)
      refine (SimRun.bind_flat (m₂ := 0) hrun fun t chains kt ⟨pt, hch, rt, mt, hkt⟩ _ => ?_).conseq (by decide) (fun _ _ _ h _ => h)
      refine sdone (Steps.refl t) ⟨pt, rfl, rfl, rfl, hch, r0.trans (c := hsClob) rt (by decide) (by decide),
        fun a ha => (mt a (by rngat ha; rng <;> omega)).trans (m0 a),
        cost_mono (cost_pre (cost_add hkt (show Cost ⟨0, 0, 0, 0⟩ 0 0 from ⟨by simp, by simp⟩))) (by simp only [op2Chk.res]; omega) (by rw [hL2, hW2]; omega)⟩ (by decide)
  | some sv =>
      rw [hts] at hsv
      obtain ⟨hfl, hsv0⟩ := hsv
      have p0 : u0.pc = hsP 338 := by dsimp only [u0]; ev [op2Chk.res, hl.r2, hfl]; decide
      obtain ⟨u1, s1, p1, hch1, r1, m1⟩ := extMids2 p0
        (SavedAt.frame (by decide) (rs := []) (fun a _ => m0 a) hsv0 (by decide) (by simp))
        (hds.frame (rs := []) (fun a _ => m0 a) (by decide) (by simp)) (fun j _ => hdsb j)
      have s2 := hs_steps 363 1 op2Jmp (by decide) u1 p1 trivial
      set u2 := op2Jmp.res.toState u1
      have p2 : u2.pc = hsP 391 := by dsimp only [u2]; ev [op2Jmp.res]
      have r2 : RegsPreserved [] u1 u2 := SymState.regsPreserved rfl u1 _
      have m2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil rfl u1 _
      refine sdone ((s0.trans s1).trans s2) ⟨p2, rfl, rfl, rfl,
        fun c hc => node_frame (rs := []) (fun a _ => m2 a) (hch1 c hc) (by unfold slotA; rw [hCO2]; omega) (by simp),
        (r0.trans (c := hsClob) r1 (by decide) (by decide)).trans r2 (fun _ h => h) (by decide),
        fun a ha => (m2 a).trans ((m1 a (by rngat ha; rng; omega)).trans (m0 a)),
        ⟨by simp only [op2Chk.res, op2Jmp.res]; omega, by simp⟩⟩ (by simp only [op2Chk.res, op2Jmp.res]; omega)

/-! ### Stage 5c: `openLayer1_run` (`hsP 391..446`, `openLayerM 1`) -/

shrincs_block op1Chk := symRun {} (hsC 391 2) (hsP 391) 60
shrincs_block op1Jmp := symRun {} (hsC 418 1) (hsP 418) 60

theorem openLayer1_run {s : MachineState} {F : Nat} {t1 : TreeSignOut} {ds1 : List Nat} {seed : BitVec 128} {t3 : Scheme.Top} {gd : GoodDigest}
    (hF8 : F % 8 = 0) (hFlo : 0xfa0000 ≤ F) (hFhi : F + 256 ≤ RO_R0)
    (hpc : s.pc = hsP 391) (hl : HsLocals F s gd.pos) (henv : Env s seed t3 gd)
    (hds : DsAt s ADDR_DS1 ds1 (htL 1)) (hdsb : ∀ j, ds1.getD j 0 < htW 1)
    (hsv : match t1.saved with
      | none => s.getMem (BitVec.ofNat 64 (F + 112)) = 0#64
      | some sv => s.getMem (BitVec.ofNat 64 (F + 112)) = 1#64 ∧ SavedAt s (BitVec.ofNat 64 ADDR_SAVED1) 1 sv) :
    SimRun signImage s (openLayerM seed gd.pos 1 t1 ds1) 76200 (fun t o1 cst =>
      t.pc = hsP 446 ∧
      o1.ctr = 0 ∧
      o1.nonce = (authPath 1 (gd.pos.leafAt 1) t1.pair).2 ∧
      o1.path = (authPath 1 (gd.pos.leafAt 1) t1.pair).1 ∧
      (∀ c < htL 1, NodeAt t (BitVec.ofNat 64 (slotA (1 + htChainOff 1 + c))) (o1.chains.getD c 0)) ∧
      RegsPreserved hsClob s t ∧
      MemEqOutside [(0x1000, 0x1060), (0x1260, 0x1310), (0x1600, 0x1780),
        (slotA (1 + htChainOff 1), slotA (1 + htChainOff 1) + 32 * htL 1),
        (0x3600, 0x38d0), (0x4000, 0x40a0), (0x4100, 0x4228), (F - 160, F)] s t ∧
      Cost cst 82500 1200) := by
  have hRO : RO_R0 = 0xffe4f0 := rfl
  have hFms : MS_TAB_END ≤ F := by unfold MS_TAB_END; omega
  have hL1 : htL 1 = 22 := rfl
  have hW1 : htW 1 = 43 := rfl
  have hCO1 : htChainOff 1 = 67 := rfl
  have s0 := hs_steps 391 2 op1Chk (by decide) s hpc (by ev [op1Chk.res, hl.r2]; exact accN0 (by omega) (by omega))
  set u0 := op1Chk.res.toState s
  have r0 : RegsPreserved [.x5] s u0 := SymState.regsPreserved rfl s _
  have m0 : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  unfold openLayerM
  cases hts : t1.saved with
  | none =>
      rw [hts] at hsv
      have p0 : u0.pc = hsP 419 := by dsimp only [u0]; ev [op1Chk.res, hl.r2, hsv]; decide
      have hl0 : HsLocals F u0 gd.pos := hl.frame (by omega) (r0 .x2 (by decide)) (r0 .x3 (by decide)) (r0 .x4 (by decide)) (rs := []) (fun a _ => m0 a) (by simp)
      have env0 : Env u0 seed t3 gd := henv.frame (rs := []) (fun a _ => m0 a) (by simp)
      have hrun := reopen1 hF8 hFms hFhi p0 hl0 env0 (hds.frame (rs := []) (fun a _ => m0 a) (by decide) (by simp)) hdsb
      rw [← bind_assoc]
      refine srun (m := 76100) s0 ?_ (by simp only [op1Chk.res]; omega)
      refine (SimRun.bind_flat (m₂ := 0) hrun fun t chains kt ⟨pt, hch, rt, mt, hkt⟩ _ => ?_).conseq (by decide) (fun _ _ _ h _ => h)
      refine sdone (Steps.refl t) ⟨pt, rfl, rfl, rfl, hch, r0.trans (c := hsClob) rt (by decide) (by decide),
        fun a ha => (mt a (by rngat ha; rng <;> omega)).trans (m0 a),
        cost_mono (cost_pre (cost_add hkt (show Cost ⟨0, 0, 0, 0⟩ 0 0 from ⟨by simp, by simp⟩))) (by simp only [op1Chk.res]; omega) (by rw [hL1, hW1]; omega)⟩ (by decide)
  | some sv =>
      rw [hts] at hsv
      obtain ⟨hfl, hsv0⟩ := hsv
      have p0 : u0.pc = hsP 393 := by dsimp only [u0]; ev [op1Chk.res, hl.r2, hfl]; decide
      obtain ⟨u1, s1, p1, hch1, r1, m1⟩ := extMids1 p0
        (SavedAt.frame (by decide) (rs := []) (fun a _ => m0 a) hsv0 (by decide) (by simp))
        (hds.frame (rs := []) (fun a _ => m0 a) (by decide) (by simp)) (fun j _ => hdsb j)
      have s2 := hs_steps 418 1 op1Jmp (by decide) u1 p1 trivial
      set u2 := op1Jmp.res.toState u1
      have p2 : u2.pc = hsP 446 := by dsimp only [u2]; ev [op1Jmp.res]
      have r2 : RegsPreserved [] u1 u2 := SymState.regsPreserved rfl u1 _
      have m2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil rfl u1 _
      refine sdone ((s0.trans s1).trans s2) ⟨p2, rfl, rfl, rfl,
        fun c hc => node_frame (rs := []) (fun a _ => m2 a) (hch1 c hc) (by unfold slotA; rw [hCO1]; omega) (by simp),
        (r0.trans (c := hsClob) r1 (by decide) (by decide)).trans r2 (fun _ h => h) (by decide),
        fun a ha => (m2 a).trans ((m1 a (by rngat ha; rng; omega)).trans (m0 a)),
        ⟨by simp only [op1Chk.res, op1Jmp.res]; omega, by simp⟩⟩ (by simp only [op1Chk.res, op1Jmp.res]; omega)

/-! ### Stage 5d: `openLayer0_epi_run` (`hsP 446..476`, `openLayerM 0` + zero `ADDR_CTRS` + `x10 := -1`) -/

shrincs_block epiZero := symRun {} (hsC 471 5) (hsP 471) 60

theorem openLayer0_epi_run {s : MachineState} {t0 : TreeSignOut} {sv0 : List (List Node)} {d0 : List Nat}
    {seed : BitVec 128} {gd : GoodDigest}
    (hpc : s.pc = hsP 446) (hgp : s.getReg .x3 = 0x1000#64)
    (ht0s : t0.saved = some sv0) (hsv : SavedAt s (BitVec.ofNat 64 ADDR_SAVED0) 0 sv0)
    (hds : DsAt s ADDR_DS0 d0 (htL 0)) (hdsb : ∀ j, d0.getD j 0 < htW 0) :
    SimRun signImage s (openLayerM seed gd.pos 0 t0 d0) 500 (fun t o0 cst =>
      t.pc = hsP 476 ∧ t.getReg .x10 = -1#64 ∧
      o0.ctr = 0 ∧
      o0.nonce = (authPath 0 (gd.pos.leafAt 0) t0.pair).2 ∧
      o0.path = (authPath 0 (gd.pos.leafAt 0) t0.pair).1 ∧
      (∀ l < 4, t.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l)) = 0#64) ∧
      (∀ c < htL 0, NodeAt t (BitVec.ofNat 64 (slotA (1 + htChainOff 0 + c))) (o0.chains.getD c 0)) ∧
      RegsPreserved hsClob s t ∧
      MemEqOutside [(0x1070, 0x1090), (slotA (1 + htChainOff 0), slotA (1 + htChainOff 0) + 32 * htL 0)] s t ∧
      Cost cst 500 0) := by
  have hL0 : htL 0 = 21 := rfl
  have hCO0 : htChainOff 0 = 46 := rfl
  obtain ⟨u0, s0, p0, hch0, r0, m0⟩ := extMids0 hpc hsv hds (fun j _ => hdsb j)
  have u0_3 : u0.getReg .x3 = 0x1000#64 := (r0 .x3 (by decide)).trans hgp
  have s1 := hs_steps 471 5 epiZero (by decide) u0 p0 (by
    ev [epiZero.res, u0_3]
    exact ⟨accN0 (by decide) (by decide), accN0 (by decide) (by decide), accN0 (by decide) (by decide), accN0 (by decide) (by decide)⟩)
  set u1 := epiZero.res.toState u0
  have p1 : u1.pc = hsP 476 := by dsimp only [u1]; ev [epiZero.res]
  have u1_10 : u1.getReg .x10 = -1#64 := by dsimp only [u1]; ev [epiZero.res]; decide
  have r1 : RegsPreserved [.x10] u0 u1 := SymState.regsPreserved rfl u0 _
  have m1 : MemEqOutside [(0x1070, 0x1090)] u0 u1 := memOne (by decide) fun a ha => by
    dsimp only [u1]; ev [epiZero.res, u0_3]
    rw [if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega)),
      if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega))]
  unfold openLayerM
  rw [ht0s]
  refine sdone (s0.trans s1) ⟨p1, u1_10, rfl, rfl, rfl, fun l hl => ?_, fun c hc => ?_,
    r0.trans (c := hsClob) r1 (by decide) (by decide), fun a ha => ?_, ⟨by simp only [epiZero.res]; omega, by simp⟩⟩
    (by simp only [epiZero.res]; omega)
  · interval_cases l <;> (dsimp only [u1]; ev [epiZero.res, u0_3, ADDR_CTRS]; simp only [ite_true, show (0x1070#64 : Word) ≠ 0x1088#64 by decide, show (0x1070#64 : Word) ≠ 0x1080#64 by decide, show (0x1070#64 : Word) ≠ 0x1078#64 by decide, show (0x1078#64 : Word) ≠ 0x1088#64 by decide, show (0x1078#64 : Word) ≠ 0x1080#64 by decide, show (0x1080#64 : Word) ≠ 0x1088#64 by decide, ite_false])
  · exact node_frame m1 (hch0 c hc) (by unfold slotA; rw [hCO0]; omega) (by unfold slotA; rw [hCO0]; rng; omega)
  · rngat ha; rw [m1 a (by rng; omega), m0 a (by rng; omega)]

/-! ### Stage 6: `hs_ret_run` (`hsP 476..478`, `sgRestore0_spec`) -/

shrincs_block hsRet := symRun {} (hsC 476 2) (hsP 476) 60

theorem hs_ret_run {s0 s : MachineState} {F : Nat}
    (hF8 : F % 8 = 0) (hFhi : F + 256 ≤ RO_R0)
    (hpc : s.pc = hsP 476) (hsp0 : s0.getReg .x2 = BitVec.ofNat 64 (F + 256))
    (hgp0 : s0.getReg .x3 = 0x1000#64) (htp0 : s0.getReg .x4 = 0x1000000#64)
    (h2 : s.getReg .x2 = BitVec.ofNat 64 F) (h3 : s.getReg .x3 = 0x1000#64) (h4 : s.getReg .x4 = 0x1000000#64)
    (hsv : sgSaved0 F s0 s) :
    ∃ u, Steps signImage s 17 17 u ∧ u.pc = s0.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved callerClob s0 u ∧ u.getReg .x10 = s.getReg .x10 ∧ ∀ a, u.getMem a = s.getMem a := by
  have hRO : RO_R0 = 0xffe4f0 := rfl
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have s1 := hs_steps 476 2 hsRet (by decide) s hpc trivial
  set u1 := hsRet.res.toState s
  have p1 : u1.pc = SG_PC_restore := by dsimp only [u1]; ev [hsRet.res]
  have r1 : RegsPreserved [.x5] s u1 := SymState.regsPreserved rfl s _
  have m1 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have u1_2 : u1.getReg .x2 = BitVec.ofNat 64 F := (r1 .x2 (by decide)).trans h2
  have u1_5 : u1.getReg .x5 = BitVec.ofNat 64 (F + 256) := by dsimp only [u1]; ev [hsRet.res, h2]
  have hkeep : RegsPreserved (callerClob ++ [.x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27]) s0 u1 := by
    intro r hr
    cases r with
    | x0 => simp [MachineState.getReg]
    | x3 => rw [r1 .x3 (by decide), h3, hgp0]
    | x4 => rw [r1 .x4 (by decide), h4, htp0]
    | _ => exact absurd (by decide) hr
  obtain ⟨u2, s2, p2, r2, m2, rret⟩ := sgRestore0_spec (F := F) (N := 256) p1 hF8 (by omega) (by decide) u1_2 u1_5 hsp0
    (sgSaved0_keep hsv (rs := []) (fun a _ => m1 a) (by omega) (by simp)) hkeep
  exact ⟨u2, (s1.trans s2).of_eq (by simp only [hsRet.res]) (by simp only [hsRet.res]), p2, r2,
    (rret .x10 (by decide)).trans (r1 .x10 (by decide)), fun a => (m2 a).trans (m1 a)⟩

/-! ### Full `ht_open_all` (`hsP 304..476`) and `htSign_spec` (`SG_PC_ht_sign`) -/

/-- Coarse superset of all memory ranges written by `ht_sign` (disjoint from `Prot`, `0x60000..0x70000`, `ADDR_R97`, `ADDR_CARRY` top, `DigestInMem`). -/
def htSignMem (F : Nat) : List (Nat × Nat) :=
  [(0x1000, 0x1060), (0x1070, 0x1090), (0x10a0, 0x10e0), (0x1240, 0x1310), (0x1600, 0x1780),
   (0x1a20, 0x1a48), (0x2000, 0x3540), (0x3600, 0x38d0), (0x4000, 0x4e00), (0x5c200, 0x5c600),
   (0x70000, 0x90000), (0xa0000, 0xb0000), (0xd0000, 0xf0000), (MS_STATE, MS_TAB_END),
   (ADDR_C2_CNT, ADDR_C1 + 26 * C1_STRIDE), (F - 304, F + 256)]

set_option maxHeartbeats 400000 in
private theorem ht_open_all {s : MachineState} {F : Nat} {seed : BitVec 128} {t3 : Scheme.Top} {gd : GoodDigest}
    {t2 t1 t0 : TreeSignOut} {sv0 : List (List Node)} {f : FtsOut} {d0 : List Nat}
    (hF8 : F % 8 = 0) (hFlo : 0xfa0000 ≤ F) (hFhi : F + 256 ≤ RO_R0)
    (hpc : s.pc = hsP 304) (hl : HsLocals F s gd.pos) (henv : Env s seed t3 gd)
    (hds3 : DsAt s ADDR_DS3 t2.dsUp (htL 3)) (hds3b : ∀ c, t2.dsUp.getD c 0 < htW 3)
    (hds2 : DsAt s ADDR_DS2 t1.dsUp (htL 2)) (hds2b : ∀ c, t1.dsUp.getD c 0 < htW 2)
    (hds1 : DsAt s ADDR_DS1 t0.dsUp (htL 1)) (hds1b : ∀ c, t0.dsUp.getD c 0 < htW 1)
    (hds0 : DsAt s ADDR_DS0 d0 (htL 0)) (hds0b : ∀ c, d0.getD c 0 < htW 0)
    (hrem3 : W2At s (ADDR_CARRY + BitVec.ofNat 64 (16 * 4)) (auth0Strip 3 ((authPath 3 (gd.pos.leafAt 3) t3.pair).1.getD 0 0)).1)
    (hrem2 : W2At s (ADDR_CARRY + BitVec.ofNat 64 (16 * 3)) (auth0Strip 2 ((authPath 2 (gd.pos.leafAt 2) t2.pair).1.getD 0 0)).1)
    (hrem1 : W2At s (ADDR_CARRY + BitVec.ofNat 64 (16 * 2)) (auth0Strip 1 ((authPath 1 (gd.pos.leafAt 1) t1.pair).1.getD 0 0)).1)
    (hrem0 : W2At s (ADDR_CARRY + BitVec.ofNat 64 (16 * 1)) (auth0Strip 0 ((authPath 0 (gd.pos.leafAt 0) t0.pair).1.getD 0 0)).1)
    (hnon2 : NonceAt s 2 (authPath 2 (gd.pos.leafAt 2) t2.pair).2)
    (hnon1 : NonceAt s 1 (authPath 1 (gd.pos.leafAt 1) t1.pair).2)
    (hnon0 : NonceAt s 0 (authPath 0 (gd.pos.leafAt 0) t0.pair).2)
    (hpath2 : ∀ j < nP gd.pos 2, NodeAt s (BitVec.ofNat 64 (mnodeA (laySlot gd.pos 2 + j))) ((authPath 2 (gd.pos.leafAt 2) t2.pair).1.getD (j + 1) 0))
    (hpath1 : ∀ j < nP gd.pos 1, NodeAt s (BitVec.ofNat 64 (mnodeA (laySlot gd.pos 1 + j))) ((authPath 1 (gd.pos.leafAt 1) t1.pair).1.getD (j + 1) 0))
    (hpath0 : ∀ j < nP gd.pos 0, NodeAt s (BitVec.ofNat 64 (mnodeA (laySlot gd.pos 0 + j))) ((authPath 0 (gd.pos.leafAt 0) t0.pair).1.getD (j + 1) 0))
    (hfts : FtsInMem s gd f)
    (hsv2 : match t2.saved with
      | none => s.getMem (BitVec.ofNat 64 (F + 104)) = 0#64
      | some sv => s.getMem (BitVec.ofNat 64 (F + 104)) = 1#64 ∧ SavedAt s (BitVec.ofNat 64 ADDR_SAVED2) 2 sv)
    (hsv1 : match t1.saved with
      | none => s.getMem (BitVec.ofNat 64 (F + 112)) = 0#64
      | some sv => s.getMem (BitVec.ofNat 64 (F + 112)) = 1#64 ∧ SavedAt s (BitVec.ofNat 64 ADDR_SAVED1) 1 sv)
    (ht0s : t0.saved = some sv0) (hsv0 : SavedAt s (BitVec.ofNat 64 ADDR_SAVED0) 0 sv0) :
    SimRun signImage s
      (do
        let o3 ← signTopM seed t3 gd.pos t2.dsUp
        let o2 ← openLayerM seed gd.pos 2 t2 t1.dsUp
        let o1 ← openLayerM seed gd.pos 1 t1 t0.dsUp
        let o0 ← openLayerM seed gd.pos 0 t0 d0
        pure (Sum.inr (f, [o0, o1, o2, o3]) : (Nat × Option TreeCache × Option TreeCache) ⊕ (FtsOut × List LayerOut)))
      230000 (fun t r cst =>
      t.pc = hsP 476 ∧ t.getReg .x10 = -1#64 ∧
      RegsPreserved hsClob s t ∧
      MemEqOutside [(0x1000, 0x1060), (0x1070, 0x1090), (0x1260, 0x1310), (0x1600, 0x1780), (0x1a38, 0x1a40),
        (slotA 47, slotA 133), (mnodeA (laySlot gd.pos 3), mnodeA (laySlot gd.pos 3) + 32 * nP gd.pos 3),
        (0x3600, 0x38d0), (0x4000, 0x40a0), (0x4100, 0x4228), (F - 160, F)] s t ∧
      Cost cst 250000 3500 ∧
      match r with
      | .inl _ => False
      | .inr (f', os) => f' = f ∧ os.length = 4 ∧ FtsInMem t gd f ∧
          ∀ l < 4, LayerInMem t gd.pos l (os.getD l ⟨0, 0, [], [], (0, 0)⟩)) := by
  have hRO : RO_R0 = 0xffe4f0 := rfl
  have hL3 : htL 3 = 22 := rfl; have hL2 : htL 2 = 21 := rfl; have hL1 : htL 1 = 22 := rfl; have hL0 : htL 0 = 21 := rfl
  have hW2 : htW 2 = 54 := rfl; have hW1 : htW 1 = 43 := rfl; have hW0 : htW 0 = 54 := rfl
  have hCO0 : htChainOff 0 = 46 := rfl; have hCO1 : htChainOff 1 = 67 := rfl; have hCO2 : htChainOff 2 = 89 := rfl; have hCO3 : htChainOff 3 = 110 := rfl
  obtain ⟨_, _, _, huL0, hpe0, _, _, hl01, _, _⟩ := pos_nums gd.pos (l := 0) (by decide)
  obtain ⟨_, _, _, _, hpe1, _, _, hl12, _, _⟩ := pos_nums gd.pos (l := 1) (by decide)
  obtain ⟨_, _, _, _, hpe2, _, _, hl23, _, _⟩ := pos_nums gd.pos (l := 2) (by decide)
  obtain ⟨_, _, _, _, hpe3, _, _, _, _, _⟩ := pos_nums gd.pos (l := 3) (by decide)
  have h01 : laySlot gd.pos 1 = laySlot gd.pos 0 + nP gd.pos 0 := hl01 (by decide)
  have h12 : laySlot gd.pos 2 = laySlot gd.pos 1 + nP gd.pos 1 := hl12 (by decide)
  have h23 : laySlot gd.pos 3 = laySlot gd.pos 2 + nP gd.pos 2 := hl23 (by decide)
  have hnp0 : nP gd.pos 0 = pathLen 0 (gd.pos.leafAt 0) - 1 := rfl
  have hnp1 : nP gd.pos 1 = pathLen 1 (gd.pos.leafAt 1) - 1 := rfl
  have hnp2 : nP gd.pos 2 = pathLen 2 (gd.pos.leafAt 2) - 1 := rfl
  have hnp3 : nP gd.pos 3 = pathLen 3 (gd.pos.leafAt 3) - 1 := rfl
  have hl0_eq : laySlot gd.pos 0 = gd.pos.uLog := rfl
  have hpe3' : laySlot gd.pos 3 + nP gd.pos 3 ≤ 37 := hpe3
  have hmn3 : 0x30a0 ≤ mnodeA (laySlot gd.pos 3) ∧ mnodeA (laySlot gd.pos 3) + 32 * nP gd.pos 3 ≤ 0x3540 := by
    unfold mnodeA; omega
  -- 1. signTop_open_run (layer 3)
  have run3 := signTop_open_run hF8 hFlo hFhi hpc hl henv hds3 hds3b
  refine (SimRun.bind_flat (m₂ := 153000) run3 fun u1 o3 k3 ⟨p1, hc3, hp3, hnon3, hch3, hpath3, r1, m1, hk3⟩ _ => ?_).conseq (by omega) (fun _ _ _ h _ => h)
  have hl1 : HsLocals F u1 gd.pos := hl.frame (by omega) (r1 .x2 (by decide)) (r1 .x3 (by decide)) (r1 .x4 (by decide))
    m1 (by unfold slotA; rw [hL3, hCO3]; rng <;> omega)
  have env1 : Env u1 seed t3 gd := henv.frame m1 (by unfold Free slotA; rw [hL3, hCO3]; rng <;> omega)
  have hds2_1 : DsAt u1 ADDR_DS2 t1.dsUp (htL 2) := hds2.frame m1 (by unfold ADDR_DS2; rw [hL2]; omega)
    (by unfold ADDR_DS2 slotA; rw [hL2, hL3, hCO3]; rng <;> omega)
  have hsv2_1 : match t2.saved with
      | none => u1.getMem (BitVec.ofNat 64 (F + 104)) = 0#64
      | some sv => u1.getMem (BitVec.ofNat 64 (F + 104)) = 1#64 ∧ SavedAt u1 (BitVec.ofNat 64 ADDR_SAVED2) 2 sv := by
    cases hts2 : t2.saved with
    | none =>
      rw [hts2] at hsv2
      exact (fr m1 (by omega) (by unfold slotA; rw [hL3, hCO3]; rng <;> omega)).trans hsv2
    | some sv =>
      rw [hts2] at hsv2
      exact ⟨(fr m1 (by omega) (by unfold slotA; rw [hL3, hCO3]; rng <;> omega)).trans hsv2.1,
        SavedAt.frame (by decide) m1 hsv2.2 (by decide) (by unfold ADDR_SAVED2 slotA; rw [hL2, hW2, hL3, hCO3]; rng <;> omega)⟩
  -- 2. openLayer2_run (layer 2)
  have run2 := openLayer2_run hF8 hFlo hFhi p1 hl1 env1 hds2_1 hds2b hsv2_1
  refine (SimRun.bind_flat (m₁ := 76200) (m₂ := 76800) run2 fun u2 o2 k2 ⟨p2, hc2, hnon2_eq, hp2, hch2, r2, m2, hk2⟩ _ => ?_).conseq (by decide) (fun _ _ _ h _ => h)
  have hl2 : HsLocals F u2 gd.pos := hl1.frame (by omega) (r2 .x2 (by decide)) (r2 .x3 (by decide)) (r2 .x4 (by decide))
    m2 (by unfold slotA; rw [hL2, hCO2]; rng <;> omega)
  have env2 : Env u2 seed t3 gd := env1.frame m2 (by unfold Free slotA; rw [hL2, hCO2]; rng <;> omega)
  have hds1_2 : DsAt u2 ADDR_DS1 t0.dsUp (htL 1) :=
    (hds1.frame m1 (by unfold ADDR_DS1; rw [hL1]; omega) (by unfold ADDR_DS1 slotA; rw [hL1, hL3, hCO3]; rng <;> omega)).frame m2
      (by unfold ADDR_DS1; rw [hL1]; omega) (by unfold ADDR_DS1 slotA; rw [hL1, hL2, hCO2]; rng <;> omega)
  have hsv1_2 : match t1.saved with
      | none => u2.getMem (BitVec.ofNat 64 (F + 112)) = 0#64
      | some sv => u2.getMem (BitVec.ofNat 64 (F + 112)) = 1#64 ∧ SavedAt u2 (BitVec.ofNat 64 ADDR_SAVED1) 1 sv := by
    cases hts1 : t1.saved with
    | none =>
      rw [hts1] at hsv1
      exact (fr m2 (by omega) (by unfold slotA; rw [hL2, hCO2]; rng <;> omega)).trans
        ((fr m1 (by omega) (by unfold slotA; rw [hL3, hCO3]; rng <;> omega)).trans hsv1)
    | some sv =>
      rw [hts1] at hsv1
      exact ⟨(fr m2 (by omega) (by unfold slotA; rw [hL2, hCO2]; rng <;> omega)).trans
          ((fr m1 (by omega) (by unfold slotA; rw [hL3, hCO3]; rng <;> omega)).trans hsv1.1),
        SavedAt.frame (by decide) m2 (SavedAt.frame (by decide) m1 hsv1.2 (by decide)
          (by unfold ADDR_SAVED1 slotA; rw [hL1, hW1, hL3, hCO3]; rng <;> omega))
          (by decide) (by unfold ADDR_SAVED1 slotA; rw [hL1, hW1, hL2, hCO2]; rng <;> omega)⟩
  -- 3. openLayer1_run (layer 1)
  have run1 := openLayer1_run hF8 hFlo hFhi p2 hl2 env2 hds1_2 hds1b hsv1_2
  refine (SimRun.bind_flat (m₁ := 76200) (m₂ := 600) run1 fun u3 o1 k1 ⟨p3, hc1, hnon1_eq, hp1, hch1, r3, m3, hk1⟩ _ => ?_).conseq (by decide) (fun _ _ _ h _ => h)
  have hsv0_3 : SavedAt u3 (BitVec.ofNat 64 ADDR_SAVED0) 0 sv0 :=
    SavedAt.frame (by decide) m3 (SavedAt.frame (by decide) m2 (SavedAt.frame (by decide) m1 hsv0 (by decide)
      (by unfold ADDR_SAVED0 slotA; rw [hL0, hW0, hL3, hCO3]; rng <;> omega))
      (by decide) (by unfold ADDR_SAVED0 slotA; rw [hL0, hW0, hL2, hCO2]; rng <;> omega))
      (by decide) (by unfold ADDR_SAVED0 slotA; rw [hL0, hW0, hL1, hCO1]; rng <;> omega)
  have hds0_3 : DsAt u3 ADDR_DS0 d0 (htL 0) :=
    ((hds0.frame m1 (by unfold ADDR_DS0; rw [hL0]; omega) (by unfold ADDR_DS0 slotA; rw [hL0, hL3, hCO3]; rng <;> omega)).frame m2
      (by unfold ADDR_DS0; rw [hL0]; omega) (by unfold ADDR_DS0 slotA; rw [hL0, hL2, hCO2]; rng <;> omega)).frame m3
      (by unfold ADDR_DS0; rw [hL0]; omega) (by unfold ADDR_DS0 slotA; rw [hL0, hL1, hCO1]; rng <;> omega)
  -- 4. openLayer0_epi_run (layer 0 + zero ADDR_CTRS + x10 := -1)
  have run0 := openLayer0_epi_run (seed := seed) (gd := gd) p3 ((r3 .x3 (by decide)).trans hl2.r3) ht0s hsv0_3 hds0_3 hds0b
  refine (SimRun.bind_flat (m₁ := 500) (m₂ := 0) run0 fun u4 o0 k0 ⟨p4, u4_10, hc0, hnon0_eq, hp0, hctrs4, hch0, r4, m4, hk0⟩ _ => ?_).conseq (by decide) (fun _ _ _ h _ => h)
  have m04 : MemEqOutside [(0x1000, 0x1060), (0x1070, 0x1090), (0x1260, 0x1310), (0x1600, 0x1780), (0x1a38, 0x1a40),
      (slotA 47, slotA 133), (mnodeA (laySlot gd.pos 3), mnodeA (laySlot gd.pos 3) + 32 * nP gd.pos 3),
      (0x3600, 0x38d0), (0x4000, 0x40a0), (0x4100, 0x4228), (F - 160, F)] s u4 := fun a ha => by
    rngat ha
    rw [m4 a (by unfold slotA at *; rw [hL0, hCO0]; rng <;> omega),
      m3 a (by unfold slotA at *; rw [hL1, hCO1]; rng <;> omega),
      m2 a (by unfold slotA at *; rw [hL2, hCO2]; rng <;> omega),
      m1 a (by unfold slotA at *; rw [hL3, hCO3]; rng <;> omega)]
  have m14 : MemEqOutside [(0x1000, 0x1060), (0x1070, 0x1090), (0x1260, 0x1310), (0x1600, 0x1780),
      (slotA 47, slotA 111), (0x3600, 0x38d0), (0x4000, 0x40a0), (0x4100, 0x4228), (F - 160, F)] u1 u4 := fun a ha => by
    rngat ha
    rw [m4 a (by unfold slotA at *; rw [hL0, hCO0]; rng <;> omega),
      m3 a (by unfold slotA at *; rw [hL1, hCO1]; rng <;> omega),
      m2 a (by unfold slotA at *; rw [hL2, hCO2]; rng <;> omega)]
  have m24 : MemEqOutside [(0x1000, 0x1060), (0x1070, 0x1090), (0x1260, 0x1310), (0x1600, 0x1780),
      (slotA 47, slotA 90), (0x3600, 0x38d0), (0x4000, 0x40a0), (0x4100, 0x4228), (F - 160, F)] u2 u4 := fun a ha => by
    rngat ha
    rw [m4 a (by unfold slotA at *; rw [hL0, hCO0]; rng <;> omega),
      m3 a (by unfold slotA at *; rw [hL1, hCO1]; rng <;> omega)]
  have hfts4 : FtsInMem u4 gd f := by
    refine ⟨node_frame m04 hfts.guard (by decide) (by unfold slotA; rng <;> omega),
      fun i hi => node_frame m04 (hfts.edges i hi) (by unfold slotA; omega) (by unfold slotA; rng <;> omega),
      fun k hk => node_frame m04 (hfts.path k hk) (by unfold mnodeA pEnd at *; omega) (by unfold slotA mnodeA pEnd at *; rng <;> omega),
      ?_⟩
    unfold NonceAt
    rw [show ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (4 + 4)) = BitVec.ofNat 64 0x1a40 from rfl]
    exact (fr m04 (by decide) (by unfold slotA; rng <;> omega)).trans hfts.nonce
  refine sdone (Steps.refl u4) ⟨p4, u4_10,
    ((r1.trans (c := hsClob) r2 (fun _ h => h) (fun _ h => h)).trans r3 (fun _ h => h) (fun _ h => h)).trans r4 (fun _ h => h) (fun _ h => h),
    m04, cost_mono (cost_add hk3 (cost_add hk2 (cost_add hk1 (cost_add hk0 (show Cost ⟨0, 0, 0, 0⟩ 0 0 from ⟨by simp, by simp⟩))))) (by omega) (by omega),
    rfl, rfl, hfts4, fun l hl => ?_⟩ (by decide)
  interval_cases l <;>
    simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  · -- Layer 0
    refine ⟨by simpa [hc0] using hctrs4 0 (by decide), ?_, ?_, hch0, fun j hj => ?_⟩
    · unfold NonceAt; rw [show ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (4 + 0)) = BitVec.ofNat 64 0x1a20 from rfl, hnon0_eq]
      exact (fr m04 (by decide) (by unfold slotA; rng <;> omega)).trans hnon0
    · rw [hp0]; exact w2_frame (by decide) m04 hrem0 (by unfold ADDR_CARRY slotA; simp only [BitVec.toNat_ofNat]; rng <;> omega)
    · rw [hp0]; exact node_frame m04 (hpath0 j (by omega)) (by unfold mnodeA; omega)
        (by unfold slotA mnodeA; rng <;> omega)
  · -- Layer 1
    refine ⟨by simpa [hc1] using hctrs4 1 (by decide), ?_, ?_, fun c hc => ?_, fun j hj => ?_⟩
    · unfold NonceAt; rw [show ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (4 + 1)) = BitVec.ofNat 64 0x1a28 from rfl, hnon1_eq]
      exact (fr m04 (by decide) (by unfold slotA; rng <;> omega)).trans hnon1
    · rw [hp1]; exact w2_frame (by decide) m04 hrem1 (by unfold ADDR_CARRY slotA; simp only [BitVec.toNat_ofNat]; rng <;> omega)
    · exact node_frame m4 (hch1 c hc) (by unfold slotA; rw [hCO1]; omega) (by unfold slotA; rw [hL0, hCO0, hCO1]; rng <;> omega)
    · rw [hp1]; exact node_frame m04 (hpath1 j (by omega)) (by unfold mnodeA; omega)
        (by unfold slotA mnodeA; rng <;> omega)
  · -- Layer 2
    refine ⟨by simpa [hc2] using hctrs4 2 (by decide), ?_, ?_, fun c hc => ?_, fun j hj => ?_⟩
    · unfold NonceAt; rw [show ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (4 + 2)) = BitVec.ofNat 64 0x1a30 from rfl, hnon2_eq]
      exact (fr m04 (by decide) (by unfold slotA; rng <;> omega)).trans hnon2
    · rw [hp2]; exact w2_frame (by decide) m04 hrem2 (by unfold ADDR_CARRY slotA; simp only [BitVec.toNat_ofNat]; rng <;> omega)
    · exact node_frame m24 (hch2 c hc) (by unfold slotA; rw [hCO2]; omega) (by unfold slotA; rw [hCO2]; rng <;> omega)
    · rw [hp2]; exact node_frame m04 (hpath2 j (by omega)) (by unfold mnodeA; omega)
        (by unfold slotA mnodeA; rng <;> omega)
  · -- Layer 3
    refine ⟨by simpa [hc3] using hctrs4 3 (by decide), ?_, ?_, fun c hc => ?_, fun j hj => ?_⟩
    · unfold NonceAt; rw [show ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (4 + 3)) = BitVec.ofNat 64 0x1a38 from rfl]
      exact (fr m14 (by decide) (by unfold slotA; rng <;> omega)).trans hnon3
    · rw [hp3]; exact w2_frame (by decide) m04 hrem3 (by unfold ADDR_CARRY slotA; simp only [BitVec.toNat_ofNat]; rng <;> omega)
    · exact node_frame m14 (hch3 c hc) (by unfold slotA; rw [hCO3]; omega) (by unfold slotA; rw [hCO3]; rng <;> omega)
    · exact node_frame m14 (hpath3 j (by omega)) (by unfold mnodeA; omega)
        (by unfold slotA mnodeA; rng <;> omega)

set_option maxHeartbeats 1200000 in
/-- **`ht_sign` full specification (`CODE_ht_sign`, top-down `T2 -> T1 -> T0 -> FTS -> open` with RAM caches).** -/
theorem htSign_spec (hTree : HtTreeUSpec) (hBgs : BgsSpec)
    {s : MachineState} {seed : BitVec 128} {t3 : Scheme.Top} {gd : GoodDigest}
    {rej : Nat} {ram2 c2 : List (Nat × TreeCache)} {ram1 c1 : List ((Nat × Nat) × TreeCache)}
    (hpc : s.pc = SG_PC_ht_sign) (hgp : s.getReg .x3 = 0x1000#64) (htp : s.getReg .x4 = 0x1000000#64)
    (hsp8 : (s.getReg .x2).toNat % 8 = 0) (hspLo : 0xfa0100 ≤ (s.getReg .x2).toNat) (hspHi : (s.getReg .x2).toNat ≤ RO_R0)
    (hrej : rej ≤ REJ_CAP) (henv : Env s seed t3 gd)
    (hrc2 : RamCache2 s rej ram2 c2) (hrc1 : RamCache1 s rej ram1 c1) :
    let F := (s.getReg .x2).toNat - 256
    SimRun signImage s (htAttemptS (againU fullUP) seed t3 (c2.lookup (gd.pos.leafAt 3)) (c1.lookup (gd.pos.leafAt 3, gd.pos.leafAt 2)) gd)
      (ATT_CYC_2757 + ATT_BL_2757) (fun t res cst =>
      Ret s t callerClob (htSignMem F) ∧
      Cost cst ATT_CYC_2757 ATT_BL_2757 ∧
      match res with
      | .inl (c, tc2?, tc1?) =>
          c < 4 ∧ t.getReg .x10 = BitVec.ofNat 64 c ∧
          (∃ ram2', RamCache2 t (rej + 1) ram2' (match tc2? with | some tc => (gd.pos.leafAt 3, tc) :: c2 | none => c2)) ∧
          (∃ ram1', RamCache1 t (rej + 1) ram1' (match tc1? with | some tc => ((gd.pos.leafAt 3, gd.pos.leafAt 2), tc) :: c1 | none => c1))
      | .inr (f, os) =>
          t.getReg .x10 = -1#64 ∧ os.length = 4 ∧ FtsInMem t gd f ∧
          ∀ l < 4, LayerInMem t gd.pos l (os.getD l ⟨0, 0, [], [], (0, 0)⟩)) := by
  intro F
  have hRO : RO_R0 = 0xffe4f0 := rfl
  have hMS : MS_TAB_END = 0xe10000 := rfl
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hH : ADDR_HT_HEAP_2757.toNat = 0xd0000 := rfl
  have hT2 : tip0 2 = 512 := rfl; have hT1 : tip0 1 = 992 := rfl; have hT0 : tip0 0 = 512 := rfl
  have hL3 : htL 3 = 22 := rfl; have hL2 : htL 2 = 21 := rfl; have hL1 : htL 1 = 22 := rfl; have hL0 : htL 0 = 21 := rfl
  have hW2 : htW 2 = 54 := rfl; have hW1 : htW 1 = 43 := rfl; have hW0 : htW 0 = 54 := rfl
  have hCO0 : htChainOff 0 = 46 := rfl; have hCO1 : htChainOff 1 = 67 := rfl; have hCO2 : htChainOff 2 = 89 := rfl; have hCO3 : htChainOff 3 = 110 := rfl
  have hF8 : F % 8 = 0 := by omega
  have hFlo : 0xfa0000 ≤ F := by omega
  have hFhi : F + 256 ≤ RO_R0 := by omega
  have hsp_eq : s.getReg .x2 = BitVec.ofNat 64 (F + 256) := by
    rw [show F + 256 = (s.getReg .x2).toNat by omega, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hstack : StackMS s 560 := ⟨hsp8, by omega, by omega⟩
  obtain ⟨_, _, _, _, hpe0, _, _, _, _, _⟩ := pos_nums gd.pos (l := 0) (by decide)
  obtain ⟨_, _, _, _, hpe1, _, _, _, _, _⟩ := pos_nums gd.pos (l := 1) (by decide)
  obtain ⟨_, _, _, _, hpe2, _, _, _, _, _⟩ := pos_nums gd.pos (l := 2) (by decide)
  obtain ⟨_, _, _, _, hpe3, _, _, _, _, _⟩ := pos_nums gd.pos (l := 3) (by decide)
  have hmn0 : 0x30a0 ≤ mnodeA (laySlot gd.pos 0) ∧ mnodeA (laySlot gd.pos 0) + 32 * nP gd.pos 0 ≤ 0x3540 := by unfold mnodeA pEnd at *; omega
  have hmn1 : 0x30a0 ≤ mnodeA (laySlot gd.pos 1) ∧ mnodeA (laySlot gd.pos 1) + 32 * nP gd.pos 1 ≤ 0x3540 := by unfold mnodeA pEnd at *; omega
  have hmn2 : 0x30a0 ≤ mnodeA (laySlot gd.pos 2) ∧ mnodeA (laySlot gd.pos 2) + 32 * nP gd.pos 2 ≤ 0x3540 := by unfold mnodeA pEnd at *; omega
  have hmn3 : 0x30a0 ≤ mnodeA (laySlot gd.pos 3) ∧ mnodeA (laySlot gd.pos 3) + 32 * nP gd.pos 3 ≤ 0x3540 := by unfold mnodeA pEnd at *; omega
  have hmnU : 0x30a0 ≤ mnodeA 0 ∧ mnodeA gd.pos.uLog ≤ 0x3540 := by unfold mnodeA pEnd at *; omega
  -- Step 0: prep (0..39) + a3_strip (39..55)
  obtain ⟨u0, k0, hk0, s0, p0, sv0, hl0, m0⟩ := hs_prep_run hpc hgp htp hstack hspHi henv
  have env0 : Env u0 seed t3 gd := henv.frame m0 (by unfold Free; rng; omega)
  obtain ⟨u1, k1, c1s, hk1, hc1s, s1, p1, hrem3_1, hub3_1, r1, m1⟩ := a3_strip_run hF8 hFlo hFhi p0 hl0 env0
  have m01 : MemEqOutside [(0x10d0, 0x10e0), (ADDR_UB, ADDR_UB + 0xb8), (F, F + 248)] s u1 := fun a ha => by
    rngat ha; rw [m1 a (by rng <;> omega), m0 a (by rng; omega)]
  have sv1 : sgSaved0 F s u1 := sgSaved0_keep sv0 m1 (by omega) (by unfold ADDR_UB; rng <;> omega)
  have hl1 : HsLocals F u1 gd.pos := hl0.frame (by omega) (r1 .x2 (by decide)) (r1 .x3 (by decide)) (r1 .x4 (by decide))
    m1 (by unfold ADDR_UB; rng <;> omega)
  have env1 : Env u1 seed t3 gd := env0.frame m1 (by unfold Free ADDR_UB; rng <;> omega)
  have rc2_1 : RamCache2 u1 rej ram2 c2 := hrc2.frame m01
    (by unfold ADDR_C2_CNT ADDR_UB; rng <;> omega) (by unfold ADDR_C2 C2_STRIDE ADDR_UB; rng <;> omega)
  have rc1_1 : RamCache1 u1 rej ram1 c1 := hrc1.frame m01
    (by unfold ADDR_C1_CNT ADDR_UB; rng <;> omega) (by unfold ADDR_C1 C1_STRIDE ADDR_UB; rng <;> omega)
  -- Step 1: hs_get_t2_run
  have runT2 := hs_get_t2_run hTree hF8 hFlo hFhi hrej p1 hl1 env1 rc2_1 hub3_1
  unfold htAttemptS
  refine srun (m := (trCyc 2 + msCyc 2 + PC * mTop 2 + trBl 2 + mTop 2 + 40000) +
      ((trCyc 1 + msCyc 1 + PC * mTop 1 + trBl 1 + mTop 1 + 65000) +
       ((trCyc 0 + msCyc 0 + PC * mTop 0 + trBl 0 + mTop 0 + 5000) +
        ((90000000 + msCyc 4 + PC * mTop 4 + BG_BL + 300) + 230500)))) (s0.trans s1) ?_
    (att_step_le hk0 hk1)
  refine (SimRun.bind_flat (m₂ := (trCyc 1 + msCyc 1 + PC * mTop 1 + trBl 1 + mTop 1 + 65000) +
       ((trCyc 0 + msCyc 0 + PC * mTop 0 + trBl 0 + mTop 0 + 5000) +
        ((90000000 + msCyc 4 + PC * mTop 4 + BG_BL + 300) + 230500))) runT2 fun u2 r2 k2 ⟨r2_reg, m2, hk2, hr2⟩ _ => ?_).conseq
    le_rfl (fun _ _ _ h _ => h)
  have m02 : MemEqOutside (htSignMem F) s u2 := fun a ha => by
    unfold htSignMem ADDR_C2_CNT ADDR_C1 C1_STRIDE at ha; rngat ha
    rw [m2 a (by unfold t2Mem ADDR_UB ADDR_DS3 ADDR_SAVED2 ADDR_C2_CNT ADDR_C2 C2_STRIDE; rw [hH, hT2, hL2, hW2, hL3]; rng <;> omega),
      m01 a (by unfold ADDR_UB; rng <;> omega)]
  have sv2 : sgSaved0 F s u2 := sgSaved0_keep sv1 m2 (by omega)
    (by unfold t2Mem ADDR_UB ADDR_DS3 ADDR_SAVED2 MS_STATE MS_TAB_END ADDR_C2_CNT ADDR_C2 C2_STRIDE; rw [hH, hT2, hL2, hW2, hL3]; rng <;> omega)
  have hl2 : HsLocals F u2 gd.pos := hl1.frame (by omega) (r2_reg .x2 (by decide)) (r2_reg .x3 (by decide)) (r2_reg .x4 (by decide))
    m2 (by unfold t2Mem ADDR_UB ADDR_DS3 ADDR_SAVED2 MS_STATE MS_TAB_END ADDR_C2_CNT ADDR_C2 C2_STRIDE; rw [hH, hT2, hL2, hW2, hL3]; rng <;> omega)
  have rc1_2 : RamCache1 u2 rej ram1 c1 := rc1_1.frame m2
    (by unfold t2Mem ADDR_UB ADDR_DS3 ADDR_SAVED2 MS_STATE MS_TAB_END ADDR_C2_CNT ADDR_C2 C2_STRIDE ADDR_C1_CNT; rw [hH, hT2, hL2, hW2, hL3]; rng <;> omega)
    (by unfold t2Mem ADDR_UB ADDR_DS3 ADDR_SAVED2 MS_STATE MS_TAB_END ADDR_C2_CNT ADDR_C2 C2_STRIDE ADDR_C1 C1_STRIDE; rw [hH, hT2, hL2, hW2, hL3]; rng <;> omega)
  cases r2 with
  | inl c =>
      obtain ⟨rfl, p2, u2_10, rc2_2⟩ := hr2
      obtain ⟨uR, sR, pR, rR, x10R, mR⟩ := hs_ret_run hF8 hFhi p2 hsp_eq hgp htp hl2.r2 hl2.r3 hl2.r4 sv2
      refine sdone sR ⟨⟨pR, rR, fun a ha => (mR a).trans (m02 a ha)⟩,
        cost_mono (cost_pre (cost_add hk2 (show Cost ⟨17, 17, 0, 0⟩ 17 0 from ⟨by simp, by simp⟩)))
          (att_cyc_2 hk0 hc1s) att_bl_2,
        by decide, x10R.trans u2_10, ⟨ram2, (rc2_2.frame (rs := []) (fun a _ => mR a) (by simp) (by simp)).cap_mono (by omega) (by omega)⟩,
        ⟨ram1, (rc1_2.frame (rs := []) (fun a _ => mR a) (by simp) (by simp)).cap_mono (by omega) (by omega)⟩⟩
        (Nat.le_add_left _ _)
  | inr t2 =>
      obtain ⟨p2, ⟨ram2', rc2_2⟩, hds3_2, hds3b, hnon2_2, hrem2_2, hpath2_2, hub2_2, hsv2_2⟩ := hr2
      have env2 : Env u2 seed t3 gd := env1.frame m2 (t2Mem_free hFlo hFhi)
      -- Step 2: hs_get_t1_run
      have runT1 := hs_get_t1_run hTree hF8 hFlo hFhi hrej p2 hl2 env2 rc1_2 hub2_2
      refine (SimRun.bind_flat (m₂ := (trCyc 0 + msCyc 0 + PC * mTop 0 + trBl 0 + mTop 0 + 5000) +
          ((90000000 + msCyc 4 + PC * mTop 4 + BG_BL + 300) + 230500)) runT1 fun u3 r1_res k3 ⟨r3_reg, m3, hk3, hr3⟩ _ => ?_).conseq
        le_rfl (fun _ _ _ h _ => h)
      have m03 : MemEqOutside (htSignMem F) s u3 := fun a ha => by
        unfold htSignMem ADDR_C2_CNT ADDR_C1 C1_STRIDE at ha; rngat ha
        rw [m3 a (by unfold t1Mem ADDR_UB ADDR_DS2 ADDR_SAVED1 ADDR_C1_CNT ADDR_C1 C1_STRIDE; rw [hH, hT1, hL1, hW1]; rng <;> omega),
          m02 a (by unfold htSignMem ADDR_C2_CNT ADDR_C1 C1_STRIDE; rng <;> omega)]
      have sv3 : sgSaved0 F s u3 := sgSaved0_keep sv2 m3 (by omega)
        (by unfold t1Mem ADDR_UB ADDR_DS2 ADDR_SAVED1 MS_STATE MS_TAB_END ADDR_C1_CNT ADDR_C1 C1_STRIDE; rw [hH, hT1, hL1, hW1]; rng <;> omega)
      have hl3 : HsLocals F u3 gd.pos := hl2.frame (by omega) (r3_reg .x2 (by decide)) (r3_reg .x3 (by decide)) (r3_reg .x4 (by decide))
        m3 (by unfold t1Mem ADDR_UB ADDR_DS2 ADDR_SAVED1 MS_STATE MS_TAB_END ADDR_C1_CNT ADDR_C1 C1_STRIDE; rw [hH, hT1, hL1, hW1]; rng <;> omega)
      have rc2_3 : RamCache2 u3 (rej + 1) ram2' ((gd.pos.leafAt 3, ⟨t2.pair, t2.dsUp⟩) :: c2) := rc2_2.frame m3
        (by unfold t1Mem ADDR_UB ADDR_DS2 ADDR_SAVED1 MS_STATE MS_TAB_END ADDR_C2_CNT ADDR_C1_CNT ADDR_C1 C1_STRIDE; rw [hH, hT1, hL1, hW1]; rng <;> omega)
        (by unfold t1Mem ADDR_UB ADDR_DS2 ADDR_SAVED1 MS_STATE MS_TAB_END ADDR_C2 C2_STRIDE ADDR_C1_CNT ADDR_C1 C1_STRIDE; rw [hH, hT1, hL1, hW1]; rng <;> omega)
      cases r1_res with
      | inl c =>
          obtain ⟨rfl, p3, u3_10, rc1_3⟩ := hr3
          obtain ⟨uR, sR, pR, rR, x10R, mR⟩ := hs_ret_run hF8 hFhi p3 hsp_eq hgp htp hl3.r2 hl3.r3 hl3.r4 sv3
          refine sdone sR ⟨⟨pR, rR, fun a ha => (mR a).trans (m03 a ha)⟩,
            cost_mono (cost_pre (cost_add hk2 (cost_add hk3 (show Cost ⟨17, 17, 0, 0⟩ 17 0 from ⟨by simp, by simp⟩))))
              (att_cyc_1 hk0 hc1s) att_bl_1,
            by decide, x10R.trans u3_10, ⟨ram2', rc2_3.frame (rs := []) (fun a _ => mR a) (by simp) (by simp)⟩,
            ⟨ram1, (rc1_3.frame (rs := []) (fun a _ => mR a) (by simp) (by simp)).cap_mono (by omega) (by omega)⟩⟩
            (Nat.le_add_left _ _)
      | inr t1 =>
          obtain ⟨p3, ⟨ram1', rc1_3⟩, hds2_3, hds2b, hnon1_3, hrem1_3, hpath1_3, hub1_3, hsv1_3⟩ := hr3
          have env3 : Env u3 seed t3 gd := env2.frame m3 (t1Mem_free hFlo hFhi)
          -- Step 3: hs_t0_run
          have runT0 := hs_t0_run hTree hF8 hFlo hFhi p3 hl3 env3 hub1_3
          refine (SimRun.bind_flat (m₂ := (90000000 + msCyc 4 + PC * mTop 4 + BG_BL + 300) + 230500) runT0 fun u4 r0_res k4 ⟨r4_reg, m4, hk4, hr4⟩ _ => ?_).conseq
            le_rfl (fun _ _ _ h _ => h)
          have m04 : MemEqOutside (htSignMem F) s u4 := fun a ha => by
            unfold htSignMem ADDR_C2_CNT ADDR_C1 C1_STRIDE at ha; rngat ha
            rw [m4 a (by unfold t0Mem ADDR_UB ADDR_DS1 ADDR_SAVED0; rw [hH, hT0, hL0, hW0, hL1]; rng <;> omega),
              m03 a (by unfold htSignMem ADDR_C2_CNT ADDR_C1 C1_STRIDE; rng <;> omega)]
          have sv4 : sgSaved0 F s u4 := sgSaved0_keep sv3 m4 (by omega)
            (by unfold t0Mem ADDR_UB ADDR_DS1 ADDR_SAVED0 MS_STATE MS_TAB_END; rw [hH, hT0, hL0, hW0, hL1]; rng <;> omega)
          have hl4 : HsLocals F u4 gd.pos := hl3.frame (by omega) (r4_reg .x2 (by decide)) (r4_reg .x3 (by decide)) (r4_reg .x4 (by decide))
            m4 (by unfold t0Mem ADDR_UB ADDR_DS1 ADDR_SAVED0 MS_STATE MS_TAB_END; rw [hH, hT0, hL0, hW0, hL1]; rng <;> omega)
          have rc2_4 : RamCache2 u4 (rej + 1) ram2' ((gd.pos.leafAt 3, ⟨t2.pair, t2.dsUp⟩) :: c2) := rc2_3.frame m4
            (by unfold t0Mem ADDR_UB ADDR_DS1 ADDR_SAVED0 MS_STATE MS_TAB_END ADDR_C2_CNT; rw [hH, hT0, hL0, hW0, hL1]; rng <;> omega)
            (by unfold t0Mem ADDR_UB ADDR_DS1 ADDR_SAVED0 MS_STATE MS_TAB_END ADDR_C2 C2_STRIDE; rw [hH, hT0, hL0, hW0, hL1]; rng <;> omega)
          have rc1_4 : RamCache1 u4 (rej + 1) ram1' (((gd.pos.leafAt 3, gd.pos.leafAt 2), ⟨t1.pair, t1.dsUp⟩) :: c1) := rc1_3.frame m4
            (by unfold t0Mem ADDR_UB ADDR_DS1 ADDR_SAVED0 MS_STATE MS_TAB_END ADDR_C1_CNT; rw [hH, hT0, hL0, hW0, hL1]; rng <;> omega)
            (by unfold t0Mem ADDR_UB ADDR_DS1 ADDR_SAVED0 MS_STATE MS_TAB_END ADDR_C1 C1_STRIDE; rw [hH, hT0, hL0, hW0, hL1]; rng <;> omega)
          cases r0_res with
          | inl c =>
              obtain ⟨rfl, p4, u4_10⟩ := hr4
              obtain ⟨uR, sR, pR, rR, x10R, mR⟩ := hs_ret_run hF8 hFhi p4 hsp_eq hgp htp hl4.r2 hl4.r3 hl4.r4 sv4
              refine sdone sR ⟨⟨pR, rR, fun a ha => (mR a).trans (m04 a ha)⟩,
                cost_mono (cost_pre (cost_add hk2 (cost_add hk3 (cost_add hk4 (show Cost ⟨17, 17, 0, 0⟩ 17 0 from ⟨by simp, by simp⟩)))))
                  (att_cyc_0 hk0 hc1s) att_bl_0,
                by decide, x10R.trans u4_10, ⟨ram2', rc2_4.frame (rs := []) (fun a _ => mR a) (by simp) (by simp)⟩,
                ⟨ram1', rc1_4.frame (rs := []) (fun a _ => mR a) (by simp) (by simp)⟩⟩
                (Nat.le_add_left _ _)
          | inr t0 =>
              obtain ⟨p4, hds1_4, hds1b, hnon0_4, hrem0_4, hpath0_4, hub0_4, ⟨sv0_t0, ht0s, hsv0_4⟩⟩ := hr4
              have env4 : Env u4 seed t3 gd := env3.frame m4 (t0Mem_free hFlo hFhi)
              -- Step 4: hs_fts_run
              have runFts := hs_fts_run hBgs hF8 hFlo hFhi p4 hl4 env4 hub0_4
              refine (SimRun.bind_flat (m₂ := 230500) runFts fun u5 rf k5 ⟨r5_reg, m5, hk5, hr5⟩ _ => ?_).conseq
                le_rfl (fun _ _ _ h _ => h)
              have m05 : MemEqOutside (htSignMem F) s u5 := fun a ha => by
                unfold htSignMem ADDR_C2_CNT ADDR_C1 C1_STRIDE at ha; rngat ha
                rw [m5 a (by unfold ftsMem slotA ADDR_UB ADDR_DS0; rw [hL0]; rng <;> omega),
                  m04 a (by unfold htSignMem ADDR_C2_CNT ADDR_C1 C1_STRIDE; rng <;> omega)]
              have sv5 : sgSaved0 F s u5 := sgSaved0_keep sv4 m5 (by omega)
                (by unfold ftsMem slotA ADDR_UB ADDR_DS0 MS_STATE MS_TAB_END; rw [hL0]; rng <;> omega)
              have hl5 : HsLocals F u5 gd.pos := hl4.frame (by omega) (r5_reg .x2 (by decide)) (r5_reg .x3 (by decide)) (r5_reg .x4 (by decide))
                m5 (by unfold ftsMem slotA ADDR_UB ADDR_DS0 MS_STATE MS_TAB_END; rw [hL0]; rng <;> omega)
              cases rf with
              | none =>
                  obtain ⟨p5, u5_10⟩ := hr5
                  have rc2_5 : RamCache2 u5 (rej + 1) ram2' ((gd.pos.leafAt 3, ⟨t2.pair, t2.dsUp⟩) :: c2) := rc2_4.frame m5
                    (by unfold ftsMem slotA ADDR_UB ADDR_DS0 MS_STATE MS_TAB_END ADDR_C2_CNT; rw [hL0]; rng <;> omega)
                    (by unfold ftsMem slotA ADDR_UB ADDR_DS0 MS_STATE MS_TAB_END ADDR_C2 C2_STRIDE; rw [hL0]; rng <;> omega)
                  have rc1_5 : RamCache1 u5 (rej + 1) ram1' (((gd.pos.leafAt 3, gd.pos.leafAt 2), ⟨t1.pair, t1.dsUp⟩) :: c1) := rc1_4.frame m5
                    (by unfold ftsMem slotA ADDR_UB ADDR_DS0 MS_STATE MS_TAB_END ADDR_C1_CNT; rw [hL0]; rng <;> omega)
                    (by unfold ftsMem slotA ADDR_UB ADDR_DS0 MS_STATE MS_TAB_END ADDR_C1 C1_STRIDE; rw [hL0]; rng <;> omega)
                  obtain ⟨uR, sR, pR, rR, x10R, mR⟩ := hs_ret_run hF8 hFhi p5 hsp_eq hgp htp hl5.r2 hl5.r3 hl5.r4 sv5
                  refine sdone sR ⟨⟨pR, rR, fun a ha => (mR a).trans (m05 a ha)⟩,
                    cost_mono (cost_pre (cost_add hk2 (cost_add hk3 (cost_add hk4 (cost_add hk5 (show Cost ⟨17, 17, 0, 0⟩ 17 0 from ⟨by simp, by simp⟩))))))
                      (att_cyc_f hk0 hc1s) att_bl_f,
                    by decide, x10R.trans u5_10, ⟨ram2', rc2_5.frame (rs := []) (fun a _ => mR a) (by simp) (by simp)⟩,
                    ⟨ram1', rc1_5.frame (rs := []) (fun a _ => mR a) (by simp) (by simp)⟩⟩
                    (by decide)
              | some fd =>
                  rcases fd with ⟨f, d0⟩
                  obtain ⟨p5, hfts5, hds0_5, hds0b⟩ := hr5
                  have env5 : Env u5 seed t3 gd := env4.frame m5 (ftsMem_free hFlo hFhi)
                  -- Frame all inputs needed by ht_open_all to u5
                  have hds3_5 : DsAt u5 ADDR_DS3 t2.dsUp (htL 3) :=
                    ((hds3_2.frame m3 (by unfold ADDR_DS3; rw [hL3]; omega) (by unfold t1Mem ADDR_UB ADDR_DS2 ADDR_DS3 ADDR_SAVED1 MS_STATE MS_TAB_END ADDR_C1_CNT ADDR_C1 C1_STRIDE; rw [hH, hT1, hL1, hW1, hL3]; rng <;> omega)).frame
                      m4 (by unfold ADDR_DS3; rw [hL3]; omega) (by unfold t0Mem ADDR_UB ADDR_DS1 ADDR_DS3 ADDR_SAVED0 MS_STATE MS_TAB_END; rw [hH, hT0, hL0, hW0, hL1, hL3]; rng <;> omega)).frame
                      m5 (by unfold ADDR_DS3; rw [hL3]; omega) (by unfold ftsMem slotA ADDR_UB ADDR_DS0 ADDR_DS3 MS_STATE MS_TAB_END; rw [hL0, hL3]; rng <;> omega)
                  have hds2_5 : DsAt u5 ADDR_DS2 t1.dsUp (htL 2) :=
                    (hds2_3.frame m4 (by unfold ADDR_DS2; rw [hL2]; omega) (by unfold t0Mem ADDR_UB ADDR_DS1 ADDR_DS2 ADDR_SAVED0 MS_STATE MS_TAB_END; rw [hH, hT0, hL0, hW0, hL1, hL2]; rng <;> omega)).frame
                      m5 (by unfold ADDR_DS2; rw [hL2]; omega) (by unfold ftsMem slotA ADDR_UB ADDR_DS0 ADDR_DS2 MS_STATE MS_TAB_END; rw [hL0, hL2]; rng <;> omega)
                  have hds1_5 : DsAt u5 ADDR_DS1 t0.dsUp (htL 1) :=
                    hds1_4.frame m5 (by unfold ADDR_DS1; rw [hL1]; omega) (by unfold ftsMem slotA ADDR_UB ADDR_DS0 ADDR_DS1 MS_STATE MS_TAB_END; rw [hL0, hL1]; rng <;> omega)
                  have hrem3_5 := w2_frame (by decide) m5 (w2_frame (by decide) m4 (w2_frame (by decide) m3 (w2_frame (by decide) m2 hrem3_1
                    (by unfold ADDR_CARRY t2Mem ADDR_UB ADDR_DS3 ADDR_SAVED2 MS_STATE MS_TAB_END ADDR_C2_CNT ADDR_C2 C2_STRIDE; rw [hH, hT2, hL2, hW2, hL3]; simp only [BitVec.toNat_ofNat]; rng <;> omega))
                    (by unfold ADDR_CARRY t1Mem ADDR_UB ADDR_DS2 ADDR_SAVED1 MS_STATE MS_TAB_END ADDR_C1_CNT ADDR_C1 C1_STRIDE; rw [hH, hT1, hL1, hW1]; simp only [BitVec.toNat_ofNat]; rng <;> omega))
                    (by unfold ADDR_CARRY t0Mem ADDR_UB ADDR_DS1 ADDR_SAVED0 MS_STATE MS_TAB_END; rw [hH, hT0, hL0, hW0, hL1]; simp only [BitVec.toNat_ofNat]; rng <;> omega))
                    (by unfold ADDR_CARRY ftsMem slotA ADDR_UB ADDR_DS0 MS_STATE MS_TAB_END; rw [hL0]; simp only [BitVec.toNat_ofNat]; rng <;> omega)
                  have hrem2_5 := w2_frame (by decide) m5 (w2_frame (by decide) m4 (w2_frame (by decide) m3 hrem2_2
                    (by unfold ADDR_CARRY t1Mem ADDR_UB ADDR_DS2 ADDR_SAVED1 MS_STATE MS_TAB_END ADDR_C1_CNT ADDR_C1 C1_STRIDE; rw [hH, hT1, hL1, hW1]; simp only [BitVec.toNat_ofNat]; rng <;> omega))
                    (by unfold ADDR_CARRY t0Mem ADDR_UB ADDR_DS1 ADDR_SAVED0 MS_STATE MS_TAB_END; rw [hH, hT0, hL0, hW0, hL1]; simp only [BitVec.toNat_ofNat]; rng <;> omega))
                    (by unfold ADDR_CARRY ftsMem slotA ADDR_UB ADDR_DS0 MS_STATE MS_TAB_END; rw [hL0]; simp only [BitVec.toNat_ofNat]; rng <;> omega)
                  have hrem1_5 := w2_frame (by decide) m5 (w2_frame (by decide) m4 hrem1_3
                    (by unfold ADDR_CARRY t0Mem ADDR_UB ADDR_DS1 ADDR_SAVED0 MS_STATE MS_TAB_END; rw [hH, hT0, hL0, hW0, hL1]; simp only [BitVec.toNat_ofNat]; rng <;> omega))
                    (by unfold ADDR_CARRY ftsMem slotA ADDR_UB ADDR_DS0 MS_STATE MS_TAB_END; rw [hL0]; simp only [BitVec.toNat_ofNat]; rng <;> omega)
                  have hrem0_5 := w2_frame (by decide) m5 hrem0_4
                    (by unfold ADDR_CARRY ftsMem slotA ADDR_UB ADDR_DS0 MS_STATE MS_TAB_END; rw [hL0]; simp only [BitVec.toNat_ofNat]; rng <;> omega)
                  have hnon2_5 : NonceAt u5 2 (authPath 2 (gd.pos.leafAt 2) t2.pair).2 := by
                    unfold NonceAt; rw [show ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (4 + 2)) = BitVec.ofNat 64 0x1a30 from rfl]
                    exact (fr m5 (by decide) (by unfold ftsMem slotA ADDR_UB ADDR_DS0 MS_STATE MS_TAB_END; rw [hL0]; rng <;> omega)).trans
                      ((fr m4 (by decide) (by unfold t0Mem ADDR_UB ADDR_DS1 ADDR_SAVED0 MS_STATE MS_TAB_END; rw [hH, hT0, hL0, hW0, hL1]; rng <;> omega)).trans
                        ((fr m3 (by decide) (by unfold t1Mem ADDR_UB ADDR_DS2 ADDR_SAVED1 MS_STATE MS_TAB_END ADDR_C1_CNT ADDR_C1 C1_STRIDE; rw [hH, hT1, hL1, hW1]; rng <;> omega)).trans hnon2_2))
                  have hnon1_5 : NonceAt u5 1 (authPath 1 (gd.pos.leafAt 1) t1.pair).2 := by
                    unfold NonceAt; rw [show ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (4 + 1)) = BitVec.ofNat 64 0x1a28 from rfl]
                    exact (fr m5 (by decide) (by unfold ftsMem slotA ADDR_UB ADDR_DS0 MS_STATE MS_TAB_END; rw [hL0]; rng <;> omega)).trans
                      ((fr m4 (by decide) (by unfold t0Mem ADDR_UB ADDR_DS1 ADDR_SAVED0 MS_STATE MS_TAB_END; rw [hH, hT0, hL0, hW0, hL1]; rng <;> omega)).trans hnon1_3)
                  have hnon0_5 : NonceAt u5 0 (authPath 0 (gd.pos.leafAt 0) t0.pair).2 := by
                    unfold NonceAt; rw [show ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (4 + 0)) = BitVec.ofNat 64 0x1a20 from rfl]
                    exact (fr m5 (by decide) (by unfold ftsMem slotA ADDR_UB ADDR_DS0 MS_STATE MS_TAB_END; rw [hL0]; rng <;> omega)).trans hnon0_4
                  have hlay01 : laySlot gd.pos 1 = laySlot gd.pos 0 + nP gd.pos 0 := (pos_nums gd.pos (l := 0) (by decide)).2.2.2.2.2.2.2.1 (by decide)
                  have hlay12 : laySlot gd.pos 2 = laySlot gd.pos 1 + nP gd.pos 1 := (pos_nums gd.pos (l := 1) (by decide)).2.2.2.2.2.2.2.1 (by decide)
                  have hl0_u : laySlot gd.pos 0 = gd.pos.uLog := rfl
                  have hpath2_5 : ∀ j < nP gd.pos 2, NodeAt u5 (BitVec.ofNat 64 (mnodeA (laySlot gd.pos 2 + j))) ((authPath 2 (gd.pos.leafAt 2) t2.pair).1.getD (j + 1) 0) := fun j hj =>
                    node_frame m5 (node_frame m4 (node_frame m3 (hpath2_2 j hj)
                      (by unfold mnodeA pEnd at *; omega) (by unfold t1Mem ADDR_UB ADDR_DS2 ADDR_SAVED1 MS_STATE MS_TAB_END ADDR_C1_CNT ADDR_C1 C1_STRIDE mnodeA pEnd at *; rw [hH, hT1, hL1, hW1]; rng <;> omega))
                      (by unfold mnodeA pEnd at *; omega) (by unfold t0Mem ADDR_UB ADDR_DS1 ADDR_SAVED0 MS_STATE MS_TAB_END mnodeA pEnd at *; rw [hH, hT0, hL0, hW0, hL1]; rng <;> omega))
                      (by unfold mnodeA pEnd at *; omega) (by unfold ftsMem slotA ADDR_UB ADDR_DS0 MS_STATE MS_TAB_END mnodeA pEnd at *; rw [hL0]; rng <;> omega)
                  have hpath1_5 : ∀ j < nP gd.pos 1, NodeAt u5 (BitVec.ofNat 64 (mnodeA (laySlot gd.pos 1 + j))) ((authPath 1 (gd.pos.leafAt 1) t1.pair).1.getD (j + 1) 0) := fun j hj =>
                    node_frame m5 (node_frame m4 (hpath1_3 j hj)
                      (by unfold mnodeA pEnd at *; omega) (by unfold t0Mem ADDR_UB ADDR_DS1 ADDR_SAVED0 MS_STATE MS_TAB_END mnodeA pEnd at *; rw [hH, hT0, hL0, hW0, hL1]; rng <;> omega))
                      (by unfold mnodeA pEnd at *; omega) (by unfold ftsMem slotA ADDR_UB ADDR_DS0 MS_STATE MS_TAB_END mnodeA pEnd at *; rw [hL0]; rng <;> omega)
                  have hpath0_5 : ∀ j < nP gd.pos 0, NodeAt u5 (BitVec.ofNat 64 (mnodeA (laySlot gd.pos 0 + j))) ((authPath 0 (gd.pos.leafAt 0) t0.pair).1.getD (j + 1) 0) := fun j hj =>
                    node_frame m5 (hpath0_4 j hj)
                      (by unfold mnodeA pEnd at *; omega) (by unfold ftsMem slotA ADDR_UB ADDR_DS0 MS_STATE MS_TAB_END mnodeA pEnd at *; rw [hL0]; rng <;> omega)
                  have hsv2_5 : match t2.saved with
                      | none => u5.getMem (BitVec.ofNat 64 (F + 104)) = 0#64
                      | some sv => u5.getMem (BitVec.ofNat 64 (F + 104)) = 1#64 ∧ SavedAt u5 (BitVec.ofNat 64 ADDR_SAVED2) 2 sv := by
                    cases hts2 : t2.saved with
                    | none =>
                      rw [hts2] at hsv2_2
                      exact (fr m5 (by omega) (by unfold ftsMem slotA ADDR_UB ADDR_DS0 MS_STATE MS_TAB_END; rw [hL0]; rng <;> omega)).trans
                        ((fr m4 (by omega) (by unfold t0Mem ADDR_UB ADDR_DS1 ADDR_SAVED0 MS_STATE MS_TAB_END; rw [hH, hT0, hL0, hW0, hL1]; rng <;> omega)).trans
                          ((fr m3 (by omega) (by unfold t1Mem ADDR_UB ADDR_DS2 ADDR_SAVED1 MS_STATE MS_TAB_END ADDR_C1_CNT ADDR_C1 C1_STRIDE; rw [hH, hT1, hL1, hW1]; rng <;> omega)).trans hsv2_2))
                    | some sv =>
                      rw [hts2] at hsv2_2
                      exact ⟨(fr m5 (by omega) (by unfold ftsMem slotA ADDR_UB ADDR_DS0 MS_STATE MS_TAB_END; rw [hL0]; rng <;> omega)).trans
                          ((fr m4 (by omega) (by unfold t0Mem ADDR_UB ADDR_DS1 ADDR_SAVED0 MS_STATE MS_TAB_END; rw [hH, hT0, hL0, hW0, hL1]; rng <;> omega)).trans
                            ((fr m3 (by omega) (by unfold t1Mem ADDR_UB ADDR_DS2 ADDR_SAVED1 MS_STATE MS_TAB_END ADDR_C1_CNT ADDR_C1 C1_STRIDE; rw [hH, hT1, hL1, hW1]; rng <;> omega)).trans hsv2_2.1)),
                        SavedAt.frame (by decide) m5 (SavedAt.frame (by decide) m4 (SavedAt.frame (by decide) m3 hsv2_2.2 (by decide)
                          (by unfold t1Mem ADDR_UB ADDR_DS2 ADDR_SAVED1 ADDR_SAVED2 MS_STATE MS_TAB_END ADDR_C1_CNT ADDR_C1 C1_STRIDE; rw [hH, hT1, hL1, hW1, hL2, hW2]; rng <;> omega))
                          (by decide) (by unfold t0Mem ADDR_UB ADDR_DS1 ADDR_SAVED0 ADDR_SAVED2 MS_STATE MS_TAB_END; rw [hH, hT0, hL0, hW0, hL1, hL2, hW2]; rng <;> omega))
                          (by decide) (by unfold ftsMem slotA ADDR_UB ADDR_DS0 ADDR_SAVED2 MS_STATE MS_TAB_END; rw [hL0, hL2, hW2]; rng <;> omega)⟩
                  have hsv1_5 : match t1.saved with
                      | none => u5.getMem (BitVec.ofNat 64 (F + 112)) = 0#64
                      | some sv => u5.getMem (BitVec.ofNat 64 (F + 112)) = 1#64 ∧ SavedAt u5 (BitVec.ofNat 64 ADDR_SAVED1) 1 sv := by
                    cases hts1 : t1.saved with
                    | none =>
                      rw [hts1] at hsv1_3
                      exact (fr m5 (by omega) (by unfold ftsMem slotA ADDR_UB ADDR_DS0 MS_STATE MS_TAB_END; rw [hL0]; rng <;> omega)).trans
                        ((fr m4 (by omega) (by unfold t0Mem ADDR_UB ADDR_DS1 ADDR_SAVED0 MS_STATE MS_TAB_END; rw [hH, hT0, hL0, hW0, hL1]; rng <;> omega)).trans hsv1_3)
                    | some sv =>
                      rw [hts1] at hsv1_3
                      exact ⟨(fr m5 (by omega) (by unfold ftsMem slotA ADDR_UB ADDR_DS0 MS_STATE MS_TAB_END; rw [hL0]; rng <;> omega)).trans
                          ((fr m4 (by omega) (by unfold t0Mem ADDR_UB ADDR_DS1 ADDR_SAVED0 MS_STATE MS_TAB_END; rw [hH, hT0, hL0, hW0, hL1]; rng <;> omega)).trans hsv1_3.1),
                        SavedAt.frame (by decide) m5 (SavedAt.frame (by decide) m4 hsv1_3.2 (by decide)
                          (by unfold t0Mem ADDR_UB ADDR_DS1 ADDR_SAVED0 ADDR_SAVED1 MS_STATE MS_TAB_END; rw [hH, hT0, hL0, hW0, hL1, hW1]; rng <;> omega))
                          (by decide) (by unfold ftsMem slotA ADDR_UB ADDR_DS0 ADDR_SAVED1 MS_STATE MS_TAB_END; rw [hL0, hL1, hW1]; rng <;> omega)⟩
                  have hsv0_5 : SavedAt u5 (BitVec.ofNat 64 ADDR_SAVED0) 0 sv0_t0 :=
                    SavedAt.frame (by decide) m5 hsv0_4 (by decide)
                      (by unfold ftsMem slotA ADDR_UB ADDR_DS0 ADDR_SAVED0 MS_STATE MS_TAB_END; rw [hL0, hW0]; rng <;> omega)
                  -- Step 5: ht_open_all (304..476)
                  have runOpen := ht_open_all hF8 hFlo hFhi p5 hl5 env5 hds3_5 hds3b hds2_5 hds2b hds1_5 hds1b hds0_5 hds0b
                    hrem3_5 hrem2_5 hrem1_5 hrem0_5 hnon2_5 hnon1_5 hnon0_5 hpath2_5 hpath1_5 hpath0_5 hfts5 hsv2_5 hsv1_5 ht0s hsv0_5
                  refine (runOpen.then_steps_var (M := 100) ?_).conseq (by decide) (fun _ _ _ h _ => h)
                  rintro u6 res k6 ⟨p6, u6_10, r6_reg, m6, hk6, hres6⟩ _
                  have sv6 : sgSaved0 F s u6 := sgSaved0_keep sv5 m6 (by omega) (by unfold slotA; rng <;> omega)
                  have hl6_2 : u6.getReg .x2 = BitVec.ofNat 64 F := (r6_reg .x2 (by decide)).trans hl5.r2
                  have hl6_3 : u6.getReg .x3 = 0x1000#64 := (r6_reg .x3 (by decide)).trans hl5.r3
                  have hl6_4 : u6.getReg .x4 = 0x1000000#64 := (r6_reg .x4 (by decide)).trans hl5.r4
                  obtain ⟨uR, sR, pR, rR, x10R, mR⟩ := hs_ret_run hF8 hFhi p6 hsp_eq hgp htp hl6_2 hl6_3 hl6_4 sv6
                  refine ⟨17, 17, uR, by decide, sR, ⟨pR, rR, fun a ha => ?_⟩, ?_, ?_⟩
                  · unfold htSignMem ADDR_C2_CNT ADDR_C1 C1_STRIDE at ha; rngat ha
                    rw [mR, m6 a (by unfold slotA; rng <;> omega), m05 a (by unfold htSignMem ADDR_C2_CNT ADDR_C1 C1_STRIDE; rng <;> omega)]
                  · exact cost_mono (cost_pre (cost_add hk2 (cost_add hk3 (cost_add hk4 (cost_add hk5 (cost_add hk6 (show Cost ⟨17, 17, 0, 0⟩ 17 0 from ⟨by simp, by simp⟩)))))))
                      (att_cyc_ok hk0 hc1s) att_bl_sum
                  · cases res with
                    | inl _ => exact hres6.elim
                    | inr fos =>
                        rcases fos with ⟨f', os⟩
                        obtain ⟨rfl, hosLen, hfts6, hlay6⟩ := hres6
                        refine ⟨x10R.trans u6_10, hosLen, ?_, fun l hl => ?_⟩
                        · exact ⟨⟨(mR _).trans hfts6.guard.1, (mR _).trans hfts6.guard.2.1, (mR _).trans hfts6.guard.2.2⟩,
                            fun i hi => ⟨(mR _).trans (hfts6.edges i hi).1, (mR _).trans (hfts6.edges i hi).2.1, (mR _).trans (hfts6.edges i hi).2.2⟩,
                            fun k hk => ⟨(mR _).trans (hfts6.path k hk).1, (mR _).trans (hfts6.path k hk).2.1, (mR _).trans (hfts6.path k hk).2.2⟩,
                            by unfold NonceAt; rw [mR]; exact hfts6.nonce⟩
                        · have hL := hlay6 l hl
                          exact ⟨(mR _).trans hL.ctr, by unfold NonceAt; rw [mR]; exact hL.nonce,
                            ⟨(mR _).trans hL.rem.1, (mR _).trans hL.rem.2⟩,
                            fun c hc => ⟨(mR _).trans (hL.chains c hc).1, (mR _).trans (hL.chains c hc).2.1, (mR _).trans (hL.chains c hc).2.2⟩,
                            fun j hj => ⟨(mR _).trans (hL.path j hj).1, (mR _).trans (hL.path j hj).2.1, (mR _).trans (hL.path j hj).2.2⟩⟩

end ShrincsGolfCandidate.S2769.Machine.HtS
