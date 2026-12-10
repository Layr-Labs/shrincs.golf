import ShrincsGolfCandidate.Match.Machine.FtsSignL0

/-! # `bgs_sign`: the whole routine

`bgsSign_spec`: `BgsSpec` from the specs of `ms_search` (`MsFtsUSpec`) and `bgs_build_owner`.
 -/

namespace ShrincsGolfCandidate.S2769.Machine.FtsSignP

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

theorem eEnd15 : eEnd 15 = 46 := by decide
theorem sums : rF 12000 15 + 81000 ≤ 90000000 ∧ rK 15 + 81000 ≤ 90000000 ∧ rB ownB 15 + 1120 + (mTop 4 + 81060) ≤ BGS_BL := by decide +kernel
theorem hard_le : (ftsShape 4).hard ≤ 81060 ∧ (ftsShape 5).hard ≤ 81060 ∧ (ftsShape 6).hard ≤ 81060 := by decide +kernel
theorem log2_tab : ∀ u < 7, ∀ i < 128, 2 ^ u ≤ i → i < 2 * 2 ^ u → Nat.log2 i = u := by decide +kernel

theorem route_add {n o : Nat} : route n (2 ^ n + o) = route n o := by
  unfold route
  refine List.map_congr_left fun i hi => ?_
  have hi : i < n := by simpa using hi
  exact Nat.testBit_two_pow_add_gt hi o

/-- What `bgs_sign` returns. -/
abbrev outV (t : MachineState) (gd : GoodDigest) (r : Option (FtsOut × Pre × List Nat)) : Prop :=
  match r with
  | none => t.getReg .x16 = 0#64
  | some (f, s0, d0) => t.getReg .x16 = 1#64 ∧ NodeRegs t .x10 .x11 .x12 f.top.1 ∧ NodeRegs t .x13 .x14 .x15 f.top.2 ∧
      FtsInMem t gd f ∧ L0PrepOut t gd.pos s0 d0

/-- Arguments of `bgs_ms_hook` / `ms_search`, from the state after the rounds. -/
theorem runI (u : MachineState) (hpc : u.pc = bsP 43) (hgp : u.getReg .x3 = 0x1000#64) (gd : GoodDigest) (h8 : u.getReg .x8 = BitVec.ofNat 64 0xa8000) (h18 : u.getReg .x18 = BitVec.ofNat 64 (gd.owner 0))
    (h21 : u.getReg .x21 = BitVec.ofNat 64 gd.pos.U) (hL : u.getMem (BitVec.ofNat 64 0x1118) = BitVec.ofNat 64 gd.pos.uLog)
    (hp : u.getMem (BitVec.ofNat 64 0x10e0) = BitVec.ofNat 64 gd.pos.nat) :
    ∃ w, Steps signImage u 15 15 w ∧ w.pc = SG_PC_bgs_ms_hook ∧ w.getReg .x1 = bsP 58 ∧ w.getReg .x10 = BitVec.ofNat 64 (RO_MS + 640 * gd.pos.uLog) ∧
      w.getReg .x11 = BitVec.ofNat 64 (0xa8000 - 64 * 2 ^ gd.pos.uLog) ∧ w.getReg .x23 = BitVec.ofNat 64 (0xa8000 - 64 * 2 ^ gd.pos.uLog) ∧
      w.getReg .x12 = BitVec.ofNat 64 gd.pos.nat ∧ w.getReg .x18 = BitVec.ofNat 64 (2 ^ gd.pos.uLog + gd.owner 0) ∧
      RegsPreserved (.x18 :: .x23 :: .x24 :: callerClob) u w ∧ ∀ a, w.getMem a = u.getMem a := by
  have hU := uLog_mem gd.pos
  have eh : u.getReg .x8 - u.getReg .x21 <<< 6 = BitVec.ofNat 64 (0xa8000 - 64 * 2 ^ gd.pos.uLog) := by
    rw [h8, h21, HTPos.U]; rcases hU with h | h | h <;> rw [h] <;> decide
  have hb : bI.res.obligs u := by
    simp only [Result.obligs, bI.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hgp]; decide
  refine ⟨_, symRun_sound bI (bsAt 43 15 (by decide)) u hpc hb, rfl, rfl, ?_, eh, eh,
    by change u.getMem (u.getReg .x3 + 224#64) = _; rw [hgp, show (0x1000#64 : Word) + 224#64 = BitVec.ofNat 64 0x10e0 by decide]; exact hp,
    ?_, SymState.regsPreserved rfl u _, fun _ => rfl⟩
  · simp only [Result.toState_getReg, bI.res, RegFile.get, E.eval, BinOp.eval, hgp,
      show (0x1000#64 : Word) + 280#64 = BitVec.ofNat 64 0x1118 by decide, hL]
    rcases hU with h | h | h <;> rw [h] <;> decide
  · change u.getReg .x18 + u.getReg .x21 = _
    rw [h18, h21, bv_ofNat_add, Nat.add_comm]; rfl

theorem pos_nat_lt (p : HTPos) : p.nat < 2 ^ 40 := by
  have h0 : p.lf0.val < 512 := p.lf0.isLt
  have h1 : p.lf1.val < 960 := p.lf1.isLt
  have h2 : p.lf2.val < 512 := p.lf2.isLt
  have h3 : p.lf3.val < 416 := p.lf3.isLt
  unfold HTPos.nat; omega
theorem cyc_eq {L : Nat} (h : L = 4 ∨ L = 5 ∨ L = 6) : msCyc L = msCyc 4 := by rcases h with rfl | rfl | rfl <;> rfl

theorem sum_fuel {A M : Nat} (h : A + 81000 ≤ 90000000) :
    16 + A + (15 + (78020 + (M + PC * mTop 4 + (mTop 4 + 81060) + 120))) ≤ 90000000 + M + PC * mTop 4 + BGS_BL := by
  have h1 : 16 + 15 + 78020 + (mTop 4 + 81060) + 120 ≤ 81000 + BGS_BL := by decide
  calc 16 + A + (15 + (78020 + (M + PC * mTop 4 + (mTop 4 + 81060) + 120)))
      = A + (16 + 15 + 78020 + (mTop 4 + 81060) + 120) + M + PC * mTop 4 := by ring
    _ ≤ A + (81000 + BGS_BL) + M + PC * mTop 4 := by gcongr
    _ = (A + 81000) + M + PC * mTop 4 + BGS_BL := by ring
    _ ≤ 90000000 + M + PC * mTop 4 + BGS_BL := by gcongr
theorem sum_cyc {A M : Nat} (h : A + 81000 ≤ 90000000) :
    16 + A + (80020 + (M + PC * mTop 4) + 200) ≤ 90000000 + M + PC * mTop 4 := by
  generalize mTop 4 = T at *; generalize PC = P at *; omega
theorem sum_bl {A : Nat} (h : A + 1120 + (mTop 4 + 81060) ≤ BGS_BL) : 0 + A + (1120 + (mTop 4 + 81060)) ≤ BGS_BL := by
  simpa only [Nat.zero_add, Nat.add_assoc] using h

attribute [local irreducible] rF rK rB msCyc

theorem bgsSign_spec (hM : MsFtsUSpec) (hO : OwnerSpec 12000 ownB) : BgsSpec := by
  intro s seed gd hpc hro htab hgd hseed hdp hsp hhi hgp htp
  obtain ⟨e1, e2, e3⟩ := hsp.ok
  have e4 : 14245888 + 320 ≤ (s.getReg .x2).toNat := hsp.2.1
  have e5 : (s.getReg .x2).toNat ≤ 0xffe8f0 := hhi
  have hM64 : MEMORY_BYTES < 2 ^ 64 := by decide
  have hMB : 0xfffa70 ≤ MEMORY_BYTES := by decide
  obtain ⟨t1, s1, p1, a2, a8, a9, a22, r1, m1, v1⟩ := runP s hpc ⟨e1, by omega, e3⟩
  obtain ⟨q, hq⟩ : ∃ q, q + 80 = (s.getReg .x2).toNat := ⟨_, Nat.sub_add_cancel (by omega)⟩
  have eqq : (s.getReg .x2).toNat - 80 = q := by omega
  rw [eqq] at a2 m1 v1
  rw [← hq] at m1
  have a2n : (t1.getReg .x2).toNat = q := by rw [a2]; exact bv_ofNat_toNat_of_lt (by omega)
  have near : ∀ n w, n + w < q ∨ q + 80 ≤ n → ∀ x ∈ [(q, q + 80)], n + w < x.1 ∨ x.2 ≤ n := fun n w h => by simpa using h
  have hlo : (0xffe8f0 : Nat) ≤ RODATA_LO := by decide
  have h2 := SimRun.steps_then s1 (allRounds hO (seed := seed) (gd := gd) 14 (by decide) t1 0xa0000 0xa8000 [] ⟨p1,
    ro_frame m1 (fun n hn => near n 0 (by omega)) hro, dig_frame m1 (fun n a b c => near n 0 (by omega)) hgd, seed_frame m1 (near 0x10 8 (by omega)) hseed, Or.inl rfl,
    ⟨by rw [a2n]; omega, by rw [a2n]; omega, by rw [a2n]; omega⟩, by rw [a2n]; omega, (r1 _ (by decide)).trans hgp, (r1 _ (by decide)).trans htp, a8, a9, a22⟩ (Or.inl ⟨rfl, rfl⟩))
  let fin := fun (x : List (Node × Node) × Node × List Node) (s0 : Pre) (y : Option ((VT × VT) × BitVec 256)) =>
    y.map fun (p, a) =>
      let o := openPair p (route gd.pos.uLog (gd.owner 0))
      ((⟨nodesOf p, x.2.1, x.2.2, o.1, o.2⟩ : FtsOut), s0, (decodeHWotsTarget 0 (auth0Strip 0 s0.nd).2 a).getD [])
  have e : ftsSignU fullUP seed gd = ftsRoundsM seed gd 15 [] >>= fun x => sib0M seed gd.pos >>= fun s0 =>
      fin x s0 <$> fullUP (upCtx (ftsCtx gd.pos.nat x.1) gd.pos.uLog 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0))
        (accU (skipOK 0) 0 (auth0Strip 0 s0.nd).2) (ftsShape gd.pos.uLog) gd.pos.uLog := by
    rw [ftsSignU]
    refine bind_congr fun x => bind_congr fun s0 => ?_
    rw [map_eq_bind_pure_comp]; rfl
  rw [e]
  have hown : gd.owner 0 < 2 ^ gd.pos.uLog := owner_lt gd (r := 0) (by decide)
  have hU := uLog_mem gd.pos
  have hpos : gd.pos.nat < 2 ^ 40 := pos_nat_lt gd.pos
  obtain ⟨L, hL⟩ : ∃ L, L = gd.pos.uLog := ⟨_, rfl⟩
  have hfull : full (ftsShape L) L = true := by rcases hU with h | h | h <;> rw [hL, h] <;> first | exact full_fts.1 | exact full_fts.2.1 | exact full_fts.2.2
  have hhard : (ftsShape L).hard ≤ 81060 := by rcases hU with h | h | h <;> rw [hL, h] <;> first | exact hard_le.1 | exact hard_le.2.1 | exact hard_le.2.2
  have hcyc : msCyc L = msCyc 4 := cyc_eq (hL ▸ hU)
  have htip : tip0 L = 2 ^ L := if_neg (by omega)
  have h64 : 16 ≤ 2 ^ L ∧ 2 ^ L ≤ 64 ∧ 2 ^ L % 16 = 0 := by rcases hU with h | h | h <;> rw [hL, h] <;> decide
  rw [← hL] at hown hU
  have h3 := h2.bind (ideal₂ := fun x => sib0M seed gd.pos >>= fun s0 =>
      fin x s0 <$> fullUP (upCtx (ftsCtx gd.pos.nat x.1) gd.pos.uLog 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0))
        (accU (skipOK 0) 0 (auth0Strip 0 s0.nd).2) (ftsShape gd.pos.uLog) gd.pos.uLog)
    (m₂ := 15 + (78020 + (msCyc 4 + PC * mTop 4 + (mTop 4 + 81060) + 120)))
    (P₂ := fun _ _ _ t o c => Ret s t callerClob (bgsMem s gd) ∧ Cost c (80020 + (msCyc 4 + PC * mTop 4) + 200) (1120 + (mTop 4 + 81060)) ∧ outV t gd o) (by
    rintro u x c ⟨c', ⟨⟨pu, u8, nu, lu, u18, u21, ru, mu, gu, _, du⟩, _⟩, _, rfl⟩ _
    rw [if_pos (by decide)] at u8 nu
    rw [a2n, eEnd15, show gSlot (14 + 1 - 1) = 1 from rfl] at mu
    have hsa : slotA 0 = 0x2000 ∧ slotA 47 = 0x25e0 ∧ slotA (1 + 0) = 0x2020 ∧ slotA (1 + 46) = 0x25e0 ∧ slotA 1 = 0x2020 := by decide
    have mm : ∀ n, n < 2 ^ 64 → n + 0 < 0x1000 ∨ 0x1060 ≤ n → n + 0 < 0x1240 ∨ 0x1260 ≤ n →
        n < 0x2000 ∨ (0x25e0 ≤ n ∧ n < 0x4500) ∨ (0x4540 ≤ n ∧ n < 0x5c200) ∨ (0x5c600 ≤ n ∧ n < 0xa0000) ∨ (0xb0000 ≤ n ∧ n < q - 144) ∨ q + 80 ≤ n →
        u.getMem (BitVec.ofNat 64 n) = s.getMem (BitVec.ofNat 64 n) := fun n h a b c =>
      (getMem_frame mu h (rdR_out (w := 0) a b (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))).trans (getMem_frame m1 h (near n 0 (by omega)))
    have u3 : u.getReg .x3 = 0x1000#64 := (ru _ (by decide)).trans ((r1 _ (by decide)).trans hgp)
    have u4 : u.getReg .x4 = 0x4000#64 := (ru _ (by decide)).trans ((r1 _ (by decide)).trans htp)
    obtain ⟨w, s2, pw, wx1, w10, w11, w23, w12, w18, r2, m2⟩ := runI u pu u3 gd u8 u18 u21 ((mm 0x1118 (by decide) (by decide) (by decide) (Or.inl (by decide))).trans hgd.uLog)
      ((mm 0x10e0 (by decide) (by decide) (by decide) (Or.inl (by decide))).trans hgd.pos)
    rw [← hL] at w10 w11 w23 w18 ⊢
    obtain ⟨hp, ehp⟩ : ∃ hp, hp = 0xa8000 - 64 * 2 ^ L := ⟨_, rfl⟩
    rw [← ehp] at w11 w23
    have w2 : w.getReg .x2 = BitVec.ofNat 64 q := by rw [r2 _ (by decide), ru _ (by decide)]; exact a2
    have w2n : (w.getReg .x2).toNat = q := by rw [w2]; exact bv_ofNat_toNat_of_lt (by omega)
    have hpn : (BitVec.ofNat 64 hp).toNat = hp := bv_ofNat_toNat_of_lt (by omega)
    have tbn : (BitVec.ofNat 64 (RO_MS + 640 * L)).toNat = 0xffe8f0 + 640 * L := bv_ofNat_toNat_of_lt (by simp only [RO_MS]; omega)
    have hMS : MS_STATE = 0x110000 := rfl
    have hro_w : RodataAt w := fun i hi => by
      rw [m2, ← hro i hi]; exact mm _ (by unfold RODATA_LO; omega) (by unfold RODATA_LO; omega) (by unfold RODATA_LO; omega) (by unfold RODATA_LO; omega)
    have hgd_w : DigestInMem w gd := dig_frame (frame_of_eq m2) (by simp)
      (dig_frame mu (fun n h1 h2 h3 => rdR_out (w := 0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        (dig_frame m1 (fun n _ _ _ => near n 0 (by omega)) hgd))
    have hsd_w : SkSeedInMem w seed := seed_frame (frame_of_eq m2) (by simp)
      (seed_frame mu (rdR_out (w := 8) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by decide) (by decide))
        (seed_frame m1 (near 0x10 8 (by omega)) hseed))
    have hhk := bgsMsHook_spec w seed gd pw ((r2 _ (by decide)).trans u3) ((r2 _ (by decide)).trans u4) hro_w hgd_w hsd_w ⟨by rw [w2n]; omega, by rw [w2n]; simp only [MS_TAB_END]; omega, by rw [w2n]; omega⟩ (by rw [w2n]; omega)
    refine (SimRun.steps_then s2 (SimRun.bind_flat (m₂ := msCyc 4 + PC * mTop 4 + (mTop 4 + 81060) + 120)
      (Q := fun t o c => Ret s t callerClob (bgsMem s gd) ∧ Cost c (80020 + (msCyc 4 + PC * mTop 4) + 184) (1120 + (mTop 4 + 81060)) ∧ outV t gd o)
      hhk fun w1 s0 c_hk ⟨pw1, r_hk, m_hk, hc_hk, hlf0, hmer0, hnd0, hco0, hrem0, hctr0, hub0⟩ _ => ?_)).conseq le_rfl ?_
    · rw [hookR, stk, w2n] at m_hk
      have hk_out : ∀ n w0, n + w0 < 0x1000 ∨ 0x1060 ≤ n → n + w0 < 0x1070 ∨ 0x1078 ≤ n → n + w0 < 0x10a0 ∨ 0x10b0 ≤ n →
          n + w0 < 0x1360 ∨ 0x1378 ≤ n → n + w0 < 0x1600 ∨ 0x19c0 ≤ n → n + w0 < 0x3900 ∨ 0x3bd0 ≤ n →
          n + w0 < 0x4000 ∨ 0x40a0 ≤ n → n + w0 < 0x4300 ∨ 0x4428 ≤ n → n + w0 < 0x4700 ∨ 0x4828 ≤ n →
          n + w0 < ADDR_UB ∨ ADDR_UB + 0xb8 ≤ n → n + w0 < q - 240 ∨ q ≤ n →
          ∀ r ∈ [((0x1000 : Nat), 0x1060), (0x1070, 0x1078), (0x10a0, 0x10b0), (0x1360, 0x1378), (0x1600, 0x19c0), (0x3900, 0x3bd0),
            (0x4000, 0x40a0), (0x4300, 0x4428), (0x4700, 0x4828), (ADDR_UB, ADDR_UB + 0xb8), (q - 240, q)], n + w0 < r.1 ∨ r.2 ≤ n :=
        fun n w0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 => by
          simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
          exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩
      have w1_2 : w1.getReg .x2 = BitVec.ofNat 64 q := (r_hk _ (by decide)).trans w2
      have w1_2n : (w1.getReg .x2).toNat = q := by rw [w1_2]; exact bv_ofNat_toNat_of_lt (by omega)
      have hro_w1 : RodataAt w1 := ro_frame m_hk (fun n hn => hk_out n 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by unfold RODATA_LO ADDR_UB at *; omega) (by unfold RODATA_LO at *; omega)) hro_w
      have hdp_w1 : DpInMem w1 (dpA 0) (htW 0) (htV 0) := fun k hk x hx => by
        have hV0 : htV 0 ≤ 445 := by decide
        have hdp0 : dpA 0 = 0x28000 := rfl
        have hrg : 0x28000 ≤ dpA 0 + 8192 * k + 512 + 8 * x ∧ dpA 0 + 8192 * k + 512 + 8 * x < 0x40000 := by omega
        rw [getMem_frame m_hk (n := dpA 0 + 8192 * k + 512 + 8 * x) (by omega)
          (hk_out (dpA 0 + 8192 * k + 512 + 8 * x) 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by unfold ADDR_UB; omega) (by omega)), m2,
          mm (dpA 0 + 8192 * k + 512 + 8 * x) (by omega) (by omega) (by omega) (by omega)]
        exact hdp k hk x hx
      have hup : UpFtsAt w1 (BitVec.ofNat 64 RODATA_LO) :=
        ⟨hro_w1.meta (l := 0) (by decide), by decide, by rw [w1_2n, bv_ofNat_toNat_of_lt (by unfold RODATA_LO; omega)]; unfold RODATA_LO at *; omega, by decide, hdp_w1⟩
      have h4 := hM w1 gd.pos.nat (htTree 0 gd.pos.nat) (gd.pos.leafAt 0) (auth0Strip 0 s0.nd).2 L x.1
        (BitVec.ofNat 64 RODATA_LO) (BitVec.ofNat 64 (RO_MS + 640 * L)) (BitVec.ofNat 64 hp) pw1
        (by omega) (by omega) hpos (by unfold htTree; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)) (lf0_lt gd.pos) (Nat.mod_lt _ (by decide)) hub0 hup
        (fun i hi => by
          have hL6 : L ≤ 6 := by omega
          have hro_out := hk_out (RO_MS + 640 * L + 8 * i) 0 (by simp only [RO_MS]; omega) (by simp only [RO_MS]; omega)
            (by simp only [RO_MS]; omega) (by simp only [RO_MS]; omega) (by simp only [RO_MS]; omega) (by simp only [RO_MS]; omega)
            (by simp only [RO_MS]; omega) (by simp only [RO_MS]; omega) (by simp only [RO_MS]; omega) (by simp only [RO_MS, ADDR_UB]; omega)
            (by simp only [RO_MS]; omega)
          rw [bv_ofNat_add, getMem_frame m_hk (n := RO_MS + 640 * L + 8 * i) (by simp only [RO_MS]; omega) (by simpa only [Nat.add_zero] using hro_out),
            m2, ← htab L (by omega) i hi, bv_ofNat_add]
          exact mm (RO_MS + 640 * L + 8 * i) (by simp only [RO_MS]; omega) (by simp only [RO_MS]; omega) (by simp only [RO_MS]; omega) (by simp only [RO_MS]; omega))
        (by rw [tbn]; omega) (by rw [tbn, w1_2n]; omega) (by rw [tbn]; omega) (by rw [hpn]; omega) (by rw [hpn]; omega) (by rw [hpn, htip, hMS]; omega)
        (fun i h1 h2 => by
          rw [htip] at h1 h2
          have hl : msLv (ftsCtx gd.pos.nat x.1) L i = x.1.getD (i - 2 ^ L) 0 := by
            change x.1.getD (i - 2 ^ Nat.log2 i) 0 = _
            rw [log2_tab L (by omega) i (by omega) h1 h2]
          have hlen : x.1.length = 2 ^ L := by rw [lu, hL]; rfl
          have := nu (i - 2 ^ L) (by rw [hlen]; omega)
          have ha1 : hp + 64 * i = 0xa8000 + 64 * (i - 2 ^ L) := by omega
          have ha2 : hp + (64 * i + 32) = 0xa8000 + 64 * (i - 2 ^ L) + 32 := by omega
          rw [hl, bv_ofNat_add, bv_ofNat_add, ha1, ha2]
          exact ⟨node_frame m_hk (by omega) (hk_out _ 16 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by unfold ADDR_UB; omega) (by omega)) (NodeAt.same m2 this.1),
            node_frame m_hk (by omega) (hk_out _ 16 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by unfold ADDR_UB; omega) (by omega)) (NodeAt.same m2 this.2)⟩)
        ⟨by rw [w1_2n]; omega, by rw [w1_2n]; simp only [MS_TAB_END]; omega, by rw [w1_2n]; omega⟩
        ((r_hk _ (by decide)).trans ((r2 _ (by decide)).trans u3))
        ((r_hk _ (by decide)).trans w10) ((r_hk _ (by decide)).trans w11) ((r_hk _ (by decide)).trans w12)
      refine (SimRun.then_steps_var (M := 120) (h4.map (fin x s0)) ?_).conseq (by rw [hcyc]; omega) fun _ _ _ h _ => h
      rintro v o c ⟨y, ⟨⟨pv, rv, mv⟩, kv, hy⟩, rfl⟩ _
      rw [hpn, htip] at mv
      simp only [stk, w1_2n, MS_STATE, MS_TAB_END, uMem, List.cons_append, List.nil_append] at mv
      rw [(r_hk _ (by decide)).trans wx1] at pv
      have pv : v.pc = bsP 58 := pv
      rw [hcyc] at kv
      have out_v : ∀ n w0, n + w0 < 0x1000 ∨ 0x1060 ≤ n → n + w0 < 0x1260 ∨ 0x1310 ≤ n → n + w0 < ADDR_UB ∨ ADDR_UB + 0xb8 ≤ n →
          n + w0 < 0xa0000 ∨ 0xb0000 ≤ n → n + w0 < 0x110000 ∨ 14245888 ≤ n → n + w0 < q - 192 ∨ q ≤ n →
          ∀ r ∈ [((0x1000 : Nat), 0x1060), (0x1260, 0x1310), (ADDR_UB, ADDR_UB + 0xb8), (hp + 64, hp + 64 * 2 ^ L), (0x110000, 14245888), (q - 192, q)],
          n + w0 < r.1 ∨ r.2 ≤ n := fun n w0 a b c d e f => by
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        exact ⟨a, b, c, by omega, e, f⟩
      have s3 := symRun_sound bQ (bsAt 58 2 (by decide)) v pv trivial
      have r3 : RegsPreserved callerClob v (bQ.res.toState v) := SymState.regsPreserved rfl v _
      have m3 : ∀ a, (bQ.res.toState v).getMem a = v.getMem a := fun _ => rfl
      have p3 : (bQ.res.toState v).pc = if v.getReg .x10 == 0#64 then bsP 86 else bsP 60 := rfl
      have a16 : (bQ.res.toState v).getReg .x16 = v.getReg .x10 := rfl
      generalize bQ.res.toState v = v' at *
      have rsw : RegsPreserved (.x2 :: rdClob ++ [.x24]) s v' :=
        ((((r1.trans ru (c := .x2 :: rdClob ++ [.x24]) (by decide) (by decide)).trans r2 (fun _ h => h) (by decide)).trans r_hk
          (fun _ h => h) (by decide)).trans rv (fun _ h => h) (by decide)).trans r3 (fun _ h => h) (by decide)
      have v2 : v'.getReg .x2 = BitVec.ofNat 64 q := by rw [r3 _ (by decide), rv _ (by decide)]; exact w1_2
      have m_w1_v' : MemEqOutside [(0x1000, 0x1060), (0x1260, 0x1310), (ADDR_UB, ADDR_UB + 0xb8), (hp + 64, hp + 64 * 2 ^ L), (0x110000, 14245888), (q - 192, q)] w1 v' :=
        fun a ha => (m3 a).trans (mv a ha)
      have keep : ∀ x ∈ saves q s, v'.getMem (BitVec.ofNat 64 x.1) = x.2 ∧ q ≤ x.1 ∧ x.1 < q + 80 := fun x hx => by
        have hx' : q ≤ x.1 ∧ x.1 < q + 80 := by
          simp only [saves, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega
        refine ⟨?_, hx'⟩
        rw [getMem_frame m_w1_v' (n := x.1) (by omega) (by simpa only [Nat.add_zero] using out_v x.1 0 (by omega) (by omega) (by unfold ADDR_UB; omega) (by omega) (by omega) (by omega)),
          getMem_frame m_hk (n := x.1) (by omega) (by
            simpa only [Nat.add_zero] using hk_out x.1 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by unfold ADDR_UB; omega) (by omega)), m2,
          getMem_frame mu (n := x.1) (by omega) (by simpa only [Nat.add_zero] using rdR_out (w := 0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))]
        exact v1 x hx
      have frame : ∀ {z : MachineState}, MemEqOutside [(0x1a40, 0x1a48), (mnodeA 0, mnodeA gd.pos.uLog)] v' z → MemEqOutside (bgsMem s gd) s z := fun {z} hz a ha => by
        simp only [bgsMem, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, stk, MS_STATE, MS_TAB_END, ADDR_UB] at ha
        obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19⟩ := ha
        rw [hz a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; exact ⟨b7, b9⟩),
          m_w1_v' a (out_v a.toNat 0 b1 (by omega) (by unfold ADDR_UB; omega) b17 b18 (by omega)),
          m_hk a (hk_out a.toNat 0 b1 b2 b3 b5 b6 b10 b11 b12 b14 (by unfold ADDR_UB; omega) (by omega)),
          m2 a,
          mu a (rdR_out (n := a.toNat) (w := 0) b1 (by omega) b13 b16 b17 (by omega) (by omega) (by omega)),
          m1 a (near a.toNat 0 (by omega))]
      cases y with
      | none =>
        have hy : v.getReg .x10 = 0#64 := hy
        rw [hy] at p3 a16
        have s4 := symRun_sound bF (bsAt 86 2 (by decide)) v' p3 trivial
        have r4 : RegsPreserved callerClob v' (bF.res.toState v') := SymState.regsPreserved rfl v' _
        have m4 : ∀ a, (bF.res.toState v').getMem a = v'.getMem a := fun _ => rfl
        have a5 : (bF.res.toState v').getReg .x5 = BitVec.ofNat 64 (q + 80) := (congrArg (· + 80#64) v2).trans (bv_ofNat_add q 80)
        have p4 : (bF.res.toState v').pc = SG_PC_restore + 12#64 := rfl
        have b16 : (bF.res.toState v').getReg .x16 = 0#64 := a16
        generalize bF.res.toState v' = z at *
        obtain ⟨z', s5, p5, r5, m5, k5⟩ := runX z p4 q s hq (by omega) (by omega) ((r4 _ (by decide)).trans v2) a5 (fun x hx => (m4 _).trans (keep x hx).1)
          (rsw.trans r4 (fun _ h => h) (by decide))
        exact ⟨2 + 2 + 12, 2 + 2 + 12, z', by decide, (s3.trans s4).trans s5, ⟨p5, r5, frame fun a _ => (m5 a).trans (m4 a)⟩,
          cost_mono (cost_add hc_hk (cost_add kv (cost_steps (K := 16) le_rfl))) (by omega) (by omega), (k5 _ (by decide)).trans b16⟩
      | some pa =>
        rcases pa with ⟨p, a⟩
        obtain ⟨hy, hP, hwd, hok⟩ : v.getReg .x10 = 1#64 ∧ PairAt v (BitVec.ofNat 64 hp) (ftsShape L) p ∧
            WDigs v ((decodeHWotsTarget 0 (auth0Strip 0 s0.nd).2 a).getD []) (htL 0) ∧
            WotsOK 0 ((decodeHWotsTarget 0 (auth0Strip 0 s0.nd).2 a).getD []) := hy
        rw [hy] at p3
        obtain ⟨n, hn⟩ : ∃ n, L = n + 1 := ⟨L - 1, by omega⟩
        have hj : (2 ^ L + gd.owner 0) / 2 ^ (n + 1) = 1 := by
          rw [← hn, Nat.add_div_left _ (Nat.two_pow_pos L), Nat.div_eq_of_lt hown]
        have hvt : ∀ (x : VT) (i : Nat), VTAt v (BitVec.ofNat 64 hp) x i → VTAt v' (BitVec.ofNat 64 hp) x i := by
          intro x
          induction x with
          | low _ _ => exact fun i h => ⟨NodeAt.same m3 h.1, (m3 _).trans h.2⟩
          | up _ _ _ ih1 ih2 => exact fun i h => ⟨NodeAt.same m3 h.1, ih1 _ h.2.1, ih2 _ h.2.2⟩
        obtain ⟨z, s4, p4, a5, b16, n1, n2, r4, m4, nc, np⟩ := runFound v' p3 (hp := hp) (j := 2 ^ L + gd.owner 0) (n := n) (q := q) (t := ftsShape L) (p := p) (by omega)
          (by rw [← hn]; exact hfull) hj (by omega) (by omega) (by rw [hMS]; omega) ⟨hP.fit, hvt _ _ hP.left, hvt _ _ hP.right⟩ v2
          (by rw [r3 _ (by decide), rv _ (by decide), r_hk _ (by decide)]; exact w18) (by rw [r3 _ (by decide), rv _ (by decide), r_hk _ (by decide)]; exact w23)
        rw [← hn, route_add] at nc np
        rw [← hn] at m4
        have hmn : mnodeA 0 = 0x30a0 ∧ mnodeA L ≤ 0x3160 := by unfold mnodeA; omega
        have far : ∀ n w0, n + w0 < 0x1a40 ∨ 0x1a48 ≤ n → n + w0 < 0x30a0 ∨ 0x3160 ≤ n → ∀ r ∈ [((0x1a40 : Nat), (0x1a48 : Nat)), (mnodeA 0, mnodeA L)], n + w0 < r.1 ∨ r.2 ≤ n :=
          fun n w0 a b => by
            simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; exact ⟨a, by omega⟩
        obtain ⟨z', s5, p5, r5, m5, k5⟩ := runX z p4 q s hq (by omega) (by omega) ((r4 _ (by decide)).trans v2) a5
          (fun x hx => by
            obtain ⟨g1, g2, g3⟩ := keep x hx
            exact (getMem_frame m4 (by omega) (far x.1 0 (by omega) (by omega))).trans g1)
          (rsw.trans r4 (fun _ h => h) (by decide))
        have sl : ∀ i < 47, ∀ nd, NodeAt u (BitVec.ofNat 64 (slotA i)) nd → NodeAt z' (BitVec.ofNat 64 (slotA i)) nd := fun i hi nd h => by
          have hs : slotA i = 0x2000 + 32 * i := rfl
          exact NodeAt.same m5 (node_frame m4 (by omega) (far _ 16 (by omega) (by omega))
            (node_frame m_w1_v' (by omega) (out_v _ 16 (by omega) (by omega) (by unfold ADDR_UB; omega) (by omega) (by omega) (by omega))
              (node_frame m_hk (by omega) (hk_out _ 16 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                (by omega) (by unfold ADDR_UB; omega) (by omega)) (NodeAt.same m2 h))))
        have m_w1_z' : ∀ n, n < 2 ^ 64 → n < 0x1000 ∨ 0x1060 ≤ n → n < 0x1260 ∨ 0x1310 ≤ n → n < 0x1a40 ∨ 0x1a48 ≤ n →
            n < 0x30a0 ∨ 0x3160 ≤ n → n < ADDR_UB ∨ ADDR_UB + 0xb8 ≤ n → n < 0xa0000 ∨ 0xb0000 ≤ n →
            n < 0x110000 ∨ 14245888 ≤ n → n < q - 192 ∨ q ≤ n → z'.getMem (BitVec.ofNat 64 n) = w1.getMem (BitVec.ofNat 64 n) :=
          fun n hn a1 a2 a3 a4 a5 a6 a7 a8 =>
            (m5 _).trans ((getMem_frame m4 hn (far n 0 a3 a4)).trans (getMem_frame m_w1_v' hn (out_v n 0 a1 a2 a5 a6 a7 a8)))
        refine ⟨2 + (7 + 12 * (n + 1) + 9) + 12, 2 + (7 + 12 * (n + 1) + 9) + 12, z', by omega, (s3.trans s4).trans s5,
          ⟨p5, r5, frame fun a ha => (m5 a).trans (m4 a (hL ▸ ha))⟩,
          cost_mono (cost_add hc_hk (cost_add kv (cost_steps (K := 120) (by omega))))
            (by generalize msCyc 4 = M at *; generalize PC * mTop 4 = PT at *; omega)
            (by generalize mTop 4 = T at *; omega), (k5 _ (by decide)).trans b16,
          ⟨(k5 _ (by decide)).trans n1.1, (k5 _ (by decide)).trans n1.2.1, (k5 _ (by decide)).trans n1.2.2⟩,
          ⟨(k5 _ (by decide)).trans n2.1, (k5 _ (by decide)).trans n2.2.1, (k5 _ (by decide)).trans n2.2.2⟩, ?_, ?_⟩
        · refine ⟨sl 0 (by decide) _ (gu rfl), fun i hi => sl (1 + i) (by omega) _ (du i (by rw [eEnd15]; exact hi)), fun k hk => ?_, ?_⟩
          · rw [← hL] at hk
            have := np k hk
            rw [hL] at this
            exact NodeAt.same m5 this
          · rw [hL] at nc
            exact (m5 _).trans nc
        · refine ⟨?_, fun j hj => ?_, hok, hlf0, hmer0, ?_, ?_, ?_⟩
          · exact (m_w1_z' 0x1070 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)).trans hctr0
          · have hL0 : htL 0 = 21 := rfl
            rw [← hwd j hj, show ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * j) = BitVec.ofNat 64 (0x1260 + 8 * j) from bv_ofNat_add 0x1260 (8 * j)]
            exact (m5 _).trans ((getMem_frame m4 (n := 0x1260 + 8 * j) (by omega) (far (0x1260 + 8 * j) 0 (by omega) (by omega))).trans (m3 _))
          · exact NodeAt.same m5 (node_frame m4 (by decide) (far 0x1360 16 (by decide) (by decide))
              (node_frame m_w1_v' (by decide) (out_v 0x1360 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)) hnd0))
          · exact coef_frame_l0 (frame_of_eq m5) (coef_frame_l0 m4 (coef_frame_l0 m_w1_v' hco0 (by decide) (by
              simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, ADDR_UB]; omega))
              (by decide) (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)) (by decide) (by simp)
          · exact ⟨(m_w1_z' 0x10a0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)).trans hrem0.1,
             (m_w1_z' 0x10a8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)).trans hrem0.2⟩
    · rintro _ _ _ ⟨c', h, _, rfl⟩ _
      exact ⟨h.1, cost_mono (cost_add (cost_steps (K := 15) le_rfl) h.2.1)
        (by generalize msCyc 4 = M at *; generalize PC * mTop 4 = PT at *; omega)
        (Nat.zero_add _).le, h.2.2⟩)
  unfold BGS_CYC
  refine h3.conseq (sum_fuel sums.1) ?_
  rintro t o c ⟨u, x, c1, c2, ⟨c', ⟨_, k1⟩, _, rfl⟩, _, ⟨g1, k2, g2⟩, _, rfl⟩ _
  exact ⟨g1, cost_mono (cost_add (cost_add (cost_steps (K := 16) le_rfl) k1) k2) (sum_cyc sums.2.1) (sum_bl sums.2.2), g2⟩

end ShrincsGolfCandidate.S2769.Machine.FtsSignP
