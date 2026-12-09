import ShrincsGolfCandidate.Match.Machine.FtsSignTop

/-! # `bgs_sign`: the whole routine

`bgsSign_spec`: `BgsSpec` from the specs of `ms_search` and `bgs_build_owner`.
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
theorem sums : rF 12000 15 + 1000 ≤ 90000000 ∧ rK 15 + 1000 ≤ 90000000 ∧ rB ownB 15 + 106140 ≤ 1002680 := by decide +kernel
theorem hard_le : (ftsShape 4).hard ≤ 106140 ∧ (ftsShape 5).hard ≤ 106140 ∧ (ftsShape 6).hard ≤ 106140 := by decide +kernel
theorem log2_tab : ∀ u < 7, ∀ i < 128, 2 ^ u ≤ i → i < 2 * 2 ^ u → Nat.log2 i = u := by decide +kernel

theorem route_add {n o : Nat} : route n (2 ^ n + o) = route n o := by
  unfold route
  refine List.map_congr_left fun i hi => ?_
  have hi : i < n := by simpa using hi
  exact Nat.testBit_two_pow_add_gt hi o

/-- All that the routine writes. -/
abbrev outR (s : MachineState) (gd : GoodDigest) : List (Nat × Nat) :=
  [(0x1000, 0x1060), (0x1240, 0x1260), (0x1a40, 0x1a48), (slotA 0, slotA 47), (mnodeA 0, mnodeA gd.pos.uLog), (0x4500, 0x4540),
    (0x5c200, 0x5c600), (0xa0000, 0xb0000), (MS_STATE, MS_TAB_END), stk s 224]
/-- What it returns. -/
abbrev outV (t : MachineState) (gd : GoodDigest) (r : Option FtsOut) : Prop :=
  match r with
  | none => t.getReg .x16 = 0#64
  | some f => t.getReg .x16 = 1#64 ∧ NodeRegs t .x10 .x11 .x12 f.top.1 ∧ NodeRegs t .x13 .x14 .x15 f.top.2 ∧ FtsInMem t gd f

/-- Arguments of the search, from the state after the rounds. -/
theorem runI (u : MachineState) (hpc : u.pc = 0x2ee4#64) (gd : GoodDigest) (h8 : u.getReg .x8 = BitVec.ofNat 64 0xa8000) (h18 : u.getReg .x18 = BitVec.ofNat 64 (gd.owner 0))
    (h21 : u.getReg .x21 = BitVec.ofNat 64 gd.pos.U) (hL : u.getMem (BitVec.ofNat 64 0x1118) = BitVec.ofNat 64 gd.pos.uLog)
    (hp : u.getMem (BitVec.ofNat 64 0x10e0) = BitVec.ofNat 64 gd.pos.nat) :
    ∃ w, Steps signImage u 16 16 w ∧ w.pc = SG_PC_ms_search ∧ w.getReg .x1 = 0x2f24#64 ∧ w.getReg .x10 = BitVec.ofNat 64 (RO_MS + 640 * gd.pos.uLog) ∧
      w.getReg .x11 = BitVec.ofNat 64 (0xa8000 - 64 * 2 ^ gd.pos.uLog) ∧ w.getReg .x23 = BitVec.ofNat 64 (0xa8000 - 64 * 2 ^ gd.pos.uLog) ∧
      w.getReg .x12 = BitVec.ofNat 64 gd.pos.nat ∧ w.getReg .x18 = BitVec.ofNat 64 (2 ^ gd.pos.uLog + gd.owner 0) ∧
      RegsPreserved (.x18 :: .x23 :: .x24 :: callerClob) u w ∧ ∀ a, w.getMem a = u.getMem a := by
  have hU := uLog_mem gd.pos
  have eh : u.getReg .x8 - u.getReg .x21 <<< 6 = BitVec.ofNat 64 (0xa8000 - 64 * 2 ^ gd.pos.uLog) := by
    rw [h8, h21, HTPos.U]; rcases hU with h | h | h <;> rw [h] <;> decide
  refine ⟨_, symRun_sound bI (bsAt 55 16 (by decide)) u hpc trivial, rfl, rfl, ?_, eh, eh, hp, ?_, SymState.regsPreserved rfl u _, fun _ => rfl⟩
  · change (u.getMem (BitVec.ofNat 64 0x1118) + 18446744073709551612#64) <<< 9 + (u.getMem (BitVec.ofNat 64 0x1118) + 18446744073709551612#64) <<< 7 + 16773872#64 = _
    rw [hL]; rcases hU with h | h | h <;> rw [h] <;> decide
  · change u.getReg .x18 + u.getReg .x21 = _
    rw [h18, h21, bv_ofNat_add, Nat.add_comm]; rfl

theorem pos_nat_lt (p : HTPos) : p.nat < 2 ^ 40 := by
  have h0 : p.lf0.val < 512 := p.lf0.isLt
  have h1 : p.lf1.val < 960 := p.lf1.isLt
  have h2 : p.lf2.val < 512 := p.lf2.isLt
  have h3 : p.lf3.val < 416 := p.lf3.isLt
  unfold HTPos.nat; omega
theorem cyc_eq {L : Nat} (h : L = 4 ∨ L = 5 ∨ L = 6) : msCyc L = msCyc 4 := by rcases h with rfl | rfl | rfl <;> rfl

theorem sum_fuel {A M : Nat} (h : A + 1000 ≤ 90000000) : 16 + A + (16 + (M + 106140) + 120) ≤ 90000000 + M + 1002680 := by omega
theorem sum_cyc {A M : Nat} (h : A + 1000 ≤ 90000000) : 16 + A + (M + 200) ≤ 90000000 + M := by omega
theorem sum_bl {A : Nat} (h : A + 106140 ≤ 1002680) : 0 + A + 106140 ≤ 1002680 := by omega

attribute [local irreducible] rF rK rB msCyc

theorem bgsSign_spec (hM : MsSpec3 signImage SG_PC_ms_search) (hO : OwnerSpec 12000 ownB) : BgsSpec := by
  intro s seed gd hpc hro htab hgd hseed hsp hhi
  obtain ⟨e1, e2, e3⟩ := hsp.ok
  have e4 : 14245888 + 224 ≤ (s.getReg .x2).toNat := hsp.2.1
  have e5 : (s.getReg .x2).toNat ≤ 0xffe8f0 := hhi
  have hM64 : MEMORY_BYTES < 2 ^ 64 := by decide
  have hMB : 0xfffa70 ≤ MEMORY_BYTES := by decide
  obtain ⟨t1, s1, p1, a2, a8, a9, a22, r1, m1, v1⟩ := runP s hpc ⟨e1, e2, e3⟩
  obtain ⟨q, hq⟩ : ∃ q, q + 80 = (s.getReg .x2).toNat := ⟨_, Nat.sub_add_cancel (by omega)⟩
  have eqq : (s.getReg .x2).toNat - 80 = q := by omega
  rw [eqq] at a2 m1 v1
  rw [← hq] at m1
  have a2n : (t1.getReg .x2).toNat = q := by rw [a2]; exact bv_ofNat_toNat_of_lt (by omega)
  have near : ∀ n w, n + w < q ∨ q + 80 ≤ n → ∀ x ∈ [(q, q + 80)], n + w < x.1 ∨ x.2 ≤ n := fun n w h => by simpa using h
  have hlo : (0xffe8f0 : Nat) ≤ RODATA_LO := by decide
  have h2 := SimRun.steps_then s1 (allRounds hO (seed := seed) (gd := gd) 14 (by decide) t1 0xa0000 0xa8000 [] ⟨p1,
    ro_frame m1 (fun n hn => near n 0 (by omega)) hro, dig_frame m1 (fun n a b c => near n 0 (by omega)) hgd, seed_frame m1 (near 0x10 8 (by omega)) hseed, Or.inl rfl,
    ⟨by rw [a2n]; omega, by rw [a2n]; omega, by rw [a2n]; omega⟩, by rw [a2n]; omega, a8, a9, a22⟩ (Or.inl ⟨rfl, rfl⟩))
  let fin := fun (x : List (Node × Node) × Node × List Node) (y : Option (VT × VT)) =>
    y.map fun p => let o := openPair p (route gd.pos.uLog (gd.owner 0)); (⟨nodesOf p, x.2.1, x.2.2, o.1, o.2⟩ : FtsOut)
  have e : ftsSignS searchP seed gd = ftsRoundsM seed gd 15 [] >>= fun x => fin x <$> searchP (ftsCtx gd.pos.nat x.1) (ftsShape gd.pos.uLog) gd.pos.uLog := by
    rw [ftsSignS]
    refine bind_congr fun x => ?_
    rw [map_eq_bind_pure_comp]; rfl
  rw [e]
  have hown : gd.owner 0 < 2 ^ gd.pos.uLog := owner_lt gd (r := 0) (by decide)
  have hU := uLog_mem gd.pos
  have hpos : gd.pos.nat < 2 ^ 40 := pos_nat_lt gd.pos
  obtain ⟨L, hL⟩ : ∃ L, L = gd.pos.uLog := ⟨_, rfl⟩
  have hfull : full (ftsShape L) L = true := by rcases hU with h | h | h <;> rw [hL, h] <;> first | exact full_fts.1 | exact full_fts.2.1 | exact full_fts.2.2
  have hhard : (ftsShape L).hard ≤ 106140 := by rcases hU with h | h | h <;> rw [hL, h] <;> first | exact hard_le.1 | exact hard_le.2.1 | exact hard_le.2.2
  have hcyc : msCyc L = msCyc 4 := cyc_eq (hL ▸ hU)
  have htip : tip0 L = 2 ^ L := if_neg (by omega)
  have h64 : 16 ≤ 2 ^ L ∧ 2 ^ L ≤ 64 ∧ 2 ^ L % 16 = 0 := by rcases hU with h | h | h <;> rw [hL, h] <;> decide
  rw [← hL] at hown hU
  have h3 := h2.bind (ideal₂ := fun x => fin x <$> searchP (ftsCtx gd.pos.nat x.1) (ftsShape gd.pos.uLog) gd.pos.uLog) (m₂ := 16 + (msCyc 4 + 106140) + 120)
    (P₂ := fun _ _ _ t o c => Ret s t callerClob (outR s gd) ∧ Cost c (msCyc 4 + 200) 106140 ∧ outV t gd o) (by
    rintro u x c ⟨c, ⟨⟨pu, u8, nu, lu, u18, u21, ru, mu, gu, _, du⟩, _⟩, _, rfl⟩ _
    rw [if_pos (by decide)] at u8 nu
    rw [a2n, eEnd15, show gSlot (14 + 1 - 1) = 1 from rfl] at mu
    have hsa : slotA 0 = 0x2000 ∧ slotA 47 = 0x25e0 ∧ slotA (1 + 0) = 0x2020 ∧ slotA (1 + 46) = 0x25e0 ∧ slotA 1 = 0x2020 := by decide
    have mm : ∀ n, n < 2 ^ 64 → n + 0 < 0x1000 ∨ 0x1060 ≤ n → n + 0 < 0x1240 ∨ 0x1260 ≤ n → n < 0x2000 ∨ q + 80 ≤ n →
        u.getMem (BitVec.ofNat 64 n) = s.getMem (BitVec.ofNat 64 n) := fun n h a b c =>
      (getMem_frame mu h (rdR_out (w := 0) a b (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))).trans (getMem_frame m1 h (near n 0 (by omega)))
    obtain ⟨w, s2, pw, w1, w10, w11, w23, w12, w18, r2, m2⟩ := runI u pu gd u8 u18 u21 ((mm 0x1118 (by decide) (by decide) (by decide) (Or.inl (by decide))).trans hgd.uLog)
      ((mm 0x10e0 (by decide) (by decide) (by decide) (Or.inl (by decide))).trans hgd.pos)
    rw [← hL] at w10 w11 w23 w18 ⊢
    obtain ⟨hp, ehp⟩ : ∃ hp, hp = 0xa8000 - 64 * 2 ^ L := ⟨_, rfl⟩
    rw [← ehp] at w11 w23
    have w2 : w.getReg .x2 = BitVec.ofNat 64 q := by rw [r2 _ (by decide), ru _ (by decide)]; exact a2
    have w2n : (w.getReg .x2).toNat = q := by rw [w2]; exact bv_ofNat_toNat_of_lt (by omega)
    have hpn : (BitVec.ofNat 64 hp).toNat = hp := bv_ofNat_toNat_of_lt (by omega)
    have tbn : (BitVec.ofNat 64 (RO_MS + 640 * L)).toNat = 0xffe8f0 + 640 * L := bv_ofNat_toNat_of_lt (by simp only [RO_MS]; omega)
    have hMS : MS_STATE = 0x110000 := rfl
    have h4 := hM w (ftsCtx gd.pos.nat x.1) (ftsShape L) L L gd.pos.nat (BitVec.ofNat 64 (RO_MS + 640 * L)) (BitVec.ofNat 64 hp) pw
      (.fts _ _ _ (by omega) (by omega) (by omega)) (by omega)
      (fun i hi => by
        rw [m2, ← htab L (by omega) i hi, bv_ofNat_add]
        exact mm _ (by simp only [RO_MS]; omega) (by simp only [RO_MS]; omega) (by simp only [RO_MS]; omega) (by simp only [RO_MS]; omega))
      (by rw [tbn]; omega) (by rw [tbn, w2n]; omega) (by rw [tbn]; omega) (by rw [hpn]; omega) (by rw [hpn]; omega) (by rw [hpn, htip, hMS]; omega)
      (fun i h1 h2 => by
        rw [htip] at h1 h2
        have hl : msLv (ftsCtx gd.pos.nat x.1) L i = x.1.getD (i - 2 ^ L) 0 := by
          change x.1.getD (i - 2 ^ Nat.log2 i) 0 = _
          rw [log2_tab L (by omega) i (by omega) h1 h2]
        have hlen : x.1.length = 2 ^ L := by rw [lu, hL]; rfl
        have := nu (i - 2 ^ L) (by rw [hlen]; omega)
        rw [hl, bv_ofNat_add, bv_ofNat_add, show hp + 64 * i = 0xa8000 + 64 * (i - 2 ^ L) by omega, show hp + (64 * i + 32) = 0xa8000 + 64 * (i - 2 ^ L) + 32 by omega]
        exact ⟨NodeAt.same m2 this.1, NodeAt.same m2 this.2⟩)
      ⟨by rw [w2n]; omega, by rw [w2n]; simp only [MS_TAB_END]; omega, by rw [w2n]; omega⟩ w10 w11 w12
    refine (SimRun.then_steps_var (M := 120) ((SimRun.steps_then s2 h4).map (fin x)) ?_).conseq (by rw [hcyc]; omega) fun _ _ _ h _ => h
    rintro v o c ⟨y, ⟨c, ⟨⟨pv, rv, mv⟩, kv, hy⟩, _, rfl⟩, rfl⟩ _
    rw [hpn, htip] at mv
    simp only [stk, w2n, MS_STATE, MS_TAB_END] at mv
    rw [w1] at pv
    have pv : v.pc = 0x2f24#64 := pv
    rw [hcyc] at kv
    have out : ∀ n w, n + w < 0x1000 ∨ 0x1060 ≤ n → n + w < 0xa0000 ∨ 0xb0000 ≤ n → n + w < 0x110000 ∨ 14245888 ≤ n → n + w < q - 144 ∨ q ≤ n →
        ∀ x ∈ [((0x1000 : Nat), (0x1060 : Nat)), (hp + 64, hp + 64 * 2 ^ L), (0x110000, 14245888), (q - 144, q)], n + w < x.1 ∨ x.2 ≤ n := fun n w a b c d => by
      simp only [List.forall_mem_cons]
      exact ⟨a, by omega, c, d, fun _ h => absurd h List.not_mem_nil⟩
    have mwv : MemEqOutside _ u v := fun a ha => (mv a ha).trans (m2 a)
    have s3 := symRun_sound bQ (bsAt 71 2 (by decide)) v pv trivial
    have r3 : RegsPreserved callerClob v (bQ.res.toState v) := SymState.regsPreserved rfl v _
    have m3 : ∀ a, (bQ.res.toState v).getMem a = v.getMem a := fun _ => rfl
    have p3 : (bQ.res.toState v).pc = if v.getReg .x10 == 0#64 then 0x2f94#64 else 0x2f2c#64 := rfl
    have a16 : (bQ.res.toState v).getReg .x16 = v.getReg .x10 := rfl
    generalize bQ.res.toState v = v' at *
    have rsw : RegsPreserved (.x2 :: rdClob ++ [.x24]) s v' := (((r1.trans ru (c := .x2 :: rdClob ++ [.x24]) (by decide) (by decide)).trans r2 (fun _ h => h) (by decide)).trans rv
      (fun _ h => h) (by decide)).trans r3 (fun _ h => h) (by decide)
    have muv : MemEqOutside _ u v' := fun a ha => (m3 a).trans (mwv a ha)
    have v2 : v'.getReg .x2 = BitVec.ofNat 64 q := by rw [r3 _ (by decide), rv _ (by decide)]; exact w2
    -- the saved registers
    have keep : ∀ x ∈ saves q s, v'.getMem (BitVec.ofNat 64 x.1) = x.2 ∧ q ≤ x.1 ∧ x.1 < q + 80 := fun x hx => by
      have hx' : q ≤ x.1 ∧ x.1 < q + 80 := by
        simp only [saves, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega
      refine ⟨Eq.trans ?_ (v1 x hx), hx'⟩
      exact (getMem_frame muv (by omega) (out x.1 0 (by omega) (by omega) (by omega) (by omega))).trans
        (getMem_frame mu (by omega) (rdR_out (w := 0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))
    -- the frame
    have frame : ∀ {z : MachineState}, MemEqOutside [(0x1a40, 0x1a48), (mnodeA 0, mnodeA gd.pos.uLog)] v' z → MemEqOutside (outR s gd) s z := fun {z} hz a ha => by
      simp only [List.forall_mem_cons, stk, MS_STATE, MS_TAB_END] at ha
      obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, _⟩ := ha
      rw [hz a (by simp only [List.forall_mem_cons]; exact ⟨b3, b5, fun _ h => absurd h List.not_mem_nil⟩), muv a (out a.toNat 0 b1 b8 b9 (by omega)), mu a,
        m1 a (near a.toNat 0 (by omega))]
      exact rdR_out (n := a.toNat) (w := 0) b1 b2 b6 b7 b8 (by omega) (by omega) (by omega)
    cases y with
    | none =>
      have hy : v.getReg .x10 = 0#64 := hy
      rw [hy] at p3 a16
      have s4 := symRun_sound bF (bsAt 99 2 (by decide)) v' p3 trivial
      have r4 : RegsPreserved callerClob v' (bF.res.toState v') := SymState.regsPreserved rfl v' _
      have m4 : ∀ a, (bF.res.toState v').getMem a = v'.getMem a := fun _ => rfl
      have a5 : (bF.res.toState v').getReg .x5 = BitVec.ofNat 64 (q + 80) := (congrArg (· + 80#64) v2).trans (bv_ofNat_add q 80)
      have p4 : (bF.res.toState v').pc = 0x3094#64 := rfl
      have b16 : (bF.res.toState v').getReg .x16 = 0#64 := a16
      generalize bF.res.toState v' = z at *
      obtain ⟨z', s5, p5, r5, m5, k5⟩ := runX z p4 q s hq (by omega) (by omega) ((r4 _ (by decide)).trans v2) a5 (fun x hx => (m4 _).trans (keep x hx).1)
        (rsw.trans r4 (fun _ h => h) (by decide))
      exact ⟨2 + 2 + 12, 2 + 2 + 12, z', by decide, (s3.trans s4).trans s5, ⟨p5, r5, frame fun a _ => (m5 a).trans (m4 a)⟩,
        cost_mono (cost_add (cost_add (cost_steps (K := 16) le_rfl) kv) (cost_steps (K := 16) le_rfl)) (by omega) (by omega), (k5 _ (by decide)).trans b16⟩
    | some p =>
      obtain ⟨hy, hP⟩ : v.getReg .x10 = 1#64 ∧ PairAt v (BitVec.ofNat 64 hp) (ftsShape L) p := hy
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
        (by rw [r3 _ (by decide), rv _ (by decide)]; exact w18) (by rw [r3 _ (by decide), rv _ (by decide)]; exact w23)
      rw [← hn, route_add] at nc np
      rw [← hn] at m4
      have hmn : mnodeA 0 = 0x30a0 ∧ mnodeA L ≤ 0x3160 := by unfold mnodeA; omega
      have far : ∀ n w, n + w < 0x1a40 ∨ 0x1a48 ≤ n → n + w < 0x30a0 ∨ 0x3160 ≤ n → ∀ x ∈ [((0x1a40 : Nat), (0x1a48 : Nat)), (mnodeA 0, mnodeA L)], n + w < x.1 ∨ x.2 ≤ n :=
        fun n w a b => by
          simp only [List.forall_mem_cons]
          exact ⟨a, by omega, fun _ h => absurd h List.not_mem_nil⟩
      obtain ⟨z', s5, p5, r5, m5, k5⟩ := runX z p4 q s hq (by omega) (by omega) ((r4 _ (by decide)).trans v2) a5
        (fun x hx => by
          obtain ⟨g1, g2, g3⟩ := keep x hx
          exact (getMem_frame m4 (by omega) (far x.1 0 (by omega) (by omega))).trans g1)
        (rsw.trans r4 (fun _ h => h) (by decide))
      have sl : ∀ i < 47, ∀ nd, NodeAt u (BitVec.ofNat 64 (slotA i)) nd → NodeAt z' (BitVec.ofNat 64 (slotA i)) nd := fun i hi nd h => by
        have hs : slotA i = 0x2000 + 32 * i := rfl
        exact NodeAt.same m5 (node_frame m4 (by omega) (far _ 16 (by omega) (by omega))
          (node_frame muv (by omega) (out _ 16 (by omega) (by omega) (by omega) (by omega)) h))
      refine ⟨2 + (7 + 12 * (n + 1) + 9) + 12, 2 + (7 + 12 * (n + 1) + 9) + 12, z', by omega, (s3.trans s4).trans s5, ⟨p5, r5, frame fun a ha => (m5 a).trans (m4 a (hL ▸ ha))⟩,
        cost_mono (cost_add (cost_add (cost_steps (K := 16) le_rfl) kv) (cost_steps (K := 120) (by omega))) (by omega) (by omega), (k5 _ (by decide)).trans b16,
        ⟨(k5 _ (by decide)).trans n1.1, (k5 _ (by decide)).trans n1.2.1, (k5 _ (by decide)).trans n1.2.2⟩,
        ⟨(k5 _ (by decide)).trans n2.1, (k5 _ (by decide)).trans n2.2.1, (k5 _ (by decide)).trans n2.2.2⟩, ?_⟩
      refine ⟨sl 0 (by decide) _ (gu rfl), fun i hi => sl (1 + i) (by omega) _ (du i (by rw [eEnd15]; exact hi)), fun k hk => ?_, ?_⟩
      · rw [← hL] at hk
        have := np k hk
        rw [hL] at this
        exact NodeAt.same m5 this
      · rw [hL] at nc
        exact (m5 _).trans nc)
  refine h3.conseq (sum_fuel sums.1) ?_
  rintro t o c ⟨u, x, c1, c2, ⟨c', ⟨_, k1⟩, _, rfl⟩, _, ⟨g1, k2, g2⟩, _, rfl⟩ _
  exact ⟨g1, cost_mono (cost_add (cost_add (cost_steps (K := 16) le_rfl) k1) k2) (sum_cyc sums.2.1) (sum_bl sums.2.2), g2⟩

end ShrincsGolfCandidate.S2769.Machine.FtsSignP
