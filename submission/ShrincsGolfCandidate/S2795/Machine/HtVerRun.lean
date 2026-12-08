import ShrincsGolfCandidate.S2795.Machine.HtVerHead
import ShrincsGolfCandidate.S2795.Machine.HtVerLeaf
import ShrincsGolfCandidate.S2795.Machine.HtVerTail

/-! # `ht_verify`: one layer, four layers, `vf_l3_root`, the whole routine -/

namespace ShrincsGolfCandidate.S2795.Machine.HtVer

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs ShrincsGolfCandidate.S2795.Machine.RepSpecs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

variable {s0 : MachineState} {gd : GoodDigest} {p : ParsedSig} {authTop : Node}

shrincs_block b0 := symRun { noAlias := true } (sl 0 9) (pcv 0) 60
shrincs_block b231 := symRun { noAlias := true } (sl 224 1) (pcv 224) 60
shrincs_block b232 := symRun { noAlias := true } (sl 225 1) (pcv 225) 60
shrincs_block b233 := symRun { noAlias := true } (sl 226 1) (pcv 226) 60
shrincs_block b234 := symRun { noAlias := true } (sl 227 3) (pcv 227) 60

/-! ### `vf_l3_root`: `k_top = 2` root check at layer 3 -/

def l3sl (i n : Nat) : List (BitVec 32) := (CODE_vf_l3_root.drop i).take n
abbrev l3pc (i : Nat) : Word := BitVec.ofNat 64 (0x2358 + 4 * i)

theorem code_l3 (i n : Nat) (h : i + n ≤ 49) : CodeAt verifyImage (l3pc i) (l3sl i n) := by
  have hlen : CODE_vf_l3_root.length = 49 := by decide +kernel
  have h1 := CodeAt.sub codeAt_VF_l3_root i n (by omega)
  rwa [show VF_PC_l3_root = BitVec.ofNat 64 0x2358 from rfl, bv_ofNat_add] at h1

theorem stpL3 {r : Result} {i n : Nat} (hr : symRun { noAlias := true } (l3sl i n) (l3pc i) 60 = some r) (h : i + n ≤ 49) (s : MachineState)
    (hpc : s.pc = l3pc i) (ho : r.obligs s) : Steps verifyImage s r.steps r.cycles (r.toState s) :=
  symRun_sound hr (code_l3 i n h) s hpc ho

shrincs_block l3b0 := symRun { noAlias := true } (l3sl 0 4) (l3pc 0) 60
shrincs_block l3b4 := symRun { noAlias := true } (l3sl 4 2) (l3pc 4) 60
shrincs_block l3b6 := symRun { noAlias := true } (l3sl 6 7) (l3pc 6) 60
shrincs_block l3b13 := symRun { noAlias := true } (l3sl 13 6) (l3pc 13) 60
shrincs_block l3b19 := symRun { noAlias := true } (l3sl 19 7) (l3pc 19) 60
shrincs_block l3b26 := symRun { noAlias := true } (l3sl 26 1) (l3pc 26) 60
shrincs_block l3b27 := symRun { noAlias := true } (l3sl 27 3) (l3pc 27) 60
shrincs_block l3b30 := symRun { noAlias := true } (l3sl 30 3) (l3pc 30) 60
shrincs_block l3b33 := symRun { noAlias := true } (l3sl 33 1) (l3pc 33) 60
shrincs_block l3b34 := symRun { noAlias := true } (l3sl 34 11) (l3pc 34) 60
shrincs_block l3b45 := symRun { noAlias := true } (l3sl 45 2) (l3pc 45) 60
shrincs_block l3b47 := symRun { noAlias := true } (l3sl 47 2) (l3pc 47) 60

theorem beq_pkRoot {raw : BitVec 256} {pk : PublicKey} : (pkRootOf raw == pk) =
    (decide (raw.extractLsb' 0 64 = pk.extractLsb' 0 64) && decide (raw.extractLsb' 64 64 = pk.extractLsb' 64 64)) := by
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro rfl
    constructor <;> (apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [pkRootOf, hi]; try omega)
  · rintro ⟨h1, h2⟩
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases h : i < 64
    · have := congrArg (fun x => x.getLsbD i) h1
      simpa [pkRootOf, hi, h] using this
    · have := congrArg (fun x => x.getLsbD (i - 64)) h2
      simpa [pkRootOf, hi, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega] using this

theorem authTop_node_words {v : Nat} (hv : v < MERKLE_RADIX 1) :
    let nd := BitVec.ofNat 129 v
    nodeLo0 nd = BitVec.ofNat 64 (v % 2 ^ 64) ∧
    nodeLo1 nd = BitVec.ofNat 64 (v / 2 ^ 64) ∧
    BitVec.ofNat 64 (nodeHiBit nd) = 0#64 := by
  have hv128 : v < 2 ^ 128 := lt_trans hv (merkleRadix_lt 1)
  have hv129 : v < 2 ^ 129 := lt_trans hv128 (by decide)
  have hto : (BitVec.ofNat 129 v).toNat = v := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv129]
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [nodeLo0, BitVec.extractLsb'_toNat, Nat.shiftRight_zero, hto,
      bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by positivity))]
  · apply BitVec.eq_of_toNat_eq
    rw [nodeLo1, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, hto,
      Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by omega)),
      bv_ofNat_toNat_of_lt (Nat.div_lt_of_lt_mul (by omega))]
  · have hhi : nodeHiBit (BitVec.ofNat 129 v) = 0 := merkle_hiBit_zero (e := 1) (by
      unfold InMerkle; rwa [hto])
    rw [hhi]

theorem authTopJoin_zero_eq {rem carry : Nat} {authTop0 : Node} (h : authTopJoin rem carry 0 = some authTop0) :
    let v0 := 2 * rem * HMSG_T + carry
    v0 < MERKLE_RADIX 1 ∧ authTop0 = BitVec.ofNat 129 v0 := by
  unfold authTopJoin at h
  dsimp only at h
  rw [Nat.add_zero] at h
  split_ifs at h with hlt
  exact ⟨hlt, (Option.some.inj h).symm⟩

theorem authTop_cmp_70 {v : Nat} (hv : v < 2 ^ 128) :
    ((BitVec.ofNat 64 (v / 2 ^ 64)) >>> 56).ult 70#64 = true ↔ v < MERKLE_RADIX 1 := by
  have hhi : v / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by omega)
  rw [BitVec.ult, bv_shr_ofNat_toNat _ 56 hhi, show (70#64 : Word).toNat = 70 from rfl, decide_eq_true_eq,
    Nat.div_div_eq_div_mul, show (2 : Nat) ^ 64 * 2 ^ 56 = 2 ^ 120 by decide,
    Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ 120), Nat.mul_comm]
  rfl

theorem Fr.pk (V : Env s0 gd p authTop) {pk : PublicKey} {s : MachineState} (hpk : PkInMem s0 pk) (hF : Fr s0 s) : PkInMem s pk := by
  obtain ⟨_, h2, _, h4⟩ := V.spn_spec
  have hget : ∀ a : Word, a.toNat < 0x1000 → s.getMem a = s0.getMem a := fun a ha =>
    hF a fun r hr => by
      simp only [rng, stk, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp only [h4] <;> omega
  exact ⟨(hget 32#64 (by decide)).trans hpk.1, (hget 40#64 (by decide)).trans hpk.2⟩

abbrev l3HashClob : List Reg := [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17]

/-- One attempt in `vf_l3_root` (`l3pc 4 .. l3pc 26`): hash `(order idx nd3 sib)` at layer 3, height 8. -/
theorem l3_hash_one {s : MachineState} {idx : Nat} {nd3 sib : Node} (hpc : s.pc = l3pc 4)
    (hnd : NodeRegs s .x20 .x21 .x22 nd3) (hs0 : s.getReg .x5 = nodeLo0 sib) (hs1 : s.getReg .x6 = nodeLo1 sib)
    (hs2 : BitVec.ofNat 64 (nodeHiBit sib) = 0#64) (hx25 : s.getReg .x25 = BitVec.ofNat 64 idx) :
    SimRun verifyImage s (htNodeHashM 3 0 0 8 (order idx nd3 sib).1 (order idx nd3 sib).2) 36 (fun t raw c =>
      t.pc = l3pc 26 ∧ HoutAt t raw ∧ t.getReg .x12 = ADDR_HOUT ∧ RegsPreserved l3HashClob s t ∧
      MemEqOutside [(0x1000, 0x1060)] s t ∧ Cost c 35 1) := by
  have hid : ∀ r ∈ l3HashClob, r ∈ l3HashClob := fun _ h => h
  have s1 := stpL3 l3b4 (by decide) s hpc (by simp [Result.obligs, l3b4.res, Oblig.all])
  have p1 : (l3b4.res.toState s).pc = if idx % 2 = 0 then l3pc 6 else l3pc 13 := by
    simp only [Result.toState, SymState.toState_pc, l3b4.res, E.eval, BinOp.eval, CmpOp.eval, hx25, and_one]
    rcases Nat.mod_two_eq_zero_or_one idx with h | h <;> simp [h]
  have r1 : RegsPreserved [.x7] s (l3b4.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : ∀ a, (l3b4.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  generalize l3b4.res.toState s = u at *
  have und := nrKeep hnd r1 (by decide)
  have us0 : u.getReg .x5 = nodeLo0 sib := (r1 .x5 (by decide)).trans hs0
  have us1 : u.getReg .x6 = nodeLo1 sib := (r1 .x6 (by decide)).trans hs1
  obtain ⟨v, n, hn, s2, vp, va1, va2, vr, vm⟩ : ∃ v n, n ≤ 7 ∧ Steps verifyImage u n n v ∧ v.pc = l3pc 19 ∧
      NodeRegs v .x12 .x13 .x14 (order idx nd3 sib).1 ∧ NodeRegs v .x15 .x16 .x17 (order idx nd3 sib).2 ∧
      RegsPreserved [.x12, .x13, .x14, .x15, .x16, .x17] u v ∧ ∀ a, v.getMem a = u.getMem a := by
    rcases Nat.mod_two_eq_zero_or_one idx with h | h
    · rw [if_pos h] at p1
      refine ⟨_, _, by decide, stpL3 l3b6 (by decide) u p1 (by simp [Result.obligs, l3b6.res, Oblig.all]), rfl, ?_, ?_,
        SymState.regsPreserved rfl u _, SymState.memEq_of_nil rfl u _⟩
      · simp only [order, if_pos h]; exact ⟨und.1, und.2.1, und.2.2⟩
      · simp only [order, if_pos h]; exact ⟨us0, us1, hs2.symm⟩
    · rw [if_neg (by omega)] at p1
      refine ⟨_, _, by decide, stpL3 l3b13 (by decide) u p1 (by simp [Result.obligs, l3b13.res, Oblig.all]), rfl, ?_, ?_,
        SymState.regsPreserved rfl u _, SymState.memEq_of_nil rfl u _⟩
      · simp only [order, if_neg (show ¬ idx % 2 = 0 by omega)]; exact ⟨us0, us1, hs2.symm⟩
      · simp only [order, if_neg (show ¬ idx % 2 = 0 by omega)]; exact ⟨und.1, und.2.1, und.2.2⟩
  have s3 := stpL3 l3b19 (by decide) v vp (by simp [Result.obligs, l3b19.res, Oblig.all])
  have r3 : RegsPreserved l3HashClob s (l3b19.res.toState v) :=
    ((r1.mono (by decide)).trans vr hid (by decide)).trans (SymState.regsPreserved (clob := l3HashClob) rfl v _) hid hid
  have m3 : ∀ a, (l3b19.res.toState v).getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl v _ a).trans ((vm a).trans (m1 a))
  have wpc : (l3b19.res.toState v).pc = VF_PC_hash_merge_m := rfl
  have wra : (l3b19.res.toState v).getReg .x1 = l3pc 26 := rfl
  have wa0 : (l3b19.res.toState v).getReg .x10 = packHdr0 0 KIND_H_HT 3 0 8 0 0 := by
    simp only [Result.toState, SymState.toState_getReg, l3b19.res, RegFile.get, E.eval, BinOp.eval]; decide
  have wa1 : (l3b19.res.toState v).getReg .x11 = BitVec.ofNat 64 0 := rfl
  have w1 : NodeRegs (l3b19.res.toState v) .x12 .x13 .x14 (order idx nd3 sib).1 := va1
  have w2 : NodeRegs (l3b19.res.toState v) .x15 .x16 .x17 (order idx nd3 sib).2 := va2
  have s123 := (s1.trans s2).trans s3
  generalize l3b19.res.toState v = w at *
  rw [htNodeHashM_single (by decide)]
  have hm := hashMergeM_spec_buf codeAt_VF_hash_merge_m w wpc KIND_H_HT 3 0 0 8 _ _ wa0 wa1 w1.1 w1.2.1 w1.2.2 w2.1 w2.2.1 w2.2.2
  refine (simPre s123 hm (Q := _) ?_).conseq (by change 2 + n + 7 + 20 ≤ 36; omega) (fun _ _ _ h _ => h)
  rintro t raw c ⟨tpc, h0, h8, h16, h24, tr, tm, _, t12, _, _, rfl⟩
  refine ⟨tpc.trans (by rw [wra]; decide), fun i hi => ?_, t12, r3.trans tr hid (by decide), fun a ha => (tm a ha).trans (m3 a), ?_⟩
  · interval_cases i
    · simpa using h0
    · exact h8
    · exact h16
    · exact h24
  · simp only [Cost, ExecCost.add, ORACLE_QUERY_RISCV_CYCLES]; change 2 + n + 7 + (19 + 130 * 1) ≤ _ ∧ _; omega

/-- Full `vf_l3_root` call from `pcv 224` (`jal ra, VF_PC_l3_root`) through `pcv 225` (`jal zero, pcv 227`). -/
theorem vf_l3_root_call (V : Env s0 gd p authTop) {pk : PublicKey} {carry : Nat} {s : MachineState} {nd3 : Node}
    (hpk : PkInMem s0 pk) (hat0 : authTopJoin p.authTopRem carry 0 = some authTop) (hF : Fr s0 s)
    (hpc : s.pc = pcv 224) (hnd : NodeRegs s .x20 .x21 .x22 nd3) (hx24 : s.getReg .x24 = ADDR_AUTH_TOP)
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 (leafIdx 3 gd.pos.lf3.val / 2 ^ (8 - shallow 3 gd.pos.lf3.val))) :
    SimRun verifyImage s (verifyTopOptM pk gd.pos.lf3.val nd3 p.authTopRem carry authTop) 99 (fun t o c =>
      t.pc = pcv 227 ∧ RegsPreserved allClob s t ∧ MemEqOutside [(0x1000, 0x1060)] s t ∧ Cost c 97 2 ∧
      match o with
      | none => t.getReg .x10 = 0#64
      | some raw => t.getReg .x10 = 1#64 ∧ HoutAt t raw) := by
  have hid : ∀ r ∈ allClob, r ∈ allClob := fun _ h => h
  obtain ⟨hv0, htop0_eq⟩ := authTopJoin_zero_eq hat0
  set v0 : Nat := 2 * p.authTopRem * HMSG_T + carry with hv0_def
  obtain ⟨hw0_0, hw0_1, hw0_2⟩ := authTop_node_words hv0
  rw [← htop0_eq] at hw0_0 hw0_1 hw0_2
  -- `b231` (`jal ra, VF_PC_l3_root`) + `l3b0` (`0..3`)
  have s1 := stp b231 (by decide) s hpc (by simp [Result.obligs, b231.res, Oblig.all])
  have r1 : RegsPreserved [.x1] s (b231.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : ∀ a, (b231.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have p1 : (b231.res.toState s).pc = l3pc 0 := rfl
  have u24 : (b231.res.toState s).getReg .x24 = ADDR_AUTH_TOP := (r1 .x24 (by decide)).trans hx24
  have u25a : (b231.res.toState s).getReg .x25 = BitVec.ofNat 64 (leafIdx 3 gd.pos.lf3.val / 2 ^ (8 - shallow 3 gd.pos.lf3.val)) :=
    (r1 .x25 (by decide)).trans hx25
  have u1a : (b231.res.toState s).getReg .x1 = pcv 225 := rfl
  have unda : NodeRegs (b231.res.toState s) .x20 .x21 .x22 nd3 := nrKeep hnd r1 (by decide)
  generalize b231.res.toState s = s' at *
  have s2 := stpL3 l3b0 (by decide) s' p1 (by
    simp only [Result.obligs, l3b0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, u24, ADDR_AUTH_TOP]
    decide)
  have s12 := s1.trans s2
  have r12 : RegsPreserved allClob s (l3b0.res.toState s') :=
    (r1.mono (by decide)).trans (SymState.regsPreserved (clob := allClob) rfl s' _) hid hid
  have m12 : ∀ a, (l3b0.res.toState s').getMem a = s.getMem a := fun a =>
    (SymState.memEq_of_nil rfl s' _ a).trans (m1 a)
  have gat0 : s.getMem ADDR_AUTH_TOP = nodeLo0 authTop := (V.get hF 0x3520 (by unfold Saf; omega)).trans V.top.1
  have gat1 : s.getMem (ADDR_AUTH_TOP + 8#64) = nodeLo1 authTop :=
    (show s.getMem (ADDR_AUTH_TOP + 8#64) = s0.getMem (ADDR_AUTH_TOP + 8#64) from V.get hF 0x3528 (by unfold Saf; omega)).trans V.top.2.1
  set u := l3b0.res.toState s'
  have upc : u.pc = l3pc 4 := rfl
  have und : NodeRegs u .x20 .x21 .x22 nd3 := nrKeep unda (SymState.regsPreserved (clob := [.x5, .x6, .x23, .x27]) rfl s' _) (by decide)
  have u5 : u.getReg .x5 = nodeLo0 authTop := by
    simp only [u, Result.toState, SymState.toState_getReg, l3b0.res, RegFile.get, E.eval, u24, m1, gat0]
  have u6 : u.getReg .x6 = nodeLo1 authTop := by
    simp only [u, Result.toState, SymState.toState_getReg, l3b0.res, RegFile.get, E.eval, BinOp.eval, u24, m1, gat1]
  have u23 : u.getReg .x23 = 0#64 := rfl
  have u24' : u.getReg .x24 = ADDR_AUTH_TOP := u24
  have u25 : u.getReg .x25 = BitVec.ofNat 64 (leafIdx 3 gd.pos.lf3.val / 2 ^ (8 - shallow 3 gd.pos.lf3.val)) := u25a
  have u27 : u.getReg .x27 = pcv 225 := by
    simp only [u, Result.toState, SymState.toState_getReg, l3b0.res, RegFile.get, E.eval, BinOp.eval, u1a]
  -- attempt 0 hash
  unfold verifyTopOptM
  dsimp only
  have htry0 := simPre s12 (l3_hash_one upc und u5 u6 hw0_2 u25) (Q := fun t raw0 c =>
    t.pc = l3pc 26 ∧ HoutAt t raw0 ∧ t.getReg .x12 = ADDR_HOUT ∧ NodeRegs t .x20 .x21 .x22 nd3 ∧
    t.getReg .x23 = 0#64 ∧ t.getReg .x24 = ADDR_AUTH_TOP ∧
    t.getReg .x25 = BitVec.ofNat 64 (leafIdx 3 gd.pos.lf3.val / 2 ^ (8 - shallow 3 gd.pos.lf3.val)) ∧
    t.getReg .x27 = pcv 225 ∧ RegsPreserved allClob s t ∧ MemEqOutside [(0x1000, 0x1060)] s t ∧ Cost c 40 1) (by
    rintro t raw0 c ⟨tpc, tH, t12, tR, tM, tC⟩
    exact ⟨tpc, tH, t12, nrKeep und tR (by decide), (tR .x23 (by decide)).trans u23, (tR .x24 (by decide)).trans u24',
      (tR .x25 (by decide)).trans u25, (tR .x27 (by decide)).trans u27, r12.trans tR hid (by decide),
      fun a ha => (tM a ha).trans (m12 a), costMono (costAdd (costSteps _ _) tC) (by decide) (by decide)⟩)
  refine (SimRun.bind_flat htry0 (m₂ := 58) (fun t raw0 c1 ht _ => ?_)).conseq (by decide) (fun _ _ _ h _ => h)
  obtain ⟨tpc, tH, t12, tnd, t23, t24, t25, t27, tR, tM, tC⟩ := ht
  have hFt : Fr s0 t := hF.step tM (by simp)
  have htpk : PkInMem t pk := hFt.pk V hpk
  -- finish helper from `.ok` (`l3pc 47`) or `.fail` (`l3pc 45`) to `pcv 227`
  have finOk : ∀ (w : MachineState), w.pc = l3pc 47 → w.getReg .x27 = pcv 225 →
      ∃ z, Steps verifyImage w 3 3 z ∧ z.pc = pcv 227 ∧ z.getReg .x10 = 1#64 ∧ RegsPreserved [.x10] w z ∧ ∀ a, z.getMem a = w.getMem a := by
    intro w wpc w27
    have sa := stpL3 l3b47 (by decide) w wpc (by simp [Result.obligs, l3b47.res, Oblig.all])
    have pa : (l3b47.res.toState w).pc = pcv 225 := by
      simp only [Result.toState, SymState.toState_pc, l3b47.res, E.eval, BinOp.eval, w27]; decide
    have sb := stp b232 (by decide) (l3b47.res.toState w) pa (by simp [Result.obligs, b232.res, Oblig.all])
    exact ⟨b232.res.toState (l3b47.res.toState w), sa.trans sb, rfl, rfl,
      (SymState.regsPreserved (clob := [.x10]) rfl w _).trans (SymState.regsPreserved (clob := [.x10]) rfl _ _) (fun _ h => h) (fun _ h => h),
      fun a => (SymState.memEq_of_nil rfl _ _ a).trans (SymState.memEq_of_nil rfl w _ a)⟩
  have finFail : ∀ (w : MachineState), w.pc = l3pc 45 → w.getReg .x27 = pcv 225 →
      ∃ z, Steps verifyImage w 3 3 z ∧ z.pc = pcv 227 ∧ z.getReg .x10 = 0#64 ∧ RegsPreserved [.x10] w z ∧ ∀ a, z.getMem a = w.getMem a := by
    intro w wpc w27
    have sa := stpL3 l3b45 (by decide) w wpc (by simp [Result.obligs, l3b45.res, Oblig.all])
    have pa : (l3b45.res.toState w).pc = pcv 225 := by
      simp only [Result.toState, SymState.toState_pc, l3b45.res, E.eval, BinOp.eval, w27]; decide
    have sb := stp b232 (by decide) (l3b45.res.toState w) pa (by simp [Result.obligs, b232.res, Oblig.all])
    exact ⟨b232.res.toState (l3b45.res.toState w), sa.trans sb, rfl, rfl,
      (SymState.regsPreserved (clob := [.x10]) rfl w _).trans (SymState.regsPreserved (clob := [.x10]) rfl _ _) (fun _ h => h) (fun _ h => h),
      fun a => (SymState.memEq_of_nil rfl _ _ a).trans (SymState.memEq_of_nil rfl w _ a)⟩
  -- `l3b26`: `bne s7, zero, .ok` (not taken since `s7 = 0`)
  have s26 := stpL3 l3b26 (by decide) t tpc (by simp [Result.obligs, l3b26.res, Oblig.all])
  have p26 : (l3b26.res.toState t).pc = l3pc 27 := by
    simp only [Result.toState, SymState.toState_pc, l3b26.res, E.eval, CmpOp.eval, t23]; decide
  have r26 : RegsPreserved [] t (l3b26.res.toState t) := SymState.regsPreserved rfl t _
  have m26 : ∀ a, (l3b26.res.toState t).getMem a = t.getMem a := SymState.memEq_of_nil rfl t _
  set t1 := l3b26.res.toState t
  -- `l3b27`: compare word 0
  have s27 := stpL3 l3b27 (by decide) t1 p26 (by
    simp only [Result.obligs, l3b27.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, r26 .x12 (by decide), t12, ADDR_HOUT]
    decide)
  have r27 : RegsPreserved [.x5, .x6] t (l3b27.res.toState t1) :=
    (r26.mono (by decide)).trans (SymState.regsPreserved (clob := [.x5, .x6]) rfl t1 _) (fun _ h => h) (fun _ h => h)
  have m27 : ∀ a, (l3b27.res.toState t1).getMem a = t.getMem a := fun a => (SymState.memEq_of_nil rfl t1 _ a).trans (m26 a)
  have e0 : t1.getMem ADDR_HOUT = raw0.extractLsb' 0 64 := (m26 _).trans (by simpa using tH 0 (by decide))
  have e1 : t1.getMem (ADDR_HOUT + 8#64) = raw0.extractLsb' 64 64 := (m26 _).trans (tH 1 (by decide))
  have p27 : (l3b27.res.toState t1).pc = if raw0.extractLsb' 0 64 = pk.extractLsb' 0 64 then l3pc 30 else l3pc 34 := by
    have hpc27 : (l3b27.res.toState t1).pc = if (t1.getMem ADDR_HOUT != t1.getMem 32#64) then l3pc 34 else l3pc 30 := by
      simp only [Result.toState, SymState.toState_pc, l3b27.res, E.eval, BinOp.eval, CmpOp.eval, r26 .x12 (by decide), t12]
    rw [hpc27, e0, m26 32#64, htpk.1]
    by_cases h0 : raw0.extractLsb' 0 64 = pk.extractLsb' 0 64
    · rw [if_pos h0, if_neg (by simp [h0])]
    · rw [if_neg h0, if_pos (by simp [h0])]
  -- Branch on `pkRootOf raw0 == pk`
  rw [beq_pkRoot]
  by_cases hmatch : raw0.extractLsb' 0 64 = pk.extractLsb' 0 64 ∧ raw0.extractLsb' 64 64 = pk.extractLsb' 64 64
  · rw [if_pos (by simp [hmatch.1, hmatch.2])]
    rw [if_pos hmatch.1] at p27
    set t2 := l3b27.res.toState t1
    have s30 := stpL3 l3b30 (by decide) t2 p27 (by
      simp only [Result.obligs, l3b30.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, r27 .x12 (by decide), t12, ADDR_HOUT]
      decide)
    have p30 : (l3b30.res.toState t2).pc = l3pc 33 := by
      have hpc30 : (l3b30.res.toState t2).pc = if (t2.getMem (ADDR_HOUT + 8#64) != t2.getMem 40#64) then l3pc 34 else l3pc 33 := by
        simp only [Result.toState, SymState.toState_pc, l3b30.res, E.eval, BinOp.eval, CmpOp.eval, r27 .x12 (by decide), t12]
      rw [hpc30, m27, m27, tH 1 (by decide), htpk.2, if_neg (by simp [hmatch.2])]
    have r30 : RegsPreserved [.x5, .x6] t (l3b30.res.toState t2) :=
      r27.trans (SymState.regsPreserved (clob := [.x5, .x6]) rfl t2 _) (fun _ h => h) (fun _ h => h)
    have m30 : ∀ a, (l3b30.res.toState t2).getMem a = t.getMem a := fun a => (SymState.memEq_of_nil rfl t2 _ a).trans (m27 a)
    have s33 := stpL3 l3b33 (by decide) (l3b30.res.toState t2) p30 (by simp [Result.obligs, l3b33.res, Oblig.all])
    have r33 : RegsPreserved [.x5, .x6] t (l3b33.res.toState (l3b30.res.toState t2)) :=
      r30.trans (SymState.regsPreserved (clob := [.x5, .x6]) rfl _ _) (fun _ h => h) (fun _ h => h)
    have m33 : ∀ a, (l3b33.res.toState (l3b30.res.toState t2)).getMem a = t.getMem a := fun a =>
      (SymState.memEq_of_nil rfl _ _ a).trans (m30 a)
    obtain ⟨z, sz, zpc, z10, zr, zm⟩ := finOk _ rfl ((r33 .x27 (by decide)).trans t27)
    refine (simPure _ ((((s26.trans s27).trans s30).trans s33).trans sz) ⟨zpc,
      (tR.trans r33 hid (by decide)).trans zr hid (by decide),
      fun a ha => ((zm a).trans (m33 a)).trans (tM a ha),
      costMono (costAdd tC (costSteps _ _)) (by decide) (by decide),
      z10, fun i hi => ((zm _).trans (m33 _)).trans (tH i hi)⟩).conseq (by decide) (fun _ _ _ h _ => h)
  · rw [if_neg (by intro h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact hmatch h)]
    -- Reach `l3pc 34` (`.miss`) in ≤ 7 steps
    obtain ⟨tm, km, hkm, stm, tmpc, tmr, tmm⟩ : ∃ tm km, km ≤ 7 ∧ Steps verifyImage t km km tm ∧ tm.pc = l3pc 34 ∧
        RegsPreserved [.x5, .x6] t tm ∧ ∀ a, tm.getMem a = t.getMem a := by
      by_cases h0 : raw0.extractLsb' 0 64 = pk.extractLsb' 0 64
      · rw [if_pos h0] at p27
        have h1 : raw0.extractLsb' 64 64 ≠ pk.extractLsb' 64 64 := fun h => hmatch ⟨h0, h⟩
        set t2 := l3b27.res.toState t1
        have s30 := stpL3 l3b30 (by decide) t2 p27 (by
          simp only [Result.obligs, l3b30.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, r27 .x12 (by decide), t12, ADDR_HOUT]
          decide)
        have p30 : (l3b30.res.toState t2).pc = l3pc 34 := by
          have hpc30 : (l3b30.res.toState t2).pc = if (t2.getMem (ADDR_HOUT + 8#64) != t2.getMem 40#64) then l3pc 34 else l3pc 33 := by
            simp only [Result.toState, SymState.toState_pc, l3b30.res, E.eval, BinOp.eval, CmpOp.eval, r27 .x12 (by decide), t12]
          rw [hpc30, m27, m27, tH 1 (by decide), htpk.2, if_pos (by simp [h1])]
        exact ⟨_, 7, by decide, (s26.trans s27).trans s30, p30,
          r27.trans (SymState.regsPreserved (clob := [.x5, .x6]) rfl t2 _) (fun _ h => h) (fun _ h => h),
          fun a => (SymState.memEq_of_nil rfl t2 _ a).trans (m27 a)⟩
      · rw [if_neg h0] at p27
        exact ⟨_, 4, by decide, s26.trans s27, p27, r27, m27⟩
    -- Execute `l3b34` (`34..44`): compute `authTop1 = authTop0 + HMSG_T` and range-check `< 70 * 2^120`
    have tm24 : tm.getReg .x24 = ADDR_AUTH_TOP := (tmr .x24 (by decide)).trans t24
    have s34 := stpL3 l3b34 (by decide) tm tmpc (by
      simp only [Result.obligs, l3b34.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, tm24, ADDR_AUTH_TOP]
      decide)
    set tm1 := l3b34.res.toState tm
    have r34 : RegsPreserved allClob s tm1 :=
      (tR.trans tmr hid (by decide)).trans (SymState.regsPreserved (clob := allClob) rfl tm _) hid hid
    have m34 : MemEqOutside [(0x1000, 0x1060)] s tm1 := fun a ha =>
      ((SymState.memEq_of_nil rfl tm _ a).trans (tmm a)).trans (tM a ha)
    have hT_mem : tm.getMem 16776528#64 = BitVec.ofNat 64 HMSG_T := by
      rw [tmm, V.get hFt 0xfffd50 (by unfold Saf; omega)]
      exact (V.ro 70 (by decide)).trans (by decide +kernel)
    have hlo_mem : tm.getMem ADDR_AUTH_TOP = BitVec.ofNat 64 (v0 % 2 ^ 64) := by
      rw [tmm, V.get hFt 0x3520 (by unfold Saf; omega), V.top.1, hw0_0]
    have hhi_mem : tm.getMem (ADDR_AUTH_TOP + 8#64) = BitVec.ofNat 64 (v0 / 2 ^ 64) := by
      rw [tmm, show t.getMem (ADDR_AUTH_TOP + 8#64) = s0.getMem (ADDR_AUTH_TOP + 8#64) from V.get hFt 0x3528 (by unfold Saf; omega), V.top.2.1, hw0_1]
    have hv1_lt128 : HMSG_T + v0 < 2 ^ 128 := by
      have : MERKLE_RADIX 1 = 70 * 2 ^ 120 := rfl
      have : HMSG_T = 116484 := rfl
      omega
    obtain ⟨ha0, ha1⟩ := u128_add_eq (A := HMSG_T) (B := v0) hv1_lt128
    have hT_mod : HMSG_T % 2 ^ 64 = HMSG_T := by decide
    have hT_div : HMSG_T / 2 ^ 64 = 0 := by decide
    rw [hT_mod] at ha0 ha1; rw [hT_div] at ha1
    rw [BitVec.add_comm (BitVec.ofNat 64 HMSG_T)] at ha0 ha1
    rw [BitVec.zero_add] at ha1
    have hadd_comm : HMSG_T + v0 = (2 * p.authTopRem + 1) * HMSG_T + carry := by
      rw [hv0_def, Nat.add_mul, Nat.one_mul]; omega
    rw [hadd_comm] at ha0 ha1 hv1_lt128
    set v1 : Nat := (2 * p.authTopRem + 1) * HMSG_T + carry with hv1_def
    have tm1_5 : tm1.getReg .x5 = BitVec.ofNat 64 (v1 % 2 ^ 64) := by
      rw [← ha0]
      simp only [tm1, Result.toState, SymState.toState_getReg, l3b34.res, RegFile.get, E.eval, BinOp.eval, tm24, ADDR_AUTH_TOP, hT_mem, hlo_mem]
    have tm1_6 : tm1.getReg .x6 = BitVec.ofNat 64 (v1 / 2 ^ 64) := by
      rw [← ha1]
      simp only [tm1, Result.toState, SymState.toState_getReg, l3b34.res, RegFile.get, E.eval, BinOp.eval, tm24, ADDR_AUTH_TOP, hT_mem, hlo_mem, hhi_mem]
    have tm1_23 : tm1.getReg .x23 = 1#64 := rfl
    have hcmp70 := authTop_cmp_70 hv1_lt128
    have tm1_pc : tm1.pc = if v1 < MERKLE_RADIX 1 then l3pc 4 else l3pc 45 := by
      have hpc34 : tm1.pc = if BitVec.ult (tm1.getReg .x6 >>> 56) 70#64 = true then l3pc 4 else l3pc 45 := rfl
      rw [hpc34, tm1_6]
      by_cases hv1 : v1 < MERKLE_RADIX 1
      · rw [if_pos hv1, if_pos (hcmp70.2 hv1)]
      · rw [if_neg hv1, if_neg (fun hc => hv1 (hcmp70.1 hc))]
    have tm1_nd : NodeRegs tm1 .x20 .x21 .x22 nd3 :=
      nrKeep (nrKeep tnd tmr (by decide)) (SymState.regsPreserved (clob := [.x5, .x6, .x7, .x23, .x28, .x29, .x30, .x31]) rfl tm _) (by decide)
    have tm1_25 : tm1.getReg .x25 = BitVec.ofNat 64 (leafIdx 3 gd.pos.lf3.val / 2 ^ (8 - shallow 3 gd.pos.lf3.val)) :=
      (SymState.regsPreserved (clob := [.x5, .x6, .x7, .x23, .x28, .x29, .x30, .x31]) rfl tm _ .x25 (by decide)).trans ((tmr .x25 (by decide)).trans t25)
    have tm1_27 : tm1.getReg .x27 = pcv 225 :=
      (SymState.regsPreserved (clob := [.x5, .x6, .x7, .x23, .x28, .x29, .x30, .x31]) rfl tm _ .x27 (by decide)).trans ((tmr .x27 (by decide)).trans t27)
    unfold authTopJoin
    dsimp only
    rw [← hv1_def]
    by_cases hv1 : v1 < MERKLE_RADIX 1
    · rw [if_pos hv1] at tm1_pc ⊢
      obtain ⟨hw1_0, hw1_1, hw1_2⟩ := authTop_node_words hv1
      have htry1 := simPre (stm.trans s34) (l3_hash_one tm1_pc tm1_nd (tm1_5.trans hw1_0.symm) (tm1_6.trans hw1_1.symm) hw1_2 tm1_25)
        (Q := fun y raw1 c2 => y.pc = l3pc 26 ∧ HoutAt y raw1 ∧ y.getReg .x23 = 1#64 ∧ y.getReg .x27 = pcv 225 ∧
          RegsPreserved allClob s y ∧ MemEqOutside [(0x1000, 0x1060)] s y ∧ Cost c2 53 1) (by
        rintro y raw1 c2 ⟨ypc, yH, _, yR, yM, yC⟩
        exact ⟨ypc, yH, (yR .x23 (by decide)).trans tm1_23, (yR .x27 (by decide)).trans tm1_27,
          r34.trans yR hid (by decide), fun a ha => (yM a ha).trans (m34 a ha),
          costMono (costAdd (costSteps _ _) yC) (by change km + 11 + 35 ≤ 53; omega) (by decide)⟩)
      refine (SimRun.bind_flat htry1 (m₂ := 4) (fun y raw1 c2 hy _ => ?_)).conseq (by change km + 11 + 36 + 4 ≤ 58; omega) (fun _ _ _ h _ => h)
      obtain ⟨ypc, yH, y23, y27, yR, yM, yC⟩ := hy
      have sy26 := stpL3 l3b26 (by decide) y ypc (by simp [Result.obligs, l3b26.res, Oblig.all])
      have py26 : (l3b26.res.toState y).pc = l3pc 47 := by
        simp only [Result.toState, SymState.toState_pc, l3b26.res, E.eval, CmpOp.eval, y23]; decide
      have ry26 : RegsPreserved [] y (l3b26.res.toState y) := SymState.regsPreserved rfl y _
      have my26 : ∀ a, (l3b26.res.toState y).getMem a = y.getMem a := SymState.memEq_of_nil rfl y _
      obtain ⟨z, sz, zpc, z10, zr, zm⟩ := finOk _ py26 ((ry26 .x27 (by decide)).trans y27)
      exact simPure _ (sy26.trans sz) ⟨zpc, (yR.trans ry26 hid (by decide)).trans zr hid (by decide),
        fun a ha => ((zm a).trans (my26 a)).trans (yM a ha),
        costMono (costAdd tC (costAdd yC (costSteps _ _))) (by decide) (by decide),
        z10, fun i hi => ((zm _).trans (my26 _)).trans (yH i hi)⟩
    · rw [if_neg hv1] at tm1_pc ⊢
      obtain ⟨z, sz, zpc, z10, zr, zm⟩ := finFail _ tm1_pc tm1_27
      exact (simPure _ ((stm.trans s34).trans sz) ⟨zpc, r34.trans zr hid (by decide),
        fun a ha => (zm a).trans (m34 a ha),
        costMono (costAdd tC (costSteps _ _)) (by change 40 + (km + 11 + 3) ≤ 97; omega) (by decide), z10⟩).conseq (by change km + 11 + 3 ≤ 58; omega) (fun _ _ _ h _ => h)

/-! ### One layer -/

theorem verifyLayerM_eq (q : HTPos) (sg : ParsedSig) (l : Nat) (msg : Node × Node) :
    verifyLayerM q sg l msg = (hQuery (wireHWots l (htTree l q.nat) (q.leafAt l) (ctrAt sg l) msg.1 msg.2) >>= fun a => match headO sg l a with
      | none => pure none
      | some (ds, auth0) => (do
          let ends ← seqM (fun c => htChainM l (htTree l q.nat) (q.leafAt l) c (htW l - 1 - ds.getD c 0) (ds.getD c 0) (sg.chainLike (1 + htChainOff l + c))) (htL l) 0
          repHashM (htLeafExtra l) (wireWotsLeaf l (htTree l q.nat) (q.leafAt l) ends) (wireWotsLeafRep l (htTree l q.nat) (q.leafAt l))) >>= fun la =>
          tailM q sg auth0 l (merkleNodeOf (htLeafExtra l) la)) := by
  unfold verifyLayerM
  refine bind_congr fun a => ?_
  unfold headO
  rcases decodeHWots l a with _ | ⟨ds, c⟩
  · rfl
  simp only
  cases auth0Join l (sg.carried (l + 1)) c with
  | none => rfl
  | some nd => simp only [bind_assoc]; rfl

/-- Memory that a layer changes: neither the saved return address nor anything that the next layer reads. -/
abbrev lyRng (s0 : MachineState) : List (Nat × Nat) :=
  [(0x1000, 0x1060), (0x1260, 0x1310), (0x1360, 0x1378), (0x1600, 0x1780), (spn s0 - 48, spn s0), (spn s0 + 104, spn s0 + 152)]

theorem layer_spec (V : Env s0 gd p authTop) {s : MachineState} {l : Nat} {msg : Node × Node} (hl : l < 4) (hF : Fr s0 s) (hpc : s.pc = pcv 9)
    (hx2 : s.getReg .x2 = BitVec.ofNat 64 (spn s0)) (hx8 : s.getReg .x8 = BitVec.ofNat 64 l) (hm : MsgAt s0 s msg) :
    SimRun verifyImage s (verifyLayerM gd.pos p l msg) 24399 (fun t o c => RegsPreserved allClob s t ∧ MemEqOutside (lyRng s0) s t ∧
      Cost c 24922 (Counts.lyCost l - shallow l (gd.pos.leafAt l)) ∧
      match o with
      | none => t.pc = pcv 226
      | some r => Done s0 t gd l r) := by
  have hid : ∀ r ∈ allClob, r ∈ allClob := fun _ h => h
  have hsp := V.spn_spec
  have hlf : gd.pos.leafAt l < 1024 := lt_of_lt_of_le (leafAt_lt gd.pos l hl) (by have := (htL_le l hl).2.2.2.2.2.1; omega)
  have hs1 := shallow_le l _ hl (leafAt_lt gd.pos l hl)
  have hH : 9 ≤ htHeight l := by interval_cases l <;> decide
  have sub : ∀ rs : List (Nat × Nat), (∀ r ∈ rs, r ∈ lyRng s0) → ∀ {x y : MachineState}, MemEqOutside rs x y → MemEqOutside (lyRng s0) x y :=
    fun rs h x y hxy a ha => hxy a fun r hr => ha r (h r hr)
  have big : ∀ {t : MachineState}, MemEqOutside (lyRng s0) s t → Fr s0 t := fun h => hF.step h (by
    simp only [rng, stk, hsp.2.2.2, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left]
    omega)
  rw [verifyLayerM_eq]
  have h1 := SimRun.then_steps_var (M := 13060) (head_hash V hl hF hpc hx2 hx8 hm.1 hm.2)
    (Q := fun t a c => LR s0 l (htTree l gd.pos.nat) (gd.pos.leafAt l) t ∧ RegsPreserved allClob s t ∧ MemEqOutside (lyRng s0) s t ∧ Cost c 13632 1 ∧
      match headO p l a with
      | none => t.pc = pcv 226
      | some (ds, nd) => t.pc = pcv 87 ∧ WotsOK l ds ∧ WDigs t ds (htL l) ∧ NdA t 0x1360 nd) (by
    rintro u a c ⟨u1, u2, u3, u4, u5, u6, u7⟩ _
    obtain ⟨t, n, cyc, hn, hcyc, st, tr, tm, hT⟩ := head_ans V hl (hF.step u6 (by simp)) u1 u2 u3 u4
    exact ⟨n, cyc, t, hn, st, u3.keep tr (by decide), (u5.mono (by decide)).trans tr hid (by decide), (sub _ (by simp) u6).trans (sub _ (by simp) tm),
      costMono (costAdd u7 (costSteps _ _)) (by omega) (by decide), hT⟩)
  refine (SimRun.bind_flat h1 (m₂ := 10430 + 860) (fun t a c ht _ => ?_)).conseq (by decide) (fun _ _ _ h _ => h)
  obtain ⟨t1, t2, t3, t4, t5⟩ := ht
  cases hO : headO p l a with
  | none =>
    rw [hO] at t5
    exact (simPure _ (Steps.refl t) ⟨t2, t3, costMono (costAdd t4 (costSteps 0 0)) (by decide) (by unfold Counts.lyCost; omega), t5⟩).conseq (by decide) (fun _ _ _ h _ => h)
  | some x =>
    obtain ⟨ds, nd⟩ := x
    rw [hO] at t5
    obtain ⟨q1, q2, q3, q4⟩ := t5
    refine SimRun.bind_flat (leaf_spec V hl hlf q2 (big t3) t1 q3 q1) (fun u la c' hu _ => ?_)
    obtain ⟨u1, u2, u3, u4, u5⟩ := hu
    have mu := t3.trans (sub _ (by simp) u4)
    have n0 : NdA u 0x1360 nd := by
      have mq : ∀ n, 0x1360 ≤ n → n < 0x1378 → u.getMem (BitVec.ofNat 64 n) = t.getMem (BitVec.ofNat 64 n) := fun n h1 h2 =>
        u4 _ (by intro r hr; simp at hr; rw [bv_ofNat_toNat_of_lt (by omega)]; rcases hr with rfl | rfl <;> simp only <;> omega)
      exact ⟨(mq _ (by omega) (by omega)).trans q4.1, (mq _ (by omega) (by omega)).trans q4.2.1, (mq _ (by omega) (by omega)).trans q4.2.2⟩
    refine (tail_spec V (big mu) hl (t1.keep u3 (by decide)) u1 u2 n0).conseq le_rfl ?_
    rintro v o k ⟨r, rfl, v1, v2, v3, v4⟩ _
    exact ⟨(t2.trans u3 hid (by decide)).trans v2 hid hid, mu.trans (sub _ (by simp) v3),
      costMono (costAdd t4 (costAdd u5 v4)) (by decide) (by unfold Counts.lyCost; omega), v1⟩

/-! ### All layers -/

/-- Compressions of layers `l` to `l + n`, plus at most 2 for `verifyTopOptM` after layer 3. -/
def blks (q : HTPos) : Nat → Nat → Nat
  | 0, l => Counts.lyCost l - shallow l (q.leafAt l) + 2
  | n + 1, l => (Counts.lyCost l - shallow l (q.leafAt l)) + blks q n (l + 1)

theorem blks_total (q : HTPos) : blks q 3 0 = 1726 - q.sh := by
  have hT := Counts.layers_total
  have hs0 : shallow 0 (q.leafAt 0) = 0 := by unfold shallow; rw [if_neg (by have := q.lf0.isLt; simp only [HTPos.leafAt, htDeep, htN] at *; omega)]
  have hs2 : shallow 2 (q.leafAt 2) = 0 := by unfold shallow; rw [if_neg (by have := q.lf2.isLt; simp only [HTPos.leafAt, htDeep, htN] at *; omega)]
  have hs1 : shallow 1 (q.leafAt 1) ≤ 1 := shallow_le 1 _ (by decide) (leafAt_lt q 1 (by decide))
  have hs3 : shallow 3 (q.leafAt 3) ≤ 1 := shallow_le 3 _ (by decide) (leafAt_lt q 3 (by decide))
  have hsh : q.sh = shallow 1 (q.leafAt 1) + shallow 3 (q.leafAt 3) := rfl
  have h1 : 1 ≤ Counts.lyCost 1 := by decide
  have h3 : 1 ≤ Counts.lyCost 3 := by decide
  simp only [blks, Nat.zero_add, Nat.reduceAdd, hs0, hs2, Nat.sub_zero]
  omega

theorem layers_spec (V : Env s0 gd p authTop) {pk : PublicKey} {carry : Nat}
    (hpk : PkInMem s0 pk) (hat0 : authTopJoin p.authTopRem carry 0 = some authTop) :
    ∀ (n l : Nat) (msg : Node × Node) (s : MachineState), l + n = 3 → Fr s0 s → s.pc = pcv 9 →
    s.getReg .x2 = BitVec.ofNat 64 (spn s0) → s.getReg .x8 = BitVec.ofNat 64 l → MsgAt s0 s msg →
    SimRun verifyImage s (layersM pk gd.pos p carry authTop n l msg) (24399 * (n + 1) + 99) (fun t o c =>
      t.pc = pcv 227 ∧ RegsPreserved allClob s t ∧ MemEqOutside (lyRng s0) s t ∧
      Cost c (24922 * (n + 1) + 97) (blks gd.pos n l) ∧
      match o with
      | none => t.getReg .x10 = 0#64
      | some raw => t.getReg .x10 = 1#64 ∧ HoutAt t raw) := by
  have hid : ∀ r ∈ allClob, r ∈ allClob := fun _ h => h
  have hsp := V.spn_spec
  have big : ∀ {s t : MachineState}, Fr s0 s → MemEqOutside (lyRng s0) s t → Fr s0 t := fun hF h => hF.step h (by
    simp only [rng, stk, hsp.2.2.2, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left]
    omega)
  intro n
  induction n with
  | zero =>
    intro l msg s hn hF hpc hx2 hx8 hm
    rw [layersM]
    refine (SimRun.bind_flat (layer_spec V (by omega) hF hpc hx2 hx8 hm) (m₂ := 99) (fun t o c ht _ => ?_)).conseq (by omega) (fun _ _ _ h _ => h)
    obtain ⟨t1, t2, t3, t4⟩ := ht
    rcases o with _ | r
    · have sb := stp b233 (by decide) t t4 (by simp [Result.obligs, b233.res, Oblig.all])
      exact (simPure _ sb ⟨rfl, t1.trans (SymState.regsPreserved (clob := allClob) rfl t _) hid hid,
        fun a ha => (SymState.memEq_of_nil rfl t _ a).trans (t2 a ha),
        costMono (costAdd t3 (costSteps _ _)) (by change _ + 1 ≤ _; omega) (by simp only [blks]; omega), rfl⟩).conseq (by decide) (fun _ _ _ h _ => h)
    · rcases t4 with ⟨h, _⟩ | ⟨_, q1, q2, q3, q4⟩
      · omega
      · refine (vf_l3_root_call V hpk hat0 (big hF t2) q1 q2 q3 q4).conseq le_rfl ?_
        rintro u o c' ⟨u1, u2, u3, u4, u5⟩ _
        exact ⟨u1, t1.trans u2 hid hid, t2.trans (fun a ha => u3 a (by simp only [List.mem_singleton, forall_eq]; exact ha (0x1000, 0x1060) (by simp))),
          costMono (costAdd t3 u4) (by omega) (by unfold blks; omega), u5⟩
  | succ n ih =>
    intro l msg s hn hF hpc hx2 hx8 hm
    rw [layersM]
    refine (SimRun.bind_flat (layer_spec V (by omega) hF hpc hx2 hx8 hm) (m₂ := 24399 * (n + 1) + 99) (fun t o c ht _ => ?_)).conseq (by omega) (fun _ _ _ h _ => h)
    obtain ⟨t1, t2, t3, t4⟩ := ht
    rcases o with _ | r
    · have sb := stp b233 (by decide) t t4 (by simp [Result.obligs, b233.res, Oblig.all])
      exact (simPure _ sb ⟨rfl, t1.trans (SymState.regsPreserved (clob := allClob) rfl t _) hid hid,
        fun a ha => (SymState.memEq_of_nil rfl t _ a).trans (t2 a ha),
        costMono (costAdd t3 (costSteps _ _)) (by change _ + 1 ≤ _; omega) (by simp only [blks]; omega), rfl⟩).conseq (by change 1 ≤ _; omega) (fun _ _ _ h _ => h)
    · rcases t4 with ⟨_, q1, q2, q3⟩ | ⟨h, _⟩
      swap
      · omega
      refine (ih (l + 1) r t (by omega) (big hF t2) q1 ((t1 .x2 (by decide)).trans hx2) q2 q3).conseq le_rfl ?_
      rintro u o c' ⟨u1, u2, u3, u4, u5⟩ _
      exact ⟨u1, t1.trans u2 hid hid, t2.trans u3, costMono (costAdd t3 u4) (by omega) (by simp only [blks]; omega), u5⟩

/-! ### Entry and exit -/

theorem entry (V : Env s0 gd p authTop) {msg : Node × Node} (hpc : s0.pc = VF_PC_ht_verify) (hL : NodeRegs s0 .x10 .x11 .x12 msg.1) (hR : NodeRegs s0 .x13 .x14 .x15 msg.2) :
    ∃ t, Steps verifyImage s0 9 9 t ∧ t.pc = pcv 9 ∧ t.getReg .x2 = BitVec.ofNat 64 (spn s0) ∧ t.getReg .x8 = BitVec.ofNat 64 0 ∧ MsgAt s0 t msg ∧
      t.getMem (BitVec.ofNat 64 (spn s0)) = s0.getReg .x1 ∧ RegsPreserved [.x2, .x8] s0 t ∧ Fr s0 t := by
  have hsp := V.spn_spec
  have e2 : s0.getReg .x2 = BitVec.ofNat 64 (spn s0 + 160) := by rw [← hsp.2.2.2]; simp
  have hk : ∀ k ≤ 160, s0.getReg .x2 + BitVec.ofNat 64 (2 ^ 64 - 160 + k) = BitVec.ofNat 64 (spn s0 + k) := fun k hk => by
    rw [e2, bv_ofNat_add]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
  have o0 : s0.getReg .x2 + 18446744073709551456#64 = BitVec.ofNat 64 (spn s0 + 0) := hk 0 (by decide)
  have o104 : s0.getReg .x2 + 18446744073709551560#64 = BitVec.ofNat 64 (spn s0 + 104) := hk 104 (by decide)
  have o112 : s0.getReg .x2 + 18446744073709551568#64 = BitVec.ofNat 64 (spn s0 + 112) := hk 112 (by decide)
  have o120 : s0.getReg .x2 + 18446744073709551576#64 = BitVec.ofNat 64 (spn s0 + 120) := hk 120 (by decide)
  have o128 : s0.getReg .x2 + 18446744073709551584#64 = BitVec.ofNat 64 (spn s0 + 128) := hk 128 (by decide)
  have o136 : s0.getReg .x2 + 18446744073709551592#64 = BitVec.ofNat 64 (spn s0 + 136) := hk 136 (by decide)
  have o144 : s0.getReg .x2 + 18446744073709551600#64 = BitVec.ofNat 64 (spn s0 + 144) := hk 144 (by decide)
  have s1 := stp b0 (by decide) s0 hpc (by
    simp only [Result.obligs, b0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, o0, o104, o112, o120, o128, o136, o144]
    exact ⟨sp_valid V 144 (by decide) (by decide), sp_valid V 136 (by decide) (by decide), sp_valid V 128 (by decide) (by decide), sp_valid V 120 (by decide) (by decide), sp_valid V 112 (by decide) (by decide), sp_valid V 104 (by decide) (by decide), sp_valid V 0 (by decide) (by decide)⟩)
  have g : ∀ k < 160, (b0.res.toState s0).getMem (BitVec.ofNat 64 (spn s0 + k)) = if k = 144 then s0.getReg .x15 else if k = 136 then s0.getReg .x14 else
      if k = 128 then s0.getReg .x13 else if k = 120 then s0.getReg .x12 else if k = 112 then s0.getReg .x11 else if k = 104 then s0.getReg .x10 else
      if k = 0 then s0.getReg .x1 else s0.getMem (BitVec.ofNat 64 (spn s0 + k)) := fun k hk => by
    simp only [Result.toState, SymState.toState_getMem, b0.res, memEval, Addr.eval, E.eval, o0, o104, o112, o120, o128, o136, o144]
    simp only [sp_eq V k _ hk, Nat.reduceLT]
  refine ⟨_, s1, rfl, o0, rfl, ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_, SymState.regsPreserved rfl s0 _, fun a ha => ?_⟩
  · exact (g 104 (by decide)).trans hL.1
  · exact (g 112 (by decide)).trans hL.2.1
  · exact (g 120 (by decide)).trans hL.2.2
  · exact (g 128 (by decide)).trans hR.1
  · exact (g 136 (by decide)).trans hR.2.1
  · exact (g 144 (by decide)).trans hR.2.2
  · exact g 0 (by decide)
  · have h := ha (stk s0 208) (by simp)
    simp only [stk, hsp.2.2.2] at h
    apply memEval_eq_of_ne
    simp only [b0.res, List.forall_mem_cons, Addr.eval, E.eval, o0, o104, o112, o120, o128, o136, o144]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;> (rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at h; omega)

/-- `hv_ret`. -/
theorem leave (V : Env s0 gd p authTop) {s : MachineState} (hpc : s.pc = pcv 227) (hx2 : s.getReg .x2 = BitVec.ofNat 64 (spn s0))
    (hra : s.getMem (BitVec.ofNat 64 (spn s0)) = s0.getReg .x1) :
    ∃ t, Steps verifyImage s 3 3 t ∧ t.pc = s0.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x2 = s0.getReg .x2 ∧ RegsPreserved [.x1, .x2] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hsp := V.spn_spec
  have s1 := stp b234 (by decide) s hpc (by
    simp only [Result.obligs, b234.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx2, and_true]
    exact (sp_off (s0 := s0) 0).symm ▸ sp_valid V 0 (by decide) (by decide))
  refine ⟨_, s1, ?_, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · simp only [Result.toState, SymState.toState_pc, b234.res, E.eval, BinOp.eval, hx2, hra]; rfl
  · simp only [Result.toState, SymState.toState_getReg, b234.res, RegFile.get, E.eval, BinOp.eval, hx2]
    refine (sp_off 160).trans ?_
    rw [← hsp.2.2.2]; simp

theorem run_spec (V : Env s0 gd p authTop) {pk : PublicKey} {carry : Nat} {msg : Node × Node}
    (hpk : PkInMem s0 pk) (hat0 : authTopJoin p.authTopRem carry 0 = some authTop)
    (hpc : s0.pc = VF_PC_ht_verify) (hL : NodeRegs s0 .x10 .x11 .x12 msg.1) (hR : NodeRegs s0 .x13 .x14 .x15 msg.2) :
    SimRun verifyImage s0 (layersM pk gd.pos p carry authTop 3 0 msg) 112000 (fun t r c =>
      Ret s0 t allClob (rng s0) ∧ Cost c 110000 (1726 - gd.pos.sh) ∧
      match r with
      | none => t.getReg .x10 = 0#64
      | some raw => t.getReg .x10 = 1#64 ∧ HoutAt t raw) := by
  have hsp := V.spn_spec
  have hbt := blks_total gd.pos
  obtain ⟨u, s1, u1, u2, u3, u4, u5, u6, u7⟩ := entry V hpc hL hR
  have h := simPre s1 (layers_spec V hpk hat0 3 0 msg u rfl u7 u1 u2 u3 u4) (Q := fun t o c =>
      t.pc = pcv 227 ∧ RegsPreserved allClob u t ∧ MemEqOutside (lyRng s0) u t ∧ Cost c 99794 (1726 - gd.pos.sh) ∧
      match o with
      | none => t.getReg .x10 = 0#64
      | some raw => t.getReg .x10 = 1#64 ∧ HoutAt t raw) (fun t o c ⟨h0, h1, h2, h3, h4⟩ =>
      ⟨h0, h1, h2, costMono (costAdd (costSteps _ _) h3) (by decide) (by rw [← hbt]; omega), h4⟩)
  refine (SimRun.then_steps_var (M := 3) h (Q := _) (fun t o c ht _ => ?_)).conseq (by decide) (fun _ _ _ h _ => h)
  obtain ⟨t0, t1, t2, t3, t4⟩ := ht
  have hra : t.getMem (BitVec.ofNat 64 (spn s0)) = s0.getReg .x1 := by
    rw [t2 _ (by
      intro r hr
      rw [bv_ofNat_toNat_of_lt (by omega)]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega), u5]
  obtain ⟨w, sw, w1, w2, w3, w4⟩ := leave V t0 ((t1 .x2 (by decide)).trans u2) hra
  have hret : Ret s0 w allClob (rng s0) := by
    refine ⟨w1, fun r hr => ?_, ?_⟩
    · by_cases h2 : r = .x2
      · rw [h2, w2]
      · have e1 : r ≠ .x1 := fun h => hr (h ▸ by decide)
        have e8 : r ≠ .x8 := fun h => hr (h ▸ by decide)
        rw [w3 r (by simp [h2, e1]), t1 r hr, u6 r (by simp [h2, e8])]
    · refine Fr.step u7 (rs := lyRng s0) (fun a ha => (w4 a).trans (t2 a ha)) ?_
      simp only [rng, stk, hsp.2.2.2, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left]
      omega
  refine ⟨3, 3, w, le_rfl, sw, hret, costMono (costAdd t3 (costSteps _ _)) (by decide) (by omega), ?_⟩
  rcases o with _ | raw
  · exact (w3 .x10 (by decide)).trans t4
  · exact ⟨(w3 .x10 (by decide)).trans t4.1, fun i hi => (w4 _).trans (t4.2 i hi)⟩

end ShrincsGolfCandidate.S2795.Machine.HtVer
