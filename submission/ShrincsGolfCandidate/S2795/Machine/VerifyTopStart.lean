import ShrincsGolfCandidate.S2795.Machine.VerifyTopRun
import ShrincsGolfCandidate.S2795.Machine.RodStart

/-! # The verify program, from its start to `bgs_verify` -/

namespace ShrincsGolfCandidate.S2795.Machine.VerifyTopP

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

variable {pk : PublicKey}

/-- Writes of a block at constant addresses. -/
theorem writes {st : SymState} {ws : List (Nat × Nat)} (s : MachineState) (pc : Word)
    (h : (st.mem.all fun kv => kv.1.base.isNone && ws.any fun w => decide (w.1 ≤ kv.1.off.toNat ∧ kv.1.off.toNat < w.2)) = true) :
    MemEqOutside ws s (st.toState s pc) := by
  refine SymState.memEqOutside s pc fun kv hkv a ha he => ?_
  have h1 := List.all_eq_true.mp h kv hkv
  obtain ⟨⟨b, off⟩, v⟩ := kv
  cases b with
  | some b => simp at h1
  | none =>
    simp only [Option.isNone_none, Bool.true_and, List.any_eq_true, decide_eq_true_eq] at h1
    obtain ⟨w, hw, h2⟩ := h1
    have := ha w hw
    rw [he] at this
    simp only [Addr.eval] at this
    omega

/-- Storing the top sibling, the two tables, then `bgs_verify`, whose result is the argument of `ht_verify`. -/
theorem bgs_run (s : MachineState) (hpc : s.pc = PV 40) (gd : GoodDigest) (p : ParsedSig) (carry : Nat) (top : Node) (hf : Fr pk s)
    (hp : Encodable p) (hat0 : authTopJoin p.authTopRem carry 0 = some top) (hsig : SigInMem s p) (hgd : DigestInMem s gd) (z1 : Zero s 0x10000) (z2 : Zero s 0x28000)
    (t0 : nodeLo0 top = s.getReg .x29) (t1 : nodeLo1 top = s.getReg .x30) (t2 : BitVec.ofNat 64 (nodeHiBit top) = 0#64) :
    Sim s (ftsVerifyM gd p >>= fun m => layersM pk gd.pos p carry top 3 0 m >>= fun o => pure (final pk o)) 189041 186041 Done := by
  refine Sim.steps (blk v46 (by decide) s hpc trivial) 9 (by decide) (by decide) (n := 189032) (K := 186032) ?_
  have hw : MemEqOutside [(0x3520, 0x3538)] s (v46.res.toState s) := writes s _ (by decide)
  set u := v46.res.toState s
  have fu : Fr pk u := hf.next rfl hw (by decide) (by decide)
  have su := sig_keep hsig (eqOn hw (by decide))
  have du := dg_keep hgd (eqOn hw (by decide))
  have au : NodeAt u (BitVec.ofNat 64 0x3520) top := ⟨t0.symm, t1.symm, t2.symm⟩
  have zu1 : Zero u 0x10000 := zero_keep z1 (eqOn hw (by decide))
  have zu2 : Zero u 0x28000 := zero_keep z2 (eqOn hw (by decide))
  -- first table
  obtain ⟨t, k, c, hk, hc, hst, ⟨h1, h2, h3⟩, h4⟩ := buildDp_spec codeAt_VF_build_dp0_only u rfl 1 (by decide) zu1 rfl rfl rfl rfl
  refine Sim.steps hst 23000 hk hc (n := 166032) (K := 163032) ?_
  replace h3 : MemEqOutside [(0x10000, 0x28000)] u t := h3
  have ft := fu.next (h2 .x2 (by decide)) h3 (by decide) (by decide)
  refine Sim.steps (blk v63 (by decide) t (rpc 49 h1 rfl (by decide)) trivial) 5 (by decide) (by decide) (n := 166027) (K := 163027) ?_
  set v := v63.res.toState t
  have fv : Fr pk v := ft.same rfl fun _ => rfl
  have z2' : Zero v 0x28000 := zero_keep zu2 (eqOn (t := t) (s := u) h3 (by decide))
  -- second table
  obtain ⟨w, k', c', hk', hc', hst', ⟨g1, g2, g3⟩, g4⟩ := buildDp_spec codeAt_VF_build_dp0_only v rfl 0 (by decide) z2' rfl rfl rfl rfl
  refine Sim.steps hst' 23000 hk' hc' (n := 143027) (K := 140027) ?_
  replace g3 : MemEqOutside [(0x28000, 0x40000)] v w := g3
  have e1 : MemEqOutside [(0x10000, 0x40000)] u w := fun a ha => by
    have := ha _ (List.mem_singleton.mpr rfl)
    exact (g3 a (by simp only [List.mem_singleton, forall_eq]; omega)).trans (h3 a (by simp only [List.mem_singleton, forall_eq]; omega))
  have d1 : DpInMem w 0x10000 43 387 := dp_keep (s := v) h4 (eqOn g3 (by decide)) (by decide) (by decide)
  have fw : Fr pk w := fv.next (g2 .x2 (by decide)) g3 (by decide) (by decide)
  have sw : SigInMem w p := sig_keep (s := u) (sig_keep su fun _ _ => rfl) (eqOn e1 (by decide))
  have dw : DigestInMem w gd := dg_keep (s := u) (dg_keep du fun _ _ => rfl) (eqOn e1 (by decide))
  have aw := node_keep (s := u) (a := 0x3520) (rs := atR) au (eqOn e1 (by decide)) (by decide) (by decide)
  -- `bgs_verify`
  refine Sim.steps (blk vC (by decide) w (rpc 54 g1 rfl (by decide)) trivial) 1 (by decide) (by decide) (n := 143026) (K := 140026) ?_
  set x := vC.res.toState w
  have hxm : ∀ a, x.getMem a = w.getMem a := fun _ => rfl
  have fx : Fr pk x := fw.same rfl hxm
  have sx : SigInMem x p := sig_keep sw fun _ _ => rfl
  have dx : DigestInMem x gd := dg_keep dw fun _ _ => rfl
  have ax := node_keep (s := w) (t := x) (a := 0x3520) (rs := atR) aw (fun _ _ => rfl) (by decide) (by decide)
  have dA : DpInMem x 0x10000 43 387 := dp_keep (s := w) d1 (fun _ _ => rfl) (by decide) (by decide)
  have dB : DpInMem x (dpA 0) (htW 0) (htV 0) := dp_keep (s := w) g4 (fun _ _ => rfl) (by decide) (by decide)
  have h := bgsVerify_spec x rfl gd p fx.ro sx dx (fx.ok (by decide)) fx.hi
  refine Sim.mono (Sim.bind (n := 31000) (K := 30000) (n' := 112019) (K' := 110019)
    (P := fun t r => t.pc = PV 55 ∧ t.getReg .x2 = x.getReg .x2 ∧ MemEqOutside [(0x1000, 0x1060), (0x1240, 0x1260), (RODATA_LO - 144, RODATA_LO)] x t ∧
      NodeRegs t .x10 .x11 .x12 r.1 ∧ NodeRegs t .x13 .x14 .x15 r.2)
    (SimRun.conseq h le_rfl ?_) ?_) (by decide) (by decide)
  · rintro t r c ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ _
    rw [fx.stk] at h3
    exact ⟨⟨rpc 55 h1 rfl (by decide), h2 .x2 (by decide), h3, h4, h5⟩, h6.1⟩
  · rintro y r ⟨h1, h2, h3, h4, h5⟩
    refine ht_run y h1 gd p carry top r (fx.next h2 h3 (by decide) (by decide)) hp hat0 (sig_keep sx (eqOn h3 (by decide))) (dg_keep dx (eqOn h3 (by decide)))
      (node_keep (rs := atR) ax (eqOn h3 (by decide)) (by decide) (by decide)) (fun l hl => ?_) h4 h5
    have kA : DpInMem y 0x10000 43 387 := dp_keep dA (eqOn h3 (by decide)) (by decide) (by decide)
    have kB : DpInMem y (dpA 0) (htW 0) (htV 0) := dp_keep dB (eqOn h3 (by decide)) (by decide) (by decide)
    rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl
    exacts [kB, kA, kB, kA]

/-- Verification after a good digest. -/
def afterDigest (pk : PublicKey) (p : ParsedSig) (gd : GoodDigest) (carry : Nat) : OracleComp HashSpec Bool :=
  match authTopJoin p.authTopRem carry 0 with
  | none => pure false
  | some top => ftsVerifyM gd p >>= fun m => layersM pk gd.pos p carry top 3 0 m >>= fun o => pure (final pk o)

/-- The carried part of the top sibling. -/
theorem join_run (s : MachineState) (hpc : s.pc = PV 25) (gd : GoodDigest) (p : ParsedSig) (carry : Nat) (hc : carry < HMSG_T) (hf : Fr pk s)
    (hp : Encodable p) (hsig : SigInMem s p) (hgd : DigestInMem s gd) (z1 : Zero s 0x10000) (z2 : Zero s 0x28000)
    (h8 : s.getReg .x8 = BitVec.ofNat 64 carry) : Sim s (afterDigest pk p gd carry) 189067 186067 Done := by
  have hobl : v29.res.obligs s := by
    simp only [Result.obligs, v29.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hf.x2]
    decide
  refine Sim.steps (blk v29 (by decide) s hpc hobl) 26 (by decide) (by decide) (n := 189041) (K := 186041) ?_
  have hr : p.authTopRem < 20 * 2 ^ 104 := hp.2.1
  have hT' : HMSG_T = 116484 := rfl
  have hT : s.getMem (s.getReg .x2 + 560#64) = BitVec.ofNat 64 HMSG_T := by
    rw [hf.x2]; exact (hf.ro 70 (by decide)).trans (by decide +kernel)
  have h2T : s.getMem (s.getReg .x2 + 560#64) <<< 1 = BitVec.ofNat 64 (2 * HMSG_T) := by
    rw [hT]; decide
  have c0 : s.getMem 4240#64 = BitVec.ofNat 64 (p.authTopRem % 2 ^ 64) := (hsig.carried 0 (by decide)).1.trans (by
    apply BitVec.eq_of_toNat_eq; simp [ParsedSig.carried])
  have c1 : s.getMem 4248#64 = BitVec.ofNat 64 (p.authTopRem / 2 ^ 64) := (hsig.carried 0 (by decide)).2
  obtain ⟨-, m2, -, -⟩ := u128_mul_add_merkle (rem := p.authTopRem) (T := 2 * HMSG_T) (carry := carry) (by decide) (by omega) (by rw [hT']; omega)
  obtain ⟨-, -, -, m4⟩ := u128_mul_add_merkle (rem := p.authTopRem) (T := 2 * HMSG_T) (carry := carry) (by decide) (by omega) (by rw [hT']; omega)
  rw [← c0, ← c1, ← h2T, ← h8] at m2 m4
  generalize hV : p.authTopRem * (2 * HMSG_T) + carry = V at m2 m4
  have hVeq : (2 * p.authTopRem + 0) * HMSG_T + carry = V := by rw [← hV, Nat.add_zero, Nat.mul_comm 2, Nat.mul_assoc]
  have hV' : V < 2 ^ 128 := by subst hV; rw [hT']; omega
  have x30 : (v29.res.toState s).getReg .x30 = BitVec.ofNat 64 (V / 2 ^ 64) := m2
  have pc1 : (v29.res.toState s).pc = if (!((v29.res.toState s).getReg .x30 >>> 56).ult 70#64) then PF 39 else PV 40 := rfl
  have hcmp : ((v29.res.toState s).getReg .x30 >>> 56).ult 70#64 = decide (V < MERKLE_RADIX 1) := by
    rw [x30, BitVec.ult, bv_shr_ofNat_toNat _ 56 (by omega), show (70#64 : Word).toNat = 70 from rfl, show MERKLE_RADIX 1 = 70 * 2 ^ 120 from rfl]
    congr 1; rw [eq_iff_iff]; omega
  rw [hcmp] at pc1
  unfold afterDigest
  by_cases h : V < MERKLE_RADIX 1
  · have hat0 : authTopJoin p.authTopRem carry 0 = some (BitVec.ofNat 129 V) := by
      unfold authTopJoin; dsimp only; rw [hVeq, if_pos h]
    rw [decide_eq_true h, if_neg (by decide)] at pc1
    rw [hat0]
    obtain ⟨n0, n1, n2⟩ := m4 (lt_trans h (by decide))
    exact bgs_run _ pc1 gd p carry _ (hf.same rfl fun _ => rfl) hp hat0 (sig_keep hsig fun _ _ => rfl) (dg_keep hgd fun _ _ => rfl) z1 z2 n0 n1 n2
  · have hnone : authTopJoin p.authTopRem carry 0 = none := by
      unfold authTopJoin; dsimp only; rw [hVeq, if_neg h]
    rw [decide_eq_false h, if_pos (by decide)] at pc1
    rw [hnone]
    exact (fail_run 39 _ pc1).mono (by decide) (by decide)

/-- Verification after the first hash call. -/
def afterHash (pk : PublicKey) (p : ParsedSig) (a : BitVec 256) : OracleComp HashSpec Bool :=
  match decodeHMsg a with
  | none => pure false
  | some (gd, carry) => afterDigest pk p gd carry

theorem carry_lt {a : BitVec 256} {gd : GoodDigest} {carry : Nat} (h : decodeHMsg a = some (gd, carry)) : carry < HMSG_T := by
  unfold decodeHMsg at h
  split at h
  · have := congrArg Prod.snd (Option.some.inj h)
    simp only at this
    rw [← this]; exact Nat.mod_lt _ (by decide)
  · cases h

/-- `check_hmsg` and `decode_hmsg_fields`. -/
theorem dig_run (s : MachineState) (hpc : s.pc = PV 21) (p : ParsedSig) (a : BitVec 256) (hf : Fr pk s) (hh : HoutAt s a)
    (hp : Encodable p) (hsig : SigInMem s p) (z1 : Zero s 0x10000) (z2 : Zero s 0x28000) : Sim s (afterHash pk p a) 189743 186743 Done := by
  refine Sim.steps (blk v25 (by decide) s hpc trivial) 1 (by decide) (by decide) (n := 189742) (K := 186742) ?_
  obtain ⟨t, k, c, hk, hc, hst, ⟨h1, h2, h3⟩, h4⟩ := checkHmsg_spec codeAt_VF_check_hmsg (v25.res.toState s) rfl a hf.ro hh
  refine Sim.steps hst 72 (by omega) hc (n := 189670) (K := 186670) ?_
  replace h3 : ∀ b, t.getMem b = s.getMem b := fun b => h3 b (by simp)
  have pt := rpc 22 h1 rfl (by decide)
  have p1 : (v26.res.toState t).pc = if (t.getReg .x10 == 0#64) then PF 22 else PV 23 := rfl
  refine Sim.steps (blk v26 (by decide) t pt trivial) 1 (by decide) (by decide) (n := 189669) (K := 186669) ?_
  unfold afterHash
  cases hd : decodeHMsg a with
  | none =>
    rw [hd] at h4
    rw [h4, if_pos (by decide)] at p1
    exact (fail_run 22 _ p1).mono (by decide) (by decide)
  | some q =>
    obtain ⟨gd, carry⟩ := q
    rw [hd] at h4
    obtain ⟨r0, r1, r2, r3⟩ := h4
    rw [r0, if_neg (by decide)] at p1
    refine Sim.steps (blk v27 (by decide) _ p1 trivial) 2 (by decide) (by decide) (n := 189667) (K := 186667) ?_
    set u := v27.res.toState (v26.res.toState t)
    have hu : ∀ b, u.getMem b = s.getMem b := h3
    have fu : Fr pk u := hf.same (h2 .x2 (by decide)) hu
    obtain ⟨w, k', c', hk', hc', hst', ⟨g1, g2, g3⟩, g4⟩ := decodeHmsgFields_spec codeAt_VF_decode_hmsg_fields u rfl a gd carry
      (hout_keep hh fun b _ => hu b) hd r2 r3
    refine Sim.steps hst' 600 (by omega) hc' (n := 189067) (K := 186067) ?_
    exact join_run w (rpc 25 g1 rfl (by decide)) gd p carry (carry_lt hd) (fu.next (g2 .x2 (by decide)) g3 (by decide) (by decide)) hp
      (sig_keep (sig_keep hsig fun b _ => hu b) (eqOn g3 (by decide))) g4 (zero_keep (zero_keep z1 fun b _ => hu b) (eqOn g3 (by decide)))
      (zero_keep (zero_keep z2 fun b _ => hu b) (eqOn g3 (by decide))) ((g2 .x8 (by decide)).trans r1)

/-- The message hash. -/
theorem hash_run (s : MachineState) (hpc : s.pc = PV 1) (p : ParsedSig) (msg : Message) (hf : Fr pk s) (hmsg : MsgInMem s msg)
    (hp : Encodable p) (hsig : SigInMem s p) (z1 : Zero s 0x10000) (z2 : Zero s 0x28000) :
    Sim s (hQuery (wireHMsg p.r msg) >>= afterHash pk p) 189766 186765 Done := by
  refine Sim.steps (blk v2 (by decide) s hpc trivial) 22 (by decide) (by decide) (n := 189744) (K := 186743) ?_
  have hw : MemEqOutside [(0x1000, 0x1040)] s (v2.res.toState s) := writes s _ (by decide)
  set u := v2.res.toState s with hu
  have hq : hashInput u = wireHMsg p.r msg := by
    refine hashInput_eq_mkQuery u 0x1000#64 1 le_rfl _ rfl rfl (by decide) (by decide) fun j hj => ?_
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [rfl, hsig.r0, hsig.r1, hmsg 0 (by decide), hmsg 1 (by decide), hmsg 2 (by decide), hmsg 3 (by decide), rfl]
  have hh := SimRun.of_hash (ecall_at 20 rfl u rfl) rfl
    (hashArgumentsValid_of u 0x1000#64 0x1040#64 1 rfl rfl rfl le_rfl (by decide) (by decide) (by decide) (by decide)) hq
  refine Sim.bind (n := 1) (K := 0) (n' := 189743) (K' := 186743) (P := fun t a => t = writeHash u a) (SimRun.conseq hh le_rfl ?_) ?_
  · rintro t a c ⟨h1, rfl⟩ _
    exact ⟨h1, le_rfl⟩
  · rintro t a rfl
    have h12 : u.getReg .x12 = 0x1040#64 := rfl
    have hm : MemEqOutside [(0x1000, 0x1060)] s (writeHash u a) := fun b hb => by
      have hb' := hb _ (List.mem_singleton.mpr rfl)
      have ne : ∀ k : Nat, 0x1040 ≤ k → k < 0x1060 → b ≠ BitVec.ofNat 64 k := fun k h1 h2 he => by
        rw [he, bv_ofNat_toNat_of_lt (by omega)] at hb'; omega
      rw [writeHash_getMem_ne u a b (by rw [h12]; exact ne 0x1040 (by decide) (by decide)) (by rw [h12]; exact ne 0x1048 (by decide) (by decide))
        (by rw [h12]; exact ne 0x1050 (by decide) (by decide)) (by rw [h12]; exact ne 0x1058 (by decide) (by decide))]
      exact hw b (by simp only [List.mem_singleton, forall_eq]; omega)
    have hg : ∀ r, (writeHash u a).getReg r = u.getReg r := fun r => writeHash_regsPreserved [] u a r (by simp)
    obtain ⟨w0, w1, w2, w3⟩ := writeHash_getMem_words u a
    refine dig_run _ rfl p a (hf.next (hg .x2) hm (by decide) (by decide)) (fun i hi => ?_) hp (sig_keep hsig (eqOn hm (by decide)))
      (zero_keep z1 (eqOn hm (by decide))) (zero_keep z2 (eqOn hm (by decide)))
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
    exacts [w0, w1, w2, w3]

theorem parsed_eq (msg : Message) (p : ParsedSig) : verifyParsedM pk msg p = hQuery (wireHMsg p.r msg) >>= afterHash pk p := by
  unfold verifyParsedM afterHash afterDigest
  refine bind_congr fun a => ?_
  rcases decodeHMsg a with _ | ⟨gd, carry⟩
  · rfl
  · simp only
    cases authTopJoin p.authTopRem carry 0 <;> rfl

/-- The whole program. -/
theorem all_run (msg : Message) (sig : Sig) : Sim (initialState submission .verify (msg, pk, sig)) (verifyIdeal pk msg sig) 258310 255309 Done := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := verify_init msg pk sig
  set s := initialState submission .verify (msg, pk, sig)
  have hR : RODATA_LO = 0xfffb20 := rfl
  refine Sim.steps (blk v0 (by decide) s h1 trivial) 1 (by decide) (by decide) (n := 258309) (K := 255308) ?_
  obtain ⟨u, sD, pD, u2, uro, um, ur⟩ := Rodec.vf_run (v0.res.toState s) rfl h2 (h6.of_getMem_eq fun _ _ => rfl)
  refine Sim.steps sD 3542 (by decide) (by decide) (n := 254767) (K := 251766) ?_
  have m0 : ∀ a : Word, a.toNat < RODATA_LO → u.getMem a = s.getMem a := fun a ha => (um a ha).trans rfl
  have fu : Fr pk u := ⟨u2, uro, ⟨(m0 _ (by decide)).trans h3.1, (m0 _ (by decide)).trans h3.2⟩⟩
  have x1 : u.getReg .x1 = PV 1 := (ur .x1 (by decide)).trans rfl
  have h4u : MsgInMem u msg := fun i hi => (m0 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (h4 i hi)
  have h5u : readBuffer u 80 S_BYTES = sig :=
    (Rodec.readBuffer_of_mem 80 S_BYTES (by decide) fun a ha => m0 a (lt_of_lt_of_le ha (by decide))).trans h5
  obtain ⟨t, k, c, hk, hc, hst, g4⟩ := unpackSig_spec u pD sig fu.ro h5u (fu.ok (by decide)) fu.hi
  refine Sim.steps hst 65000 hk hc (n := 189767) (K := 186766) ?_
  rw [verifyIdeal_eq]
  cases hd : decodeSig sig with
  | none =>
    -- `unpack_sig` stopped on a fetch fault
    rw [hd] at g4
    exact (Sim.pure (Or.inr ⟨rfl, g4⟩)).mono (by decide) (by decide)
  | some p =>
    rw [hd] at g4
    obtain ⟨⟨g1, g2, g3⟩, gs⟩ := g4
    rw [fu.stk] at g3
    simp only
    rw [parsed_eq]
    have z : ∀ b, 2872 ≤ b → b + 0x18000 ≤ RODATA_LO → Zero u b := fun b h h' a ha ha' => (m0 a (by omega)).trans (h7 a (by omega) (by omega))
    exact (hash_run t (rpc 1 g1 x1 (by decide)) p msg (fu.next (g2 .x2 (by decide)) g3 (by decide) (by decide))
      (msg_keep (s := u) h4u (eqOn g3 (by decide))) (encode_decode hd).1 (sig_keep gs fun _ _ => rfl)
      (zero_keep (s := u) (z 0x10000 (by decide) (by decide)) (eqOn g3 (by decide)))
      (zero_keep (s := u) (z 0x28000 (by decide) (by decide)) (eqOn g3 (by decide)))).mono (by decide) (by decide)

end ShrincsGolfCandidate.S2795.Machine.VerifyTopP
