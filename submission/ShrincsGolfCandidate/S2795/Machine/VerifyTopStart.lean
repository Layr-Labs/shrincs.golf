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

/-- Storing the top sibling, then `bgs_verify`. -/
theorem bgs_run (s : MachineState) (hpc : s.pc = PV 41) (gd : GoodDigest) (p : ParsedSig) (top : Node) (hf : Fr pk s)
    (hp : Encodable p) (hsig : SigInMem s p) (hgd : DigestInMem s gd) (z1 : Zero s 0x10000) (z2 : Zero s 0x28000)
    (t0 : nodeLo0 top = s.getReg .x29) (t1 : nodeLo1 top = s.getReg .x30) (t2 : BitVec.ofNat 64 (nodeHiBit top) = 0#64) :
    Sim s (ftsVerifyM gd p >>= fun m => layersM gd.pos p top 3 0 m >>= fun o => pure (final pk o)) 185041 182041 Done := by
  refine Sim.steps (blk v46 (by decide) s hpc trivial) 6 (by decide) (by decide) (n := 185035) (K := 182035) ?_
  have hw : MemEqOutside [(0x3520, 0x3538)] s (v46.res.toState s) := writes s _ (by decide)
  set u := v46.res.toState s
  have fu : Fr pk u := hf.next rfl hw (by decide) (by decide)
  have su := sig_keep hsig (eqOn hw (by decide))
  have du := dg_keep hgd (eqOn hw (by decide))
  have au : NodeAt u (BitVec.ofNat 64 0x3520) top := ⟨t0.symm, t1.symm, t2.symm⟩
  have zu1 : Zero u 0x10000 := zero_keep z1 (eqOn hw (by decide))
  have zu2 : Zero u 0x28000 := zero_keep z2 (eqOn hw (by decide))
  have h := bgsVerify_spec u rfl gd p fu.ro su du (fu.ok (by decide)) fu.hi
  refine Sim.bind (n := 31000) (K := 30000) (n' := 154035) (K' := 152035)
    (P := fun t r => t.pc = PV 46 ∧ t.getReg .x2 = u.getReg .x2 ∧ MemEqOutside [(0x1000, 0x1060), (0x1240, 0x1260), (RODATA_LO - 144, RODATA_LO)] u t ∧
      NodeRegs t .x10 .x11 .x12 r.1 ∧ NodeRegs t .x13 .x14 .x15 r.2)
    (SimRun.conseq h le_rfl ?_) ?_
  · rintro t r c ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ _
    rw [fu.stk] at h3
    exact ⟨⟨rpc 46 h1 rfl (by decide), h2 .x2 (by decide), h3, h4, h5⟩, h6.1⟩
  · rintro t r ⟨h1, h2, h3, h4, h5⟩
    exact dp_run t h1 gd p top r (fu.next h2 h3 (by decide) (by decide)) hp (sig_keep su (eqOn h3 (by decide))) (dg_keep du (eqOn h3 (by decide)))
      (node_keep (rs := atR) au (eqOn h3 (by decide)) (by decide) (by decide)) (zero_keep zu1 (eqOn h3 (by decide))) (zero_keep zu2 (eqOn h3 (by decide))) h4 h5

/-- Verification after a good digest. -/
def afterDigest (pk : PublicKey) (p : ParsedSig) (gd : GoodDigest) (carry : Nat) : OracleComp HashSpec Bool :=
  match authTopJoin p.authTopRem carry with
  | none => pure false
  | some top => ftsVerifyM gd p >>= fun m => layersM gd.pos p top 3 0 m >>= fun o => pure (final pk o)

/-- The carried part of the top sibling. -/
theorem join_run (s : MachineState) (hpc : s.pc = PV 26) (gd : GoodDigest) (p : ParsedSig) (carry : Nat) (hc : carry < HMSG_T) (hf : Fr pk s)
    (hp : Encodable p) (hsig : SigInMem s p) (hgd : DigestInMem s gd) (z1 : Zero s 0x10000) (z2 : Zero s 0x28000)
    (h8 : s.getReg .x8 = BitVec.ofNat 64 carry) : Sim s (afterDigest pk p gd carry) 185067 182067 Done := by
  refine Sim.steps (blk v29 (by decide) s hpc trivial) 26 (by decide) (by decide) (n := 185041) (K := 182041) ?_
  have hr : p.authTopRem < 37 * 2 ^ 104 := hp.2.1
  have hT' : HMSG_T = 126811 := rfl
  have hT : s.getMem 16776528#64 = BitVec.ofNat 64 HMSG_T := (hf.ro 70 (by decide)).trans (by decide +kernel)
  have c0 : s.getMem 4240#64 = BitVec.ofNat 64 (p.authTopRem % 2 ^ 64) := (hsig.carried 0 (by decide)).1.trans (by
    apply BitVec.eq_of_toNat_eq; simp [ParsedSig.carried])
  have c1 : s.getMem 4248#64 = BitVec.ofNat 64 (p.authTopRem / 2 ^ 64) := (hsig.carried 0 (by decide)).2
  obtain ⟨-, m2, -, -⟩ := u128_mul_add_merkle (rem := p.authTopRem) (T := HMSG_T) (carry := carry) (by decide) (by omega) (by rw [hT']; omega)
  obtain ⟨-, -, -, m4⟩ := u128_mul_add_merkle (rem := p.authTopRem) (T := HMSG_T) (carry := carry) (by decide) (by omega) (by rw [hT']; omega)
  rw [← c0, ← c1, ← hT, ← h8] at m2 m4
  generalize hV : p.authTopRem * HMSG_T + carry = V at m2 m4
  have hV' : V < 2 ^ 128 := by subst hV; rw [hT']; omega
  have x30 : (v29.res.toState s).getReg .x30 = BitVec.ofNat 64 (V / 2 ^ 64) := m2
  have pc1 : (v29.res.toState s).pc = if (!((v29.res.toState s).getReg .x30 >>> 56).ult 70#64) then PV 80 else PV 41 := rfl
  have hcmp : ((v29.res.toState s).getReg .x30 >>> 56).ult 70#64 = decide (V < MERKLE_RADIX 1) := by
    rw [x30, BitVec.ult, bv_shr_ofNat_toNat _ 56 (by omega), show (70#64 : Word).toNat = 70 from rfl, show MERKLE_RADIX 1 = 70 * 2 ^ 120 from rfl]
    congr 1; rw [eq_iff_iff]; omega
  rw [hcmp] at pc1
  unfold afterDigest authTopJoin
  simp only [hV]
  by_cases h : V < MERKLE_RADIX 1
  · rw [decide_eq_true h, if_neg (by decide)] at pc1
    rw [if_pos h]
    obtain ⟨n0, n1, n2⟩ := m4 (lt_trans h (by decide))
    exact bgs_run _ pc1 gd p _ (hf.same rfl fun _ => rfl) hp (sig_keep hsig fun _ _ => rfl) (dg_keep hgd fun _ _ => rfl) z1 z2 n0 n1 n2
  · rw [decide_eq_false h, if_pos (by decide)] at pc1
    rw [if_neg h]
    exact (fail_run _ pc1).mono (by decide) (by decide)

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
theorem dig_run (s : MachineState) (hpc : s.pc = PV 22) (p : ParsedSig) (a : BitVec 256) (hf : Fr pk s) (hh : HoutAt s a)
    (hp : Encodable p) (hsig : SigInMem s p) (z1 : Zero s 0x10000) (z2 : Zero s 0x28000) : Sim s (afterHash pk p a) 185743 182743 Done := by
  refine Sim.steps (blk v25 (by decide) s hpc trivial) 1 (by decide) (by decide) (n := 185742) (K := 182742) ?_
  obtain ⟨t, k, c, hk, hc, hst, ⟨h1, h2, h3⟩, h4⟩ := checkHmsg_spec codeAt_VF_check_hmsg (v25.res.toState s) rfl a hf.ro hh
  refine Sim.steps hst 72 (by omega) hc (n := 185670) (K := 182670) ?_
  replace h3 : ∀ b, t.getMem b = s.getMem b := fun b => h3 b (by simp)
  have pt := rpc 23 h1 rfl (by decide)
  have p1 : (v26.res.toState t).pc = if (t.getReg .x10 == 0#64) then PV 80 else PV 24 := rfl
  refine Sim.steps (blk v26 (by decide) t pt trivial) 1 (by decide) (by decide) (n := 185669) (K := 182669) ?_
  unfold afterHash
  cases hd : decodeHMsg a with
  | none =>
    rw [hd] at h4
    rw [h4, if_pos (by decide)] at p1
    exact (fail_run _ p1).mono (by decide) (by decide)
  | some q =>
    obtain ⟨gd, carry⟩ := q
    rw [hd] at h4
    obtain ⟨r0, r1, r2, r3⟩ := h4
    rw [r0, if_neg (by decide)] at p1
    refine Sim.steps (blk v27 (by decide) _ p1 trivial) 2 (by decide) (by decide) (n := 185667) (K := 182667) ?_
    set u := v27.res.toState (v26.res.toState t)
    have hu : ∀ b, u.getMem b = s.getMem b := h3
    have fu : Fr pk u := hf.same (h2 .x2 (by decide)) hu
    obtain ⟨w, k', c', hk', hc', hst', ⟨g1, g2, g3⟩, g4⟩ := decodeHmsgFields_spec codeAt_VF_decode_hmsg_fields u rfl a gd carry
      (hout_keep hh fun b _ => hu b) hd r2 r3
    refine Sim.steps hst' 600 (by omega) hc' (n := 185067) (K := 182067) ?_
    exact join_run w (rpc 26 g1 rfl (by decide)) gd p carry (carry_lt hd) (fu.next (g2 .x2 (by decide)) g3 (by decide) (by decide)) hp
      (sig_keep (sig_keep hsig fun b _ => hu b) (eqOn g3 (by decide))) g4 (zero_keep (zero_keep z1 fun b _ => hu b) (eqOn g3 (by decide)))
      (zero_keep (zero_keep z2 fun b _ => hu b) (eqOn g3 (by decide))) ((g2 .x8 (by decide)).trans r1)

/-- The message hash. -/
theorem hash_run (s : MachineState) (hpc : s.pc = PV 2) (p : ParsedSig) (msg : Message) (hf : Fr pk s) (hmsg : MsgInMem s msg)
    (hp : Encodable p) (hsig : SigInMem s p) (z1 : Zero s 0x10000) (z2 : Zero s 0x28000) :
    Sim s (hQuery (wireHMsg p.r msg) >>= afterHash pk p) 185766 182765 Done := by
  refine Sim.steps (blk v2 (by decide) s hpc trivial) 22 (by decide) (by decide) (n := 185744) (K := 182743) ?_
  have hw : MemEqOutside [(0x1000, 0x1040)] s (v2.res.toState s) := writes s _ (by decide)
  set u := v2.res.toState s with hu
  have hq : hashInput u = wireHMsg p.r msg := by
    refine hashInput_eq_mkQuery u 0x1000#64 1 le_rfl _ rfl rfl (by decide) (by decide) fun j hj => ?_
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [rfl, hsig.r0, hsig.r1, hmsg 0 (by decide), hmsg 1 (by decide), hmsg 2 (by decide), hmsg 3 (by decide), rfl]
  have hh := SimRun.of_hash (ecall_at 21 rfl u rfl) rfl
    (hashArgumentsValid_of u 0x1000#64 0x1040#64 1 rfl rfl rfl le_rfl (by decide) (by decide) (by decide) (by decide)) hq
  refine Sim.bind (n := 1) (K := 0) (n' := 185743) (K' := 182743) (P := fun t a => t = writeHash u a) (SimRun.conseq hh le_rfl ?_) ?_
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
    cases authTopJoin p.authTopRem carry <;> rfl

/-- The whole program. Its first call goes through the data decoder (3542 steps). -/
theorem all_run (msg : Message) (sig : Sig) : Sim (initialState submission .verify (msg, pk, sig)) (verifyIdeal pk msg sig) 254310 251309 Done := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := verify_init msg pk sig
  set s := initialState submission .verify (msg, pk, sig)
  have hR : RODATA_LO = 0xfffb20 := rfl
  refine Sim.steps (blk v0 (by decide) s h1 trivial) 1 (by decide) (by decide) (n := 254309) (K := 251308) ?_
  obtain ⟨u, sD, pD, u2, uro, um, ur⟩ := Rodec.vf_run (v0.res.toState s) rfl h2 (h6.of_getMem_eq fun _ _ => rfl)
  refine Sim.steps sD 3542 (le_refl _) (le_refl _) (n := 250767) (K := 247766) ?_
  have m0 : ∀ a : Word, a.toNat < RODATA_LO → u.getMem a = s.getMem a := fun a ha => (um a ha).trans rfl
  have fu : Fr pk u := ⟨u2, uro, ⟨(m0 _ (by decide)).trans h3.1, (m0 _ (by decide)).trans h3.2⟩⟩
  have x1 : u.getReg .x1 = PV 1 := (ur .x1 (by decide)).trans rfl
  have h4u : MsgInMem u msg := fun i hi => (m0 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (h4 i hi)
  have h5u : readBuffer u 80 S_BYTES = sig :=
    (Rodec.readBuffer_of_mem 80 S_BYTES (by decide) fun a ha => m0 a (lt_of_lt_of_le ha (by decide))).trans h5
  obtain ⟨t, k, c, hk, hc, hst, ⟨g1, g2, g3⟩, g4⟩ := unpackSig_spec u pD sig fu.ro h5u (fu.ok (by decide)) fu.hi
  rw [fu.stk] at g3
  refine Sim.steps hst 65000 hk hc (n := 185767) (K := 182766) ?_
  have p1 : (v1.res.toState t).pc = if (t.getReg .x10 == 0#64) then PV 80 else PV 2 := rfl
  refine Sim.steps (blk v1 (by decide) t (rpc 1 g1 x1 (by decide)) trivial) 1 (by decide) (by decide) (n := 185766) (K := 182765) ?_
  rw [verifyIdeal_eq]
  cases hd : decodeSig sig with
  | none =>
    rw [hd] at g4
    rw [g4, if_pos (by decide)] at p1
    exact (fail_run _ p1).mono (by decide) (by decide)
  | some p =>
    rw [hd] at g4
    rw [g4.1, if_neg (by decide)] at p1
    simp only
    rw [parsed_eq]
    have z : ∀ b, 2872 ≤ b → b + 0x18000 ≤ RODATA_LO → Zero u b := fun b h h' a ha ha' => (m0 a (by omega)).trans (h7 a (by omega) (by omega))
    exact hash_run _ p1 p msg ((fu.next (g2 .x2 (by decide)) g3 (by decide) (by decide)).same rfl fun _ => rfl)
      (msg_keep (s := u) h4u (eqOn g3 (by decide))) (encode_decode hd).1 (sig_keep g4.2 fun _ _ => rfl)
      (zero_keep (s := u) (z 0x10000 (by decide) (by decide)) (eqOn g3 (by decide)))
      (zero_keep (s := u) (z 0x28000 (by decide) (by decide)) (eqOn g3 (by decide)))

end ShrincsGolfCandidate.S2795.Machine.VerifyTopP
