import ShrincsGolfCandidate.Match.Machine.VfBoot
import ShrincsGolfCandidate.Match.Machine.VerifyTopRun

/-! # The verify program, from its start to the counting tables -/

namespace ShrincsGolfCandidate.S2769.Machine.VerifyTopP

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.GpRun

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

/-- Verification after the top sibling. A function of `o`: the kernel must not evaluate `authTopJoin`. -/
def afterJoin (pk : PublicKey) (p : ParsedSig) (gd : GoodDigest) (o : Option Nat) : OracleComp HashSpec Bool :=
  match o with
  | none => pure false
  | some top =>
    if !padOK gd.pos p then pure false
    else ftsVerifyM gd p >>= fun m => layersM gd.pos p top 3 0 m >>= fun o => pure (final pk o)
/-- Verification after a good digest. -/
def afterDigest (pk : PublicKey) (p : ParsedSig) (gd : GoodDigest) (carry : Nat) : OracleComp HashSpec Bool := afterJoin pk p gd (authTopJoin p.authTopRem carry)

/-- The received signature. -/
structure Raw (s : MachineState) (p : ParsedSig) : Prop where
  ex : ∃ sig, readBuffer s 80 S_BYTES = sig ∧ decodeSig sig = some p
theorem Raw.keep {s t : MachineState} {p : ParsedSig} (h : Raw s p) (e : EqOn rawR s t) : Raw t p := by
  obtain ⟨sig, h1, h2⟩ := h.ex
  exact ⟨sig, (raw_keep e).trans h1, h2⟩

/-- Storing the top sibling, then `path_slots`, whose `padOK` always holds. -/
theorem slots_run (HT : HtSpec) (PS : PathSpec) (s : MachineState) (hpc : s.pc = PV 45) (hgp : GpOk GP3 GP4 s) (gd : GoodDigest) (p : ParsedSig) (top : Nat) (hf : Fr pk s) (hr : Raw s p)
    (hp : Encodable p) (hsig : SigInMem s p) (hgd : DigMem s gd) (hb : top * 2 ^ mBit 3 1 < MERKLE_RADIX) (z1 : Zero s 0x10000) (z2 : Zero s 0x28000)
    (t0 : s.getReg .x29 = BitVec.ofNat 64 (top * 2 ^ mBit 3 1)) (t1 : s.getReg .x30 = BitVec.ofNat 64 (top * 2 ^ mBit 3 1 / 2 ^ 64)) :
    Sim s (if !padOK gd.pos p then pure false else ftsVerifyM gd p >>= fun m => layersM gd.pos p top 3 0 m >>= fun o => pure (final pk o)) 183097 180097 Done := by
  refine Sim.steps (blk v50 (by decide) s hpc trivial) 10 (by decide) (by decide) (n := 183087) (K := 180087) ?_
  have hw : MemEqOutside [(0x3520, 0x3540)] s (v50.res.toState s) := writes s _ (by decide)
  set u := v50.res.toState s
  have fu : Fr pk u := hf.next rfl hw (by decide) (by decide)
  have su := sig_keep hsig (eqOn hw (by decide))
  have du := dg_keep hgd (eqOn hw (by decide))
  have au : TopSlot u top := ⟨t0, t1, rfl⟩
  have zu1 : Zero u 0x10000 := zero_keep z1 (eqOn hw (by decide))
  have zu2 : Zero u 0x28000 := zero_keep z2 (eqOn hw (by decide))
  obtain ⟨sig, r1, r2⟩ := (hr.keep (eqOn hw (by decide))).ex
  have ugp : GpOk GP3 GP4 u := hgp.of_regsPreserved (SymState.regsPreserved (clob := allClob) rfl s _) (by decide) (by decide)
  obtain ⟨t, k, c, hk, hc, hst, ⟨h1, h2, h3⟩, hpad, h4⟩ := PS u sig p gd rfl ugp fu.ro r1 r2 su du
  refine Sim.steps hst 1700 hk hc (n := 181387) (K := 178387) ?_
  rw [if_neg (by simp [hpad])]
  exact (dp_run HT _ (rpc 53 h1 rfl (by decide)) (ugp.of_regsPreserved h2 (by decide) (by decide)) gd p top (fu.next (h2 .x2 (by decide)) h3 (by decide) (by decide)) hp
    (sig_keep su (eqOn h3 (by decide))) (dg_keep du (eqOn h3 (by decide))) hb h4 (top_keep au (eqOn h3 (by decide)))
    (zero_keep zu1 (eqOn h3 (by decide))) (zero_keep zu2 (eqOn h3 (by decide)))).mono (by decide) (by decide)

/-- A number below `2 ^ 109`, shifted by 19 bits in two words. -/
theorem shl19 {V : Nat} (hV : V < 2 ^ 109) : BitVec.ofNat 64 (V % 2 ^ 64) <<< 19 = BitVec.ofNat 64 (V * 2 ^ 19) ∧
    (BitVec.ofNat 64 (V / 2 ^ 64) <<< 19 ||| BitVec.ofNat 64 (V % 2 ^ 64) >>> 45) = BitVec.ofNat 64 (V * 2 ^ 19 / 2 ^ 64) := by
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
      show V / 2 ^ 64 % 2 ^ 64 * 2 ^ 19 % 2 ^ 64 = 2 ^ 19 * (V / 2 ^ 64) by omega, ← Nat.two_pow_add_eq_or_of_lt (by omega)]
    omega

/-- The joined number `r * T + c`, shifted, as the program computes it. -/
theorem join_math {r T c : Nat} (hT : T = 110000) (hr : r < 2608 * 2 ^ 80) (hc : c < T) {a0 a1 wT w8 : Word} (h0 : a0 = BitVec.ofNat 64 (r % 2 ^ 64))
    (h1 : a1 = BitVec.ofNat 64 (r / 2 ^ 64)) (h2 : wT = BitVec.ofNat 64 T) (h3 : w8 = BitVec.ofNat 64 c) :
    r * T + c < 2 ^ 109 ∧ (a0 * wT + w8) <<< 19 = BitVec.ofNat 64 ((r * T + c) * 2 ^ 19) ∧
    ((rv64_mulhu a0 wT + a1 * wT + if (a0 * wT + w8).ult w8 = true then 1 else 0) <<< 19 ||| (a0 * wT + w8) >>> 45) = BitVec.ofNat 64 ((r * T + c) * 2 ^ 19 / 2 ^ 64) := by
  have hV : r * T + c < 2 ^ 109 := by subst hT; omega
  obtain ⟨m1, m2, -, -⟩ := u128_mul_add_merkle (rem := r) (T := T) (carry := c) (by omega) (by omega) (by omega)
  rw [← h0, ← h1, ← h2, ← h3] at m2
  rw [← h0, ← h2, ← h3] at m1
  obtain ⟨q1, q2⟩ := shl19 hV
  rw [← m1] at q1
  rw [← m1, ← m2] at q2
  exact ⟨hV, q1, q2⟩

theorem afterDigest_eq (pk : PublicKey) (p : ParsedSig) (gd : GoodDigest) (carry V : Nat) (hV : p.authTopRem * HMSG_T + carry = V) :
    afterDigest pk p gd carry = if V * 2 ^ mBit 3 1 < MERKLE_RADIX then
      (if !padOK gd.pos p then pure false else ftsVerifyM gd p >>= fun m => layersM gd.pos p V 3 0 m >>= fun o => pure (final pk o)) else pure false := by
  have e : authTopJoin p.authTopRem carry = if V * 2 ^ mBit 3 1 < MERKLE_RADIX then some V else none := by rw [← hV]; rfl
  unfold afterDigest
  rewrite [e]
  by_cases h : V * 2 ^ mBit 3 1 < MERKLE_RADIX
  · rewrite [if_pos h, if_pos h]; rfl
  · rewrite [if_neg h, if_neg h]; rfl

/-- The modulus in the data section. -/
theorem ro_T : roWords.getD 70 0 = BitVec.ofNat 64 HMSG_T := by decide +kernel

/-- The carried part of the top sibling. -/
theorem join_run (HT : HtSpec) (PS : PathSpec) (s : MachineState) (hpc : s.pc = PV 28) (hgp : GpOk GP3 GP4 s) (gd : GoodDigest) (p : ParsedSig) (carry : Nat) (hc : carry < HMSG_T) (hf : Fr pk s)
    (hraw : Raw s p) (hp : Encodable p) (hsig : SigInMem s p) (hgd : DigMem s gd) (z1 : Zero s 0x10000) (z2 : Zero s 0x28000)
    (h8 : s.getReg .x8 = BitVec.ofNat 64 carry) : Sim s (afterDigest pk p gd carry) 183127 180127 Done := by
  refine Sim.steps (blkGP v29 (by decide) s hpc hgp trivial) 30 (by decide) (by decide) (n := 183097) (K := 180097) ?_
  have hr : p.authTopRem < 2608 * 2 ^ 80 := hp.2.2.1
  have hT : s.getMem 16776352#64 = BitVec.ofNat 64 HMSG_T := (hf.ro 70 (by decide)).trans ro_T
  have c0 : s.getMem 4240#64 = BitVec.ofNat 64 (p.authTopRem % 2 ^ 64) := hsig.top.1.trans (by
    apply BitVec.eq_of_toNat_eq; simp)
  have c1 : s.getMem 4248#64 = BitVec.ofNat 64 (p.authTopRem / 2 ^ 64) := hsig.top.2
  obtain ⟨hV', q1, q2⟩ := join_math (T := HMSG_T) rfl hr hc c0 c1 hT h8
  generalize hV : p.authTopRem * HMSG_T + carry = V at hV' q1 q2
  have x29 : (v29.res.toState s).getReg .x29 = BitVec.ofNat 64 (V * 2 ^ mBit 3 1) := q1
  have x30 : (v29.res.toState s).getReg .x30 = BitVec.ofNat 64 (V * 2 ^ mBit 3 1 / 2 ^ 64) := q2
  have pc1 : (v29.res.toState s).pc = if (!((v29.res.toState s).getReg .x30 >>> 56).ult 136#64) then PV 72 else PV 45 := rfl
  have ft : Fr pk (v29.res.toState s) := hf.same rfl fun _ => rfl
  have wt : Raw (v29.res.toState s) p := hraw.keep fun _ _ => rfl
  have gt : SigInMem (v29.res.toState s) p := sig_keep hsig fun _ _ => rfl
  have dt : DigMem (v29.res.toState s) gd := dg_keep hgd fun _ _ => rfl
  have y1 : Zero (v29.res.toState s) 0x10000 := z1
  have y2 : Zero (v29.res.toState s) 0x28000 := z2
  have hgpt : GpOk GP3 GP4 (v29.res.toState s) := hgp.of_regsPreserved (SymState.regsPreservedGP (clob := allClob) rfl s _ hgp) (by decide) (by decide)
  clear q1 q2 hT c0 c1
  generalize v29.res.toState s = t at *
  have hcmp : (t.getReg .x30 >>> 56).ult 136#64 = decide (V * 2 ^ mBit 3 1 < MERKLE_RADIX) := by
    have e19 : 2 ^ mBit 3 1 = 2 ^ 19 := rfl
    rw [x30, e19, BitVec.ult, bv_shr_ofNat_toNat _ 56 (by omega), show (136#64 : Word).toNat = 136 from rfl, show MERKLE_RADIX = 136 * 2 ^ 120 from rfl]
    congr 1; rw [eq_iff_iff]; omega
  rw [afterDigest_eq pk p gd carry V hV]
  by_cases h : V * 2 ^ mBit 3 1 < MERKLE_RADIX
  · rw [hcmp, decide_eq_true h, if_neg (by decide)] at pc1
    rw [if_pos h]
    exact slots_run HT PS _ pc1 hgpt gd p V ft wt hp gt dt h y1 y2 x29 x30
  · rw [hcmp, decide_eq_false h, if_pos (by decide)] at pc1
    rw [if_neg h]
    exact (fail_run _ pc1).mono (by decide) (by decide)

/-- Verification after the decoded digest. -/
def afterDecode (pk : PublicKey) (p : ParsedSig) (d : Option (GoodDigest × Nat)) : OracleComp HashSpec Bool :=
  match d with
  | none => pure false
  | some (gd, carry) => afterDigest pk p gd carry
/-- Verification after the first hash call. -/
def afterHash (pk : PublicKey) (p : ParsedSig) (a : BitVec 256) : OracleComp HashSpec Bool := afterDecode pk p (decodeHMsg a)

theorem carry_lt {a : BitVec 256} {gd : GoodDigest} {carry : Nat} (h : decodeHMsg a = some (gd, carry)) : carry < HMSG_T := by
  unfold decodeHMsg at h
  split at h
  · have := congrArg Prod.snd (Option.some.inj h)
    simp only at this
    rw [← this]; exact Nat.mod_lt _ (by decide)
  · cases h

/-- `check_hmsg` and `decode_hmsg_fields`. -/
theorem dig_run (HT : HtSpec) (PS : PathSpec) (s : MachineState) (hpc : s.pc = PV 24) (hgp : GpOk GP3 GP4 s) (p : ParsedSig) (a : BitVec 256) (hf : Fr pk s) (hh : HoutAt s a)
    (hraw : Raw s p) (hp : Encodable p) (hsig : SigInMem s p) (z1 : Zero s 0x10000) (z2 : Zero s 0x28000) : Sim s (afterHash pk p a) 183804 180804 Done := by
  refine Sim.steps (blk v25 (by decide) s hpc trivial) 1 (by decide) (by decide) (n := 183803) (K := 180803) ?_
  have hgp1 : GpOk GP3 GP4 (v25.res.toState s) := hgp.of_regsPreserved (SymState.regsPreserved (clob := [.x1]) rfl s _) (by decide) (by decide)
  obtain ⟨t, k, c, hk, hc, hst, ⟨h1, h2, h3⟩, h4⟩ := checkHmsg_spec codeAt_VF_check_hmsg (v25.res.toState s) rfl hgp1 a hf.ro hh
  refine Sim.steps hst 73 (by omega) hc (n := 183730) (K := 180730) ?_
  replace h3 : ∀ b, t.getMem b = s.getMem b := fun b => h3 b (by simp)
  have pt := rpc 25 h1 rfl (by decide)
  have p1 : (v26.res.toState t).pc = if (t.getReg .x10 == 0#64) then PV 72 else PV 26 := rfl
  refine Sim.steps (blk v26 (by decide) t pt trivial) 1 (by decide) (by decide) (n := 183729) (K := 180729) ?_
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
    refine Sim.steps (blk v27 (by decide) _ p1 trivial) 2 (by decide) (by decide) (n := 183727) (K := 180727) ?_
    set u := v27.res.toState (v26.res.toState t)
    have hu : ∀ b, u.getMem b = s.getMem b := h3
    have fu : Fr pk u := hf.same (h2 .x2 (by decide)) hu
    have hgp2 : GpOk GP3 GP4 t := hgp1.of_regsPreserved h2 (by decide) (by decide)
    have hgp2' : GpOk GP3 GP4 (v26.res.toState t) := hgp2.of_regsPreserved (SymState.regsPreserved (clob := allClob) rfl t _) (by decide) (by decide)
    have hgp3 : GpOk GP3 GP4 u := hgp2'.of_regsPreserved (SymState.regsPreserved (clob := allClob) rfl (v26.res.toState t) _) (by decide) (by decide)
    obtain ⟨w, k', c', hk', hc', hst', ⟨g1, g2, g3⟩, g4⟩ := decodeHmsgFields_spec codeAt_VF_decode_hmsg_fields u rfl hgp3 a gd carry
      (hout_keep hh fun b _ => hu b) fu.mt hd r2 r3
    refine Sim.steps hst' 600 (by omega) hc' (n := 183127) (K := 180127) ?_
    exact join_run HT PS w (rpc 28 g1 rfl (by decide)) (hgp3.of_regsPreserved g2 (by decide) (by decide)) gd p carry (carry_lt hd) (fu.next (g2 .x2 (by decide)) g3 (by decide) (by decide))
      ((hraw.keep fun b _ => hu b).keep (eqOn g3 (by decide))) hp
      (sig_keep (sig_keep hsig fun b _ => hu b) (eqOn g3 (by decide))) (digMem_of g4) (zero_keep (zero_keep z1 fun b _ => hu b) (eqOn g3 (by decide)))
      (zero_keep (zero_keep z2 fun b _ => hu b) (eqOn g3 (by decide))) ((g2 .x8 (by decide)).trans r1)

/-- The message hash. -/
theorem hash_run (HT : HtSpec) (PS : PathSpec) (s : MachineState) (hpc : s.pc = PV 4) (hgp : GpOk GP3 GP4 s) (p : ParsedSig) (msg : Message) (hf : Fr pk s) (hmsg : MsgInMem s msg)
    (hraw : Raw s p) (hp : Encodable p) (hsig : SigInMem s p) (z1 : Zero s 0x10000) (z2 : Zero s 0x28000) :
    Sim s (hQuery (wireHMsg p.r msg) >>= afterHash pk p) 183827 180826 Done := by
  refine Sim.steps (blk v2 (by decide) s hpc trivial) 22 (by decide) (by decide) (n := 183805) (K := 180804) ?_
  have hw : MemEqOutside [(0x1000, 0x1040)] s (v2.res.toState s) := writes s _ (by decide)
  set u := v2.res.toState s with hu
  have hq : hashInput u = wireHMsg p.r msg := by
    refine hashInput_eq_mkQuery u 0x1000#64 1 le_rfl _ rfl rfl (by decide) (by decide) fun j hj => ?_
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [rfl, hsig.r0, hsig.r1, hmsg 0 (by decide), hmsg 1 (by decide), hmsg 2 (by decide), hmsg 3 (by decide), rfl]
  have hh := SimRun.of_hash (ecall_at 23 rfl u rfl) rfl
    (hashArgumentsValid_of u 0x1000#64 0x1040#64 1 rfl rfl rfl le_rfl (by decide) (by decide) (by decide) (by decide)) hq
  refine Sim.bind (n := 1) (K := 0) (n' := 183804) (K' := 180804) (P := fun t a => t = writeHash u a) (SimRun.conseq hh le_rfl ?_) ?_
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
    have hgp_u : GpOk GP3 GP4 (writeHash u a) :=
      (hgp.of_regsPreserved (SymState.regsPreserved (clob := allClob) rfl s _) (by decide) (by decide)).of_regsPreserved
        (writeHash_regsPreserved [] u a) (by decide) (by decide)
    obtain ⟨w0, w1, w2, w3⟩ := writeHash_getMem_words u a
    refine dig_run HT PS _ rfl hgp_u p a (hf.next (hg .x2) hm (by decide) (by decide)) (fun i hi => ?_) (hraw.keep (eqOn hm (by decide))) hp (sig_keep hsig (eqOn hm (by decide)))
      (zero_keep z1 (eqOn hm (by decide))) (zero_keep z2 (eqOn hm (by decide)))
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
    exacts [w0, w1, w2, w3]

theorem parsed_eq (msg : Message) (p : ParsedSig) : verifyParsedM pk msg p = hQuery (wireHMsg p.r msg) >>= afterHash pk p := by
  unfold verifyParsedM
  refine bind_congr fun a => ?_
  unfold afterHash
  rcases decodeHMsg a with _ | ⟨gd, carry⟩
  · rfl
  · unfold afterDecode afterDigest
    generalize authTopJoin = J
    simp only
    cases J p.authTopRem carry <;> rfl

/-- The whole program. -/
theorem all_run (UN : UnpackSpec) (HT : HtSpec) (PS : PathSpec) (msg : Message) (sig : Sig) : Sim (initialState vfSub .verify (msg, pk, sig)) (verifyIdeal pk msg sig) 258400 255399 Done := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := verify_init msg pk sig
  set s := initialState vfSub .verify (msg, pk, sig)
  have hstI := blk vInit (by decide) s h1 trivial
  set s0 := vInit.res.toState s
  have hs0gp : GpOk GP3 GP4 s0 := ⟨rfl, rfl⟩
  have hs0m : ∀ a, s0.getMem a = s.getMem a := fun _ => rfl
  have hs0r : RegsPreserved [.x3, .x4] s s0 := SymState.regsPreserved rfl s _
  obtain ⟨u, hst0, hu1, hux1, hux2, htabs, hlo, hclob0, hu31⟩ := Rodec.vf_rodec s0 rfl ((hs0r .x2 (by decide)).trans h2) (h6.of_getMem_eq fun a _ => hs0m a)
  have hgp_u : GpOk GP3 GP4 u := hs0gp.of_regsPreserved hclob0 (by decide) (by decide)
  refine Sim.steps (hstI.trans hst0) 16572 (by decide) (by decide) (n := 241828) (K := 238827) ?_
  have eqlo : ∀ rs : List (Nat × Nat), (rs.all fun r => decide (r.2 ≤ RO_R0)) = true → EqOn rs s0 u := fun rs hrs a ⟨r, hr, _, h2'⟩ =>
    hlo a (by have := of_decide_eq_true (List.all_eq_true.mp hrs r hr); omega)
  have h3s : PkInMem s0 pk := ⟨(hs0m _).trans h3.1, (hs0m _).trans h3.2⟩
  have h4s : MsgInMem s0 msg := fun i hi => (hs0m _).trans (h4 i hi)
  have h5s : readBuffer s0 80 S_BYTES = sig := h5
  have h7s : ∀ a : Word, 2856 ≤ a.toNat → a.toNat < RO_R0 → s0.getMem a = 0 := fun a h h' => (hs0m a).trans (h7 a h h')
  have fu : Fr pk u := ⟨hux2, htabs.2.2.2.2, ⟨(hlo _ (by decide)).trans h3s.1, (hlo _ (by decide)).trans h3s.2⟩,
    ⟨fun i hi => (htabs.1 i hi).trans (r0_words i hi),
     fun i hi => (htabs.2.1 i hi).trans (r1_words i hi),
     fun i hi => (htabs.2.2.1 i hi).trans (r14_words i hi),
     fun i hi => (htabs.2.2.2.1 i hi).trans (mt_words i hi)⟩⟩
  have h4' : MsgInMem u msg := msg_keep h4s (eqlo ioR (by decide))
  have h5' : readBuffer u 80 S_BYTES = sig := (raw_keep (eqlo rawR (by decide))).trans h5s
  have h7' : ∀ a : Word, 2856 ≤ a.toNat → a.toNat < RO_R0 → u.getMem a = 0 := fun a h h' => (hlo a h').trans (h7s a h h')
  obtain ⟨t, k, c, hk, hc, hst, g4⟩ := UN u sig hu1 hgp_u fu.ro h5' (fu.ok (by decide)) fu.hi hu31
  refine Sim.steps hst 58000 hk hc (n := 183828) (K := 180827) ?_
  rw [verifyIdeal_eq]
  cases hd : decodeSig sig with
  | none =>
    rw [hd] at g4
    exact (fail_run _ (Eq.trans g4 (by decide))).mono (by decide) (by decide)
  | some p =>
    rw [hd] at g4
    obtain ⟨⟨g1, g2, g3⟩, g5⟩ := g4
    rw [fu.stk] at g3
    simp only
    rw [parsed_eq]
    have z : ∀ b, 2856 ≤ b → b + 0x18000 ≤ RO_R0 → Zero u b := fun b h h' a ha ha' => h7' a (by omega) (by omega)
    have hgp_t : GpOk GP3 GP4 t := hgp_u.of_regsPreserved g2 (by decide) (by decide)
    exact (hash_run HT PS _ (g1.trans (by decide)) hgp_t p msg (fu.next (g2 .x2 (by decide)) g3 (by decide) (by decide))
      (msg_keep (s := u) h4' (eqOn g3 (by decide))) ⟨sig, (raw_keep (s := u) (eqOn g3 (by decide))).trans h5', hd⟩ (Bind2.encode_decode hd).1 g5
      (zero_keep (s := u) (z 0x10000 (by decide) (by decide)) (eqOn g3 (by decide)))
      (zero_keep (s := u) (z 0x28000 (by decide) (by decide)) (eqOn g3 (by decide)))).mono (by decide) (by decide)

end ShrincsGolfCandidate.S2769.Machine.VerifyTopP
