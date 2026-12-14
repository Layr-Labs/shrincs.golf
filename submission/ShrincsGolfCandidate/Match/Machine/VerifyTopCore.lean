import ShrincsGolfCandidate.Match.Machine.VerifyTopRun
import ShrincsGolfCandidate.Match.Machine.PathSlots
import ShrincsGolfCandidate.Match.Machine.DataBoot

/-! # The verify program, from its start to `bgs_verify` -/

namespace ShrincsGolfCandidate.S2769.Machine.VerifyTopP

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

/-- The subroutine contract used at the call at instruction 61. -/
def BgsVerifySpec : Prop :=
  ∀ (s : MachineState) (hpc : s.pc = VF_PC_bgs_verify) (gd : GoodDigest) (p : ParsedSig) (hro : RodataAt s) (hsig : SigInMem s p)
    (hgd : DigMem s gd) (hsl : SlotsInMem s gd.pos p) (hdig : ∀ j, p.hi j < 135) (hnon : p.non 4 < 128) (hsp : StackOK s 144) (hhi : (s.getReg .x2).toNat ≤ RODATA_LO),
    SimRun verifyImage s (ftsVerifyM gd p) 31000 (fun t r c =>
      Ret s t allClob [(0x1000, 0x1060), (0x1240, 0x1260), stk s 144] ∧ NodeRegs t .x10 .x11 .x12 r.1 ∧ NodeRegs t .x13 .x14 .x15 r.2 ∧
      Cost c 30000 600)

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

/-- `bgs_verify`. -/
theorem bgs_run_of_bgs (BG : BgsVerifySpec) (HT : HtSpec) (s : MachineState) (hpc : s.pc = PV 61) (gd : GoodDigest) (p : ParsedSig) (top : Nat) (hf : Fr pk s)
    (hp : Encodable p) (hsig : SigInMem s p) (hgd : DigMem s gd) (hb : top * (PK_R * 2 ^ mBit 3 1) < MERKLE_RADIX) (hsl : SlotsInMem s gd.pos p) (hat : TopSlot s top)
    (z1 : Zero s 0x10000) (z2 : Zero s 0x28000) :
    Sim s (ftsVerifyM gd p >>= fun m => layersM gd.pos p (pkUnpackSum pk) top 3 0 m >>= fun o => pure (final pk o)) 185036 182036 Done := by
  refine Sim.steps (blk v61 (by decide) s hpc trivial) 1 (by decide) (by decide) (n := 185035) (K := 182035) ?_
  set u := v61.res.toState s
  have fu : Fr pk u := hf.same rfl fun _ => rfl
  have su : SigInMem u p := sig_keep hsig fun _ _ => rfl
  have du : DigMem u gd := dg_keep hgd fun _ _ => rfl
  have lu : SlotsInMem u gd.pos p := slots_keep hsl fun _ _ => rfl
  have au : TopSlot u top := top_keep hat fun _ _ => rfl
  have zu1 : Zero u 0x10000 := z1
  have zu2 : Zero u 0x28000 := z2
  have hn : p.non 4 < 128 := by
    rw [ParsedSig.non, dif_pos (by decide)]; exact lt_trans (hp.2.1 4) (by decide)
  have h := BG u rfl gd p fu.ro su du lu hp.2.2.2.2.2.2 hn (fu.ok (by decide)) fu.hi
  refine Sim.bind (n := 31000) (K := 30000) (n' := 154035) (K' := 152035)
    (P := fun t r => t.pc = PV 62 ∧ t.getReg .x2 = u.getReg .x2 ∧ MemEqOutside [(0x1000, 0x1060), (0x1240, 0x1260), (VF_R0 - 144, VF_R0)] u t ∧
      NodeRegs t .x10 .x11 .x12 r.1 ∧ NodeRegs t .x13 .x14 .x15 r.2)
    (SimRun.conseq h le_rfl ?_) ?_
  · rintro t r c ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ _
    rw [fu.stk] at h3
    exact ⟨⟨rpc 62 h1 rfl (by decide), h2 .x2 (by decide), h3, h4, h5⟩, h6.1⟩
  · rintro t r ⟨h1, h2, h3, h4, h5⟩
    exact dp_run HT t h1 gd p top r (fu.next h2 h3 (by decide) (by decide)) hp (sig_keep su (eqOn h3 (by decide))) (dg_keep du (eqOn h3 (by decide)))
      hb (slots_keep lu (eqOn h3 (by decide))) (top_keep au (eqOn h3 (by decide))) (zero_keep zu1 (eqOn h3 (by decide))) (zero_keep zu2 (eqOn h3 (by decide))) h4 h5

/-- Verification after the top sibling. A function of `o`: the kernel must not evaluate `authTopJoin`. -/
def afterJoin (pk : PublicKey) (p : ParsedSig) (gd : GoodDigest) (o : Option Nat) : OracleComp HashSpec Bool :=
  match o with
  | none => pure false
  | some top =>
    if !padOK gd.pos p then pure false
    else ftsVerifyM gd p >>= fun m => layersM gd.pos p (pkUnpackSum pk) top 3 0 m >>= fun o => pure (final pk o)
/-- Verification after a good digest. -/
def afterDigest (pk : PublicKey) (p : ParsedSig) (gd : GoodDigest) (carry : Nat) : OracleComp HashSpec Bool := afterJoin pk p gd (authTopJoin p.authTopRem carry)

/-- The received signature. -/
structure Raw (s : MachineState) (p : ParsedSig) : Prop where
  ex : ∃ sig, readBuffer s 80 S_BYTES = sig ∧ decodeSig sig = some p
theorem Raw.keep {s t : MachineState} {p : ParsedSig} (h : Raw s p) (e : EqOn rawR s t) : Raw t p := by
  obtain ⟨sig, h1, h2⟩ := h.ex
  exact ⟨sig, (raw_keep e).trans h1, h2⟩

/-- Storing the top sibling, then `path_slots`. -/
theorem slots_run_of_bgs (BG : BgsVerifySpec) (HT : HtSpec) (PS : PathSpec) (s : MachineState) (hpc : s.pc = PV 50) (gd : GoodDigest) (p : ParsedSig) (top : Nat) (hf : Fr pk s) (hr : Raw s p)
    (hp : Encodable p) (hsig : SigInMem s p) (hgd : DigMem s gd) (hb : top * (PK_R * 2 ^ mBit 3 1) < MERKLE_RADIX) (z1 : Zero s 0x10000) (z2 : Zero s 0x28000)
    (t0 : s.getReg .x29 = BitVec.ofNat 64 (top * 2 ^ mBit 3 1)) (t1 : s.getReg .x30 = BitVec.ofNat 64 (top * 2 ^ mBit 3 1 / 2 ^ 64)) :
    Sim s (if !padOK gd.pos p then pure false else ftsVerifyM gd p >>= fun m => layersM gd.pos p (pkUnpackSum pk) top 3 0 m >>= fun o => pure (final pk o)) 186747 183747 Done := by
  refine Sim.steps (blk v50 (by decide) s hpc trivial) 10 (by decide) (by decide) (n := 186737) (K := 183737) ?_
  have hw : MemEqOutside [(0x3520, 0x3540)] s (v50.res.toState s) := writes s _ (by decide)
  set u := v50.res.toState s
  have fu : Fr pk u := hf.next rfl hw (by decide) (by decide)
  have su := sig_keep hsig (eqOn hw (by decide))
  have du := dg_keep hgd (eqOn hw (by decide))
  have au : TopSlot u top := ⟨t0, t1, rfl⟩
  have zu1 : Zero u 0x10000 := zero_keep z1 (eqOn hw (by decide))
  have zu2 : Zero u 0x28000 := zero_keep z2 (eqOn hw (by decide))
  obtain ⟨sig, r1, r2⟩ := (hr.keep (eqOn hw (by decide))).ex
  obtain ⟨t, k, c, hk, hc, hst, ⟨h1, h2, h3⟩, h4⟩ := PS u sig p gd rfl fu.ro r1 r2 su du
  refine Sim.steps hst 1700 hk hc (n := 185037) (K := 182037) ?_
  have p1 : (v60.res.toState t).pc = if (t.getReg .x10 == 0#64) then PV 97 else PV 61 := rfl
  refine Sim.steps (blk v60 (by decide) t (rpc 60 h1 rfl (by decide)) trivial) 1 (by decide) (by decide) (n := 185036) (K := 182036) ?_
  by_cases hpad : padOK gd.pos p = true
  · rw [if_pos hpad] at h4
    rw [h4.1, if_neg (by decide)] at p1
    rw [if_neg (by simp [hpad])]
    exact bgs_run_of_bgs BG HT _ p1 gd p top ((fu.next (h2 .x2 (by decide)) h3 (by decide) (by decide)).same rfl fun _ => rfl) hp
      (sig_keep (sig_keep su (eqOn h3 (by decide))) fun _ _ => rfl) (dg_keep (dg_keep du (eqOn h3 (by decide))) fun _ _ => rfl) hb
      (slots_keep h4.2 fun _ _ => rfl) (top_keep (top_keep au (eqOn h3 (by decide))) fun _ _ => rfl)
      (zero_keep zu1 (eqOn h3 (by decide))) (zero_keep zu2 (eqOn h3 (by decide)))
  · rw [if_neg hpad] at h4
    rw [h4, if_pos (by decide)] at p1
    rw [if_pos (by simp [hpad])]
    exact (fail_run _ p1).mono (by decide) (by decide)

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
theorem join_math {r T c : Nat} (hT : T = HMSG_T) (hr : r < AUTH_TOP_HI * 2 ^ 80) (hc : c < T) {a0 a1 wT w8 : Word} (h0 : a0 = BitVec.ofNat 64 (r % 2 ^ 64))
    (h1 : a1 = BitVec.ofNat 64 (r / 2 ^ 64)) (h2 : wT = BitVec.ofNat 64 T) (h3 : w8 = BitVec.ofNat 64 c) :
    r * T + c < 2 ^ 109 ∧ (a0 * wT + w8) <<< 19 = BitVec.ofNat 64 ((r * T + c) * 2 ^ 19) ∧
    ((rv64_mulhu a0 wT + a1 * wT + if (a0 * wT + w8).ult w8 = true then 1 else 0) <<< 19 ||| (a0 * wT + w8) >>> 45) = BitVec.ofNat 64 ((r * T + c) * 2 ^ 19 / 2 ^ 64) := by
  simp only [HMSG_T, AUTH_TOP_HI] at hT hr
  have hV : r * T + c < 2 ^ 109 := by subst hT; omega
  obtain ⟨m1, m2, -, -⟩ := u128_mul_add_merkle (rem := r) (T := T) (carry := c) (by omega) (by omega) (by omega)
  rw [← h0, ← h1, ← h2, ← h3] at m2
  rw [← h0, ← h2, ← h3] at m1
  obtain ⟨q1, q2⟩ := shl19 hV
  rw [← m1] at q1
  rw [← m1, ← m2] at q2
  exact ⟨hV, q1, q2⟩

theorem afterDigest_eq (pk : PublicKey) (p : ParsedSig) (gd : GoodDigest) (carry V : Nat) (hV : p.authTopRem * HMSG_T + carry = V) :
    afterDigest pk p gd carry = if V * (PK_R * 2 ^ mBit 3 1) < MERKLE_RADIX then
      (if !padOK gd.pos p then pure false else ftsVerifyM gd p >>= fun m => layersM gd.pos p (pkUnpackSum pk) V 3 0 m >>= fun o => pure (final pk o)) else pure false := by
  have e : authTopJoin p.authTopRem carry = if V * (PK_R * 2 ^ mBit 3 1) < MERKLE_RADIX then some V else none := by rw [← hV]; rfl
  unfold afterDigest
  rewrite [e]
  by_cases h : V * (PK_R * 2 ^ mBit 3 1) < MERKLE_RADIX
  · rewrite [if_pos h, if_pos h]; rfl
  · rewrite [if_neg h, if_neg h]; rfl

/-- The modulus in the data section. -/
theorem ro_T : roWords.getD 70 0 = BitVec.ofNat 64 HMSG_T := by decide +kernel

/-- The carried part of the top sibling. -/
theorem join_run_of_bgs (BG : BgsVerifySpec) (HT : HtSpec) (PS : PathSpec) (s : MachineState) (hpc : s.pc = PV 29) (gd : GoodDigest) (p : ParsedSig) (carry : Nat) (hc : carry < HMSG_T) (hf : Fr pk s)
    (hraw : Raw s p) (hp : Encodable p) (hsig : SigInMem s p) (hgd : DigMem s gd) (z1 : Zero s 0x10000) (z2 : Zero s 0x28000)
    (h8 : s.getReg .x8 = BitVec.ofNat 64 carry) : Sim s (afterDigest pk p gd carry) 186777 183777 Done := by
  refine Sim.steps (blk v29 (by decide) s hpc trivial) 30 (by decide) (by decide) (n := 186747) (K := 183747) ?_
  have hr : p.authTopRem < AUTH_TOP_HI * 2 ^ 80 := hp.2.2.1
  have hT : s.getMem 16776352#64 = BitVec.ofNat 64 HMSG_T := (hf.ro 70 (by decide)).trans ro_T
  have c0 : s.getMem 4240#64 = BitVec.ofNat 64 (p.authTopRem % 2 ^ 64) := hsig.top.1.trans (by
    apply BitVec.eq_of_toNat_eq; simp)
  have c1 : s.getMem 4248#64 = BitVec.ofNat 64 (p.authTopRem / 2 ^ 64) := hsig.top.2
  obtain ⟨hV', q1, q2⟩ := join_math (T := HMSG_T) rfl hr hc c0 c1 hT h8
  generalize hV : p.authTopRem * HMSG_T + carry = V at hV' q1 q2
  have x29 : (v29.res.toState s).getReg .x29 = BitVec.ofNat 64 (V * 2 ^ mBit 3 1) := q1
  have x30 : (v29.res.toState s).getReg .x30 = BitVec.ofNat 64 (V * 2 ^ mBit 3 1 / 2 ^ 64) := q2
  have pc1 : (v29.res.toState s).pc = if (!((v29.res.toState s).getReg .x30 >>> 56).ult 27#64) then PV 97 else PV 50 := rfl
  have ft : Fr pk (v29.res.toState s) := hf.same rfl fun _ => rfl
  have wt : Raw (v29.res.toState s) p := hraw.keep fun _ _ => rfl
  have gt : SigInMem (v29.res.toState s) p := sig_keep hsig fun _ _ => rfl
  have dt : DigMem (v29.res.toState s) gd := dg_keep hgd fun _ _ => rfl
  have y1 : Zero (v29.res.toState s) 0x10000 := z1
  have y2 : Zero (v29.res.toState s) 0x28000 := z2
  clear q1 q2 hT c0 c1
  generalize v29.res.toState s = t at *
  have hcmp : (t.getReg .x30 >>> 56).ult 27#64 = decide (V * (PK_R * 2 ^ mBit 3 1) < MERKLE_RADIX) := by
    have e19 : 2 ^ mBit 3 1 = 2 ^ 19 := rfl
    rw [x30, e19, BitVec.ult, bv_shr_ofNat_toNat _ 56 (by omega), show (27#64 : Word).toNat = 27 from rfl, show MERKLE_RADIX = 135 * 2 ^ 120 from rfl]
    congr 1; rw [eq_iff_iff]; unfold PK_R; omega
  rw [afterDigest_eq pk p gd carry V hV]
  by_cases h : V * (PK_R * 2 ^ mBit 3 1) < MERKLE_RADIX
  · rw [hcmp, decide_eq_true h, if_neg (by decide)] at pc1
    rw [if_pos h]
    exact slots_run_of_bgs BG HT PS _ pc1 gd p V ft wt hp gt dt h y1 y2 x29 x30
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
theorem dig_run_of_bgs (BG : BgsVerifySpec) (HT : HtSpec) (PS : PathSpec) (s : MachineState) (hpc : s.pc = PV 25) (p : ParsedSig) (a : BitVec 256) (hf : Fr pk s) (hh : HoutAt s a)
    (hraw : Raw s p) (hp : Encodable p) (hsig : SigInMem s p) (z1 : Zero s 0x10000) (z2 : Zero s 0x28000) : Sim s (afterHash pk p a) 187454 184454 Done := by
  refine Sim.steps (blk v25 (by decide) s hpc trivial) 1 (by decide) (by decide) (n := 187453) (K := 184453) ?_
  obtain ⟨t, k, c, hk, hc, hst, ⟨h1, h2, h3⟩, h4⟩ := checkHmsg_spec codeAt_VF_check_hmsg (v25.res.toState s) rfl a hf.ro hh
  refine Sim.steps hst 73 (by omega) hc (n := 187380) (K := 184380) ?_
  replace h3 : ∀ b, t.getMem b = s.getMem b := fun b => h3 b (by simp)
  have pt := rpc 26 h1 rfl (by decide)
  have p1 : (v26.res.toState t).pc = if (t.getReg .x10 == 0#64) then PV 97 else PV 27 := rfl
  refine Sim.steps (blk v26 (by decide) t pt trivial) 1 (by decide) (by decide) (n := 187379) (K := 184379) ?_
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
    refine Sim.steps (blk v27 (by decide) _ p1 trivial) 2 (by decide) (by decide) (n := 187377) (K := 184377) ?_
    set u := v27.res.toState (v26.res.toState t)
    have hu : ∀ b, u.getMem b = s.getMem b := h3
    have fu : Fr pk u := hf.same (h2 .x2 (by decide)) hu
    obtain ⟨w, k', c', hk', hc', hst', ⟨g1, g2, g3⟩, g4⟩ := decodeHmsgFieldsV_spec codeAt_VF_decode_hmsg_fields u rfl a gd carry
      (hout_keep hh fun b _ => hu b) fu.mt hd r2 r3
    refine Sim.steps hst' 600 (by omega) hc' (n := 186777) (K := 183777) ?_
    exact join_run_of_bgs BG HT PS w (rpc 29 g1 rfl (by decide)) gd p carry (carry_lt hd) (fu.next (g2 .x2 (by decide)) g3 (by decide) (by decide))
      ((hraw.keep fun b _ => hu b).keep (eqOn g3 (by decide))) hp
      (sig_keep (sig_keep hsig fun b _ => hu b) (eqOn g3 (by decide))) (digMem_of g4) (zero_keep (zero_keep z1 fun b _ => hu b) (eqOn g3 (by decide)))
      (zero_keep (zero_keep z2 fun b _ => hu b) (eqOn g3 (by decide))) ((g2 .x8 (by decide)).trans r1)

/-- The message hash. -/
theorem hash_run_of_bgs (BG : BgsVerifySpec) (HT : HtSpec) (PS : PathSpec) (s : MachineState) (hpc : s.pc = PV 2) (p : ParsedSig) (msg : Message) (hf : Fr pk s) (hmsg : MsgInMem s msg)
    (hraw : Raw s p) (hp : Encodable p) (hsig : SigInMem s p) (z1 : Zero s 0x10000) (z2 : Zero s 0x28000) :
    Sim s (hQuery (wireHMsg (widen p.r) msg) >>= afterHash pk p) 187477 184476 Done := by
  refine Sim.steps (blk v2 (by decide) s hpc trivial) 22 (by decide) (by decide) (n := 187455) (K := 184454) ?_
  have hw : MemEqOutside [(0x1000, 0x1040)] s (v2.res.toState s) := writes s _ (by decide)
  set u := v2.res.toState s with hu
  have hq : hashInput u = wireHMsg (widen p.r) msg := by
    refine hashInput_eq_mkQuery u 0x1000#64 1 le_rfl _ rfl rfl (by decide) (by decide) fun j hj => ?_
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [rfl, hsig.r0.trans (widen_lo _).symm, hsig.r1.trans (widen_hi _).symm, hmsg 0 (by decide), hmsg 1 (by decide), hmsg 2 (by decide), hmsg 3 (by decide), rfl]
  have hh := SimRun.of_hash (ecall_at 24 rfl u rfl) rfl
    (hashArgumentsValid_of u 0x1000#64 0x1040#64 1 rfl rfl rfl le_rfl (by decide) (by decide) (by decide) (by decide)) hq
  refine Sim.bind (n := 1) (K := 0) (n' := 187454) (K' := 184454) (P := fun t a => t = writeHash u a) (SimRun.conseq hh le_rfl ?_) ?_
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
    refine dig_run_of_bgs BG HT PS _ rfl p a (hf.next (hg .x2) hm (by decide) (by decide)) (fun i hi => ?_) (hraw.keep (eqOn hm (by decide))) hp (sig_keep hsig (eqOn hm (by decide)))
      (zero_keep z1 (eqOn hm (by decide))) (zero_keep z2 (eqOn hm (by decide)))
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
    exacts [w0, w1, w2, w3]

theorem parsed_eq (msg : Message) (p : ParsedSig) : verifyParsedM pk msg p = hQuery (wireHMsg (widen p.r) msg) >>= afterHash pk p := by
  -- Abstract each input before unfolding the match that consumes it.
  unfold verifyParsedM
  generalize hQuery (wireHMsg (widen p.r) msg) = query
  unfold afterHash
  generalize decodeHMsg = digest
  unfold afterDecode afterDigest
  generalize authTopJoin = join
  -- Keep the join abstract during the conversion, even after proof reduction.
  as_aux_lemma =>
    unfold afterJoin
    generalize padOK = pad, ftsVerifyM = fts, layersM = layers, pkUnpackSum pk = pkSum
    as_aux_lemma => rfl

/-- The whole program from any state matching `verify_boot_init`. -/
theorem run_from_state_of_bgs (BG : BgsVerifySpec) (UN : UnpackSpec) (HT : HtSpec) (PS : PathSpec) (msg : Message) (sig : Sig) (s : MachineState)
    (h1 : s.pc = 0x1000#64) (h2 : s.getReg .x2 = 0xfffe00#64) (h3 : PkInMem s pk) (h4 : MsgInMem s msg)
    (h5 : readBuffer s 80 S_BYTES = sig) (h6 : BootAt s) (h7 : ∀ a : Word, 2856 ≤ a.toNat → a.toNat < 0xfffe00 → s.getMem a = 0) :
    Sim s (verifyIdeal pk msg sig) 258658 255657 Done := by
  have hst0 : Steps verifyImage s 1 1 (v0.res.toState s) := blk v0 (by decide) s h1 trivial
  set s0 := v0.res.toState s
  have hbootC : CodeAt verifyImage VF_PC_boot MtExpand.fullBootWords := by
    have h := CodeAt.sub codeAt_VF_boot 0 63 (by decide)
    rw [verify_boot_code] at h; exact h
  obtain ⟨s1, hst1, hpc1, hs1_3, _, htabs1, hmem1, hreg1⟩ := MtExpand.run_boot hbootC s0 rfl h2 h6
  have hexitC : CodeAt verifyImage 0x2cd0#64 bootExitWords := by
    have h := CodeAt.sub codeAt_VF_boot 63 2 (by decide)
    rw [verify_boot_code] at h
    have he : ((MtExpand.fullBootWords ++ bootExitWords).drop 63).take 2 = bootExitWords := by decide +kernel
    have hp : VF_PC_boot + 252#64 = 0x2cd0#64 := by decide
    rw [he, hp] at h
    exact h
  have hst2 : Steps verifyImage s1 2 2 (symBootExit.res.toState s1) := symRun_sound symBootExit hexitC s1 hpc1 trivial
  refine Sim.steps ((hst0.trans hst1).trans hst2) 13180 le_rfl le_rfl (n := 245478) (K := 242477) ?_
  set u := symBootExit.res.toState s1
  have hu1 : u.pc = VF_PC_unpack_sig := rfl
  have hux1 : u.getReg .x1 = PV 1 := hreg1 .x1 (by decide)
  have hux2 : u.getReg .x2 = BitVec.ofNat 64 VF_R0 := by
    show s1.getReg .x3 + 0x5f0#64 = _
    rw [hs1_3]; decide
  have hm_u : ∀ a, u.getMem a = s1.getMem a := fun _ => rfl
  have hm_low : ∀ a : Word, a.toNat < VF_R0 → u.getMem a = s.getMem a := fun a ha =>
    (hm_u a).trans (hmem1 a (.inl (by unfold VF_R0 at ha; exact ha)))
  have h3u : PkInMem u pk := pk_keep h3 fun a ⟨r, hr, h1', h2'⟩ => hm_low a (by
    simp only [ioR, List.mem_singleton] at hr; subst hr; unfold VF_R0; omega)
  have h4u : MsgInMem u msg := msg_keep h4 fun a ⟨r, hr, h1', h2'⟩ => hm_low a (by
    simp only [ioR, List.mem_singleton] at hr; subst hr; unfold VF_R0; omega)
  have h5u : readBuffer u 80 S_BYTES = sig := (raw_keep (s := s) (t := u) fun a ⟨r, hr, h1', h2'⟩ => hm_low a (by
    simp only [rawR, List.mem_singleton] at hr; subst hr; unfold VF_R0; omega)).trans h5
  have h7u : ∀ a : Word, 2856 ≤ a.toNat → a.toNat < VF_R0 → u.getMem a = 0 := fun a ha ha' =>
    (hm_low a ha').trans (h7 a ha (by unfold VF_R0 at ha'; omega))
  have htabsU : VfTabsAt u := ⟨fun i hi => (hm_u _).trans (htabs1.1 i hi), fun i hi => (hm_u _).trans (htabs1.2.1 i hi),
    fun i hi => (hm_u _).trans (htabs1.2.2.1 i hi), fun i hi => (hm_u _).trans (htabs1.2.2.2.1 i hi),
    fun i hi => (hm_u _).trans (htabs1.2.2.2.2 i hi)⟩
  have fu : Fr pk u := ⟨hux2, htabsU.2.2.2.2, h3u,
    ⟨fun i hi => (htabsU.1 i hi).trans (r0_words i hi),
     fun i hi => (htabsU.2.1 i hi).trans (r1_words i hi),
     fun i hi => (htabsU.2.2.1 i hi).trans (r14_words i hi),
     fun i hi => (htabsU.2.2.2.1 i hi).trans (mt_words i hi)⟩⟩
  obtain ⟨t, k, c, hk, hc, hst, ⟨g1, g2, g3⟩, g4⟩ := UN u sig hu1 fu.ro h5u (fu.ok (by decide)) fu.hi
  rw [fu.stk] at g3
  refine Sim.steps hst 58000 hk hc (n := 187478) (K := 184477) ?_
  have p1 : (v1.res.toState t).pc = if (t.getReg .x10 == 0#64) then PV 97 else PV 2 := rfl
  refine Sim.steps (blk v1 (by decide) t (rpc 1 g1 hux1 (by decide)) trivial) 1 (by decide) (by decide) (n := 187477) (K := 184476) ?_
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
    have z : ∀ b, 2856 ≤ b → b + 0x18000 ≤ VF_R0 → Zero u b := fun b h h' a ha ha' => h7u a (by omega) (by omega)
    exact hash_run_of_bgs BG HT PS _ p1 p msg ((fu.next (g2 .x2 (by decide)) g3 (by decide) (by decide)).same rfl fun _ => rfl)
      (msg_keep (s := u) h4u (eqOn g3 (by decide))) ⟨sig, (raw_keep (s := u) (eqOn g3 (by decide))).trans h5u, hd⟩ (Bind2.encode_decode hd).1 (sig_keep g4.2 fun _ _ => rfl)
      (zero_keep (s := u) (z 0x10000 (by decide) (by decide)) (eqOn g3 (by decide)))
      (zero_keep (s := u) (z 0x28000 (by decide) (by decide)) (eqOn g3 (by decide)))

/-- The whole program. -/
theorem all_run_of_bgs (BG : BgsVerifySpec) (UN : UnpackSpec) (HT : HtSpec) (PS : PathSpec) (msg : Message) (sig : Sig) : Sim (initialState vfSub .verify (msg, pk, sig)) (verifyIdeal pk msg sig) 258658 255657 Done := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := verify_boot_init msg pk sig
  exact run_from_state_of_bgs BG UN HT PS msg sig _ h1 h2 h3 h4 h5 h6 h7

end ShrincsGolfCandidate.S2769.Machine.VerifyTopP

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds

set_option maxRecDepth 8000

/-- Cycles besides the compressions: `unpack_sig`, `bgs_verify`, two tables, `ht_verify`, `path_slots`, 1,500 main/digest, and 13,180 compressed boot. -/
abbrev VF_OWN : Nat := 58000 + 30000 + 42000 + 110000 + 1700 + 1500 + 13180
theorem vf_sum : ORACLE_QUERY_RISCV_CYCLES * VERIFY_COMPS + VF_OWN ≤ 551000 := by decide

theorem verify_sim_of_bgs (BG : VerifyTopP.BgsVerifySpec) (UN : UnpackSpec) (HT : HtSpec) (msg : Message) (pk : PublicKey) (sig : Sig) : ExecSim
    (fun e ok blks _ => e.exit = (if ok then .success else .failure) ∧ e.compressions = blks ∧ e.cycles ≤ ORACLE_QUERY_RISCV_CYCLES * blks + VF_OWN)
    (Riscv.execute verifyImage CYCLE_LIMIT (initialState vfSub .verify (msg, pk, sig))) (verifyIdeal pk msg sig) :=
  (VerifyTopP.all_run_of_bgs (pk := pk) BG UN HT pathSlots_spec msg sig).halt (by decide) fun t ok c ⟨⟨h1, h2, h3⟩, h4⟩ _ => by
    refine ⟨h1, h2, ?_, rfl, ?_⟩
    · cases ok <;> simp [h3]
    · simp only [VF_OWN]; omega

end ShrincsGolfCandidate.S2769.Machine
