import ShrincsGolfCandidate.Match.Machine.VerifyTopRun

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
def afterJoin (pk : PublicKey) (p : ParsedSig) (gd : GoodDigest) (carry : Nat) (o : Option Nat) : OracleComp HashSpec Bool :=
  match o with
  | none => pure false
  | some _ =>
    if !padOK gd.pos p then pure false
    else ftsVerifyM gd p >>= layersTopM pk gd.pos p carry
/-- Verification after a good digest. -/
def afterDigest (pk : PublicKey) (p : ParsedSig) (gd : GoodDigest) (carry : Nat) : OracleComp HashSpec Bool := afterJoin pk p gd carry (authTopJoin p.authTopRem carry 0)

/-- The received signature. -/
structure Raw (s : MachineState) (p : ParsedSig) : Prop where
  ex : ∃ sig, readBuffer s 80 S_BYTES = sig ∧ decodeSig sig = some p
theorem Raw.keep {s t : MachineState} {p : ParsedSig} (h : Raw s p) (e : EqOn rawR s t) : Raw t p := by
  obtain ⟨sig, h1, h2⟩ := h.ex
  exact ⟨sig, (raw_keep e).trans h1, h2⟩

/-- `path_slots`, then `bgs_verify` and `ht_verify`. -/
theorem path_run (HT : HtTopSpec) (PS : PathSpec) (s : MachineState) (hpc : s.pc = PV 64) (gd : GoodDigest) (p : ParsedSig) (carry : Nat) (hf : Fr pk s) (hr : Raw s p)
    (hp : Encodable p) (hcarry : carry < HMSG_T) (hsig : SigInMem s p) (hgd : DigestInMem s gd)
    (hb : (K_TOP * p.authTopRem * HMSG_T + carry) * 2 ^ mBit 3 1 < MERKLE_RADIX)
    (hat : TopSlot s (K_TOP * p.authTopRem * HMSG_T + carry)) (hdp : ∀ l < 4, DpInMem s (dpA l) (htW l) (htV l)) :
    Sim s (if !padOK gd.pos p then pure false else ftsVerifyM gd p >>= layersTopM pk gd.pos p carry) 151204 148704 Done := by
  refine Sim.steps (blk v68 (by decide) s hpc trivial) 1 (by decide) (by decide) (n := 151203) (K := 148703) ?_
  set u := v68.res.toState s
  have fu : Fr pk u := hf.same rfl (fun _ => rfl) rfl
  have su : SigInMem u p := sig_keep hsig fun _ _ => rfl
  have du : DigestInMem u gd := dg_keep hgd fun _ _ => rfl
  have au : TopSlot u (K_TOP * p.authTopRem * HMSG_T + carry) := top_keep hat fun _ _ => rfl
  have pu : ∀ l < 4, DpInMem u (dpA l) (htW l) (htV l) := dps_keep (ws := []) hdp (fun _ _ => rfl) (by decide)
  obtain ⟨sig, r1, r2⟩ := (hr.keep (t := u) fun _ _ => rfl).ex
  obtain ⟨t, k, c, hk, hc, hst, ⟨h1, h2, h3⟩, hpad, h4⟩ := PS u sig p gd rfl fu.tp fu.ro r1 r2 su du
  refine Sim.steps hst 1700 hk hc (n := 149503) (K := 147003) ?_
  rw [if_neg (by simp [hpad])]
  exact bgs_run HT _ (rpc 65 h1 rfl (by decide)) gd p carry (fu.next (h2 .x2 (by decide)) h3 (by decide) (by decide) (h2 .x4 (by decide))) hp hcarry
    (sig_keep su (eqOn h3 (by decide))) (dg_keep du (eqOn h3 (by decide))) hb h4 (top_keep au (eqOn h3 (by decide))) (dps_keep pu h3 (by decide))

/-- The two tables, then `path_slots`: the tables are built before anything else is written. -/
theorem dp_run (HT : HtTopSpec) (PS : PathSpec) (s : MachineState) (hpc : s.pc = PV 54) (gd : GoodDigest) (p : ParsedSig) (carry : Nat) (hf : Fr pk s) (hr : Raw s p)
    (hp : Encodable p) (hcarry : carry < HMSG_T) (hsig : SigInMem s p) (hgd : DigestInMem s gd)
    (hb : (K_TOP * p.authTopRem * HMSG_T + carry) * 2 ^ mBit 3 1 < MERKLE_RADIX)
    (hat : TopSlot s (K_TOP * p.authTopRem * HMSG_T + carry)) (z1 : Zero s 0x10000) (z2 : Zero s 0x28000) :
    Sim s (if !padOK gd.pos p then pure false else ftsVerifyM gd p >>= layersTopM pk gd.pos p carry) 193214 190714 Done := by
  refine Sim.steps (blk v58 (by decide) s hpc trivial) 5 (by decide) (by decide) (n := 193209) (K := 190709) ?_
  set u := v58.res.toState s
  have fu : Fr pk u := hf.same rfl (fun _ => rfl) rfl
  have ru : Raw u p := hr.keep fun _ _ => rfl
  have su : SigInMem u p := sig_keep hsig fun _ _ => rfl
  have du : DigestInMem u gd := dg_keep hgd fun _ _ => rfl
  have au : TopSlot u (K_TOP * p.authTopRem * HMSG_T + carry) := top_keep hat fun _ _ => rfl
  obtain ⟨t, k, c, hk, hc, hst, ⟨h1, h2, h3⟩, h4⟩ := buildDp_spec codeAt_VF_build_dp0_only u rfl 1 (by decide) z1 rfl rfl rfl rfl
  refine Sim.steps hst 21000 hk hc (n := 172209) (K := 169709) ?_
  replace h3 : MemEqOutside [(0x10000, 0x28000)] u t := h3
  have ft := fu.next (h2 .x2 (by decide)) h3 (by decide) (by decide) (h2 .x4 (by decide))
  refine Sim.steps (blk v63 (by decide) t (rpc 59 h1 rfl (by decide)) trivial) 5 (by decide) (by decide) (n := 172204) (K := 169704) ?_
  set v := v63.res.toState t
  have fv : Fr pk v := ft.same rfl (fun _ => rfl) rfl
  have z2' : Zero v 0x28000 := zero_keep z2 (eqOn (t := t) (s := u) h3 (by decide))
  obtain ⟨w, k', c', hk', hc', hst', ⟨g1, g2, g3⟩, g4⟩ := buildDp_spec codeAt_VF_build_dp0_only v rfl 2 (by decide) z2' rfl rfl rfl rfl
  refine Sim.steps hst' 21000 hk' hc' (n := 151204) (K := 148704) ?_
  replace g3 : MemEqOutside [(0x28000, 0x40000)] v w := g3
  have e1 : MemEqOutside [(0x10000, 0x40000)] u w := fun a ha => by
    have := ha _ (List.mem_singleton.mpr rfl)
    exact (g3 a (by simp only [List.mem_singleton, forall_eq]; omega)).trans (h3 a (by simp only [List.mem_singleton, forall_eq]; omega))
  have d1 : DpInMem w 0x10000 43 400 := dp_keep (s := v) h4 (eqOn g3 (by decide)) (by decide) (by decide)
  refine path_run HT PS w (rpc 64 g1 rfl (by decide)) gd p carry (fv.next (g2 .x2 (by decide)) g3 (by decide) (by decide) (g2 .x4 (by decide))) (ru.keep (eqOn e1 (by decide))) hp hcarry
    (sig_keep su (eqOn e1 (by decide))) (dg_keep du (eqOn e1 (by decide))) hb (top_keep au (eqOn e1 (by decide))) (fun l hl => ?_)
  rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl
  exacts [dpInMem_mono g4 (by decide), d1, g4, d1]

/-- Storing the top sibling, then the tables, `path_slots`, `bgs_verify` and `ht_verify`. -/
theorem slots_run (HT : HtTopSpec) (PS : PathSpec) (s : MachineState) (hpc : s.pc = PV 45) (gd : GoodDigest) (p : ParsedSig) (carry : Nat) (hf : Fr pk s) (hr : Raw s p)
    (hp : Encodable p) (hcarry : carry < HMSG_T) (hsig : SigInMem s p) (hgd : DigestInMem s gd)
    (hb : (K_TOP * p.authTopRem * HMSG_T + carry) * 2 ^ mBit 3 1 < MERKLE_RADIX) (z1 : Zero s 0x10000) (z2 : Zero s 0x28000)
    (t0 : s.getReg .x29 = BitVec.ofNat 64 ((K_TOP * p.authTopRem * HMSG_T + carry) * 2 ^ mBit 3 1))
    (t1 : s.getReg .x30 = BitVec.ofNat 64 ((K_TOP * p.authTopRem * HMSG_T + carry) * 2 ^ mBit 3 1 / 2 ^ 64)) :
    Sim s (if !padOK gd.pos p then pure false else ftsVerifyM gd p >>= layersTopM pk gd.pos p carry) 193247 190747 Done := by
  refine Sim.steps (blk v50 (by decide) s hpc trivial) 9 (by decide) (by decide) (n := 193238) (K := 190738) ?_
  have hw : MemEqOutside [(0x3520, 0x3540)] s (v50.res.toState s) := writes s _ (by decide)
  set u := v50.res.toState s
  have fu : Fr pk u := hf.next rfl hw (by decide) (by decide) rfl
  have au : TopSlot u (K_TOP * p.authTopRem * HMSG_T + carry) := ⟨t0, t1, rfl⟩
  exact (dp_run HT PS u rfl gd p carry fu (hr.keep (eqOn hw (by decide))) hp hcarry (sig_keep hsig (eqOn hw (by decide))) (dg_keep hgd (eqOn hw (by decide))) hb au
    (zero_keep z1 (eqOn hw (by decide))) (zero_keep z2 (eqOn hw (by decide)))).mono (by decide) (by decide)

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
theorem join_math {r T c : Nat} (hT : T = K_TOP * HMSG_T) (hr : r < AUTH_TOP_HI * 2 ^ 80) (hc : c < T) {a0 a1 wT w8 : Word} (h0 : a0 = BitVec.ofNat 64 (r % 2 ^ 64))
    (h1 : a1 = BitVec.ofNat 64 (r / 2 ^ 64)) (h2 : wT = BitVec.ofNat 64 T) (h3 : w8 = BitVec.ofNat 64 c) :
    r * T + c < 2 ^ 109 ∧ (a0 * wT + w8) <<< 19 = BitVec.ofNat 64 ((r * T + c) * 2 ^ 19) ∧
    ((rv64_mulhu a0 wT + a1 * wT + if (a0 * wT + w8).ult w8 = true then 1 else 0) <<< 19 ||| (a0 * wT + w8) >>> 45) = BitVec.ofNat 64 ((r * T + c) * 2 ^ 19 / 2 ^ 64) := by
  have hV : r * T + c < 2 ^ 109 := by subst hT; simp only [K_TOP, HMSG_T, AUTH_TOP_HI] at hr hc ⊢; omega
  obtain ⟨m1, m2, -, -⟩ := u128_mul_add_merkle (rem := r) (T := T) (carry := c) (by subst hT; simp only [K_TOP, HMSG_T]; omega) (by subst hT; simp only [K_TOP, HMSG_T] at hc ⊢; omega) (by omega)
  rw [← h0, ← h1, ← h2, ← h3] at m2
  rw [← h0, ← h2, ← h3] at m1
  obtain ⟨q1, q2⟩ := shl19 hV
  rw [← m1] at q1
  rw [← m1, ← m2] at q2
  exact ⟨hV, q1, q2⟩

theorem afterDigest_eq (pk : PublicKey) (p : ParsedSig) (gd : GoodDigest) (carry V : Nat) (hV : K_TOP * p.authTopRem * HMSG_T + carry = V) :
    afterDigest pk p gd carry = if V * 2 ^ mBit 3 1 < MERKLE_RADIX then
      (if !padOK gd.pos p then pure false else ftsVerifyM gd p >>= layersTopM pk gd.pos p carry) else pure false := by
  have e : authTopJoin p.authTopRem carry 0 = if V * 2 ^ mBit 3 1 < MERKLE_RADIX then some V else none := by
    unfold authTopJoin; rw [Nat.add_zero, hV]
  unfold afterDigest afterJoin
  rewrite [e]
  by_cases h : V * 2 ^ mBit 3 1 < MERKLE_RADIX
  · rewrite [if_pos h, if_pos h]; rfl
  · rewrite [if_neg h, if_neg h]; rfl

/-- The carried part of the top sibling (`b = 0` early range check). -/
theorem join_run (HT : HtTopSpec) (PS : PathSpec) (s : MachineState) (hpc : s.pc = PV 26) (gd : GoodDigest) (p : ParsedSig) (carry : Nat) (hc : carry < HMSG_T) (hf : Fr pk s)
    (hraw : Raw s p) (hp : Encodable p) (hsig : SigInMem s p) (hgd : DigestInMem s gd) (z1 : Zero s 0x10000) (z2 : Zero s 0x28000)
    (h8 : s.getReg .x8 = BitVec.ofNat 64 carry) : Sim s (afterDigest pk p gd carry) 193277 190777 Done := by
  refine Sim.steps (blk v29 (by decide) s hpc (by simp [Result.obligs, v29.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hf.tp] <;> decide)) 30 (by decide) (by decide) (n := 193247) (K := 190747) ?_
  have hr : p.authTopRem < AUTH_TOP_HI * 2 ^ 80 := hp.2.2.1
  have hc' : carry < K_TOP * HMSG_T := by simp only [K_TOP, HMSG_T] at hc ⊢; omega
  have hT : (415800#64 : Word) = BitVec.ofNat 64 (K_TOP * HMSG_T) := rfl
  have c0 : s.getMem 4240#64 = BitVec.ofNat 64 (p.authTopRem % 2 ^ 64) := hsig.top.1.trans (by
    apply BitVec.eq_of_toNat_eq; simp)
  have c1 : s.getMem 4248#64 = BitVec.ofNat 64 (p.authTopRem / 2 ^ 64) := hsig.top.2
  obtain ⟨hV', q1, q2⟩ := join_math (T := K_TOP * HMSG_T) rfl hr hc' c0 c1 hT h8
  have hVe : p.authTopRem * (K_TOP * HMSG_T) + carry = K_TOP * p.authTopRem * HMSG_T + carry := by ring
  rw [hVe] at hV' q1 q2
  set V := K_TOP * p.authTopRem * HMSG_T + carry
  have x29 : (v29.res.toState s).getReg .x29 = BitVec.ofNat 64 (V * 2 ^ mBit 3 1) := by
    simp only [Result.toState_getReg, v29.res, RegFile.get, E.eval, BinOp.eval, hf.tp, BitVec.reduceAdd]; exact q1
  have x30 : (v29.res.toState s).getReg .x30 = BitVec.ofNat 64 (V * 2 ^ mBit 3 1 / 2 ^ 64) := by
    simp only [Result.toState_getReg, v29.res, RegFile.get, E.eval, BinOp.eval, hf.tp, BitVec.reduceAdd]; exact q2
  have pc1 : (v29.res.toState s).pc = if (!((v29.res.toState s).getReg .x30 >>> 56).ult 140#64) then PV 69 else PV 45 := rfl
  have ft : Fr pk (v29.res.toState s) := hf.same rfl (fun _ => rfl) rfl
  have wt : Raw (v29.res.toState s) p := hraw.keep fun _ _ => rfl
  have gt : SigInMem (v29.res.toState s) p := sig_keep hsig fun _ _ => rfl
  have dt : DigestInMem (v29.res.toState s) gd := dg_keep hgd fun _ _ => rfl
  have y1 : Zero (v29.res.toState s) 0x10000 := z1
  have y2 : Zero (v29.res.toState s) 0x28000 := z2
  clear q1 q2 hT c0 c1
  generalize v29.res.toState s = t at *
  have hcmp : (t.getReg .x30 >>> 56).ult 140#64 = decide (V * 2 ^ mBit 3 1 < MERKLE_RADIX) := by
    have e19 : 2 ^ mBit 3 1 = 2 ^ 19 := rfl
    rw [x30, e19, BitVec.ult, bv_shr_ofNat_toNat _ 56 (by omega), show (140#64 : Word).toNat = 140 from rfl, show MERKLE_RADIX = 140 * 2 ^ 120 from rfl]
    congr 1; rw [eq_iff_iff]; omega
  rw [afterDigest_eq pk p gd carry V rfl]
  by_cases h : V * 2 ^ mBit 3 1 < MERKLE_RADIX
  · rw [hcmp, decide_eq_true h, if_neg (by decide)] at pc1
    rw [if_pos h]
    exact slots_run HT PS _ pc1 gd p carry ft wt hp hc gt dt h y1 y2 x29 x30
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
theorem dig_run (HT : HtTopSpec) (PS : PathSpec) (s : MachineState) (hpc : s.pc = PV 22) (p : ParsedSig) (a : BitVec 256) (hf : Fr pk s) (hh : HoutAt s a)
    (hraw : Raw s p) (hp : Encodable p) (hsig : SigInMem s p) (z1 : Zero s 0x10000) (z2 : Zero s 0x28000) : Sim s (afterHash pk p a) 193954 191454 Done := by
  refine Sim.steps (blk v25 (by decide) s hpc trivial) 1 (by decide) (by decide) (n := 193953) (K := 191453) ?_
  obtain ⟨t, k, c, hk, hc, hst, ⟨h1, h2, h3⟩, h4⟩ := checkHmsg_spec codeAt_VF_check_hmsg (v25.res.toState s) rfl a hf.ro hh
  refine Sim.steps hst 73 (by omega) hc (n := 193880) (K := 191380) ?_
  replace h3 : ∀ b, t.getMem b = s.getMem b := fun b => h3 b (by simp)
  have pt := rpc 23 h1 rfl (by decide)
  have p1 : (v26.res.toState t).pc = if (t.getReg .x10 == 0#64) then PV 69 else PV 24 := rfl
  refine Sim.steps (blk v26 (by decide) t pt trivial) 1 (by decide) (by decide) (n := 193879) (K := 191379) ?_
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
    refine Sim.steps (blk v27 (by decide) _ p1 trivial) 2 (by decide) (by decide) (n := 193877) (K := 191377) ?_
    set u := v27.res.toState (v26.res.toState t)
    have hu : ∀ b, u.getMem b = s.getMem b := h3
    have fu : Fr pk u := hf.same (h2 .x2 (by decide)) hu (h2 .x4 (by decide))
    obtain ⟨w, k', c', hk', hc', hst', ⟨g1, g2, g3⟩, g4⟩ := decodeHmsgFields_spec codeAt_VF_decode_hmsg_fields u rfl a gd carry
      (hout_keep hh fun b _ => hu b) hd r2 r3
    refine Sim.steps hst' 600 (by omega) hc' (n := 193277) (K := 190777) ?_
    exact join_run HT PS w (rpc 26 g1 rfl (by decide)) gd p carry (carry_lt hd) (fu.next (g2 .x2 (by decide)) g3 (by decide) (by decide) (g2 .x4 (by decide)))
      ((hraw.keep fun b _ => hu b).keep (eqOn g3 (by decide))) hp
      (sig_keep (sig_keep hsig fun b _ => hu b) (eqOn g3 (by decide))) g4 (zero_keep (zero_keep z1 fun b _ => hu b) (eqOn g3 (by decide)))
      (zero_keep (zero_keep z2 fun b _ => hu b) (eqOn g3 (by decide))) ((g2 .x8 (by decide)).trans r1)

/-- The message hash. -/
theorem hash_run (HT : HtTopSpec) (PS : PathSpec) (s : MachineState) (hpc : s.pc = PV 1) (p : ParsedSig) (msg : Message) (hf : Fr pk s) (hmsg : MsgInMem s msg)
    (hraw : Raw s p) (hp : Encodable p) (hsig : SigInMem s p) (z1 : Zero s 0x10000) (z2 : Zero s 0x28000) :
    Sim s (hQuery (wireHMsg p.r msg) >>= afterHash pk p) 193977 191476 Done := by
  refine Sim.steps (blk v2 (by decide) s hpc (by simp [Result.obligs, v2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hf.tp] <;> decide)) 22 (by decide) (by decide) (n := 193955) (K := 191454) ?_
  have hw : MemEqOutside [(0x1000, 0x1040)] s (v2.res.toState s) := writes s _ (by decide)
  set u := v2.res.toState s with hu
  have e96 : s.getMem (s.getReg .x4 + 96#64) = BitVec.extractLsb' 0 64 p.r := by rw [hf.tp]; exact hsig.r0
  have e104 : s.getMem (s.getReg .x4 + 104#64) = (p.r.extractLsb' 64 33).setWidth 64 := by rw [hf.tp]; exact hsig.r1
  have h12 : u.getReg .x12 = 0x1040#64 := by
    simp only [hu, Result.toState_getReg, v2.res, RegFile.get, E.eval, BinOp.eval, hf.tp]; rfl
  have hq : hashInput u = wireHMsg p.r msg := by
    refine hashInput_eq_mkQuery u 0x1000#64 1 le_rfl _ rfl rfl (by decide) (by decide) fun j hj => ?_
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [rfl, e96, e104, hmsg 0 (by decide), hmsg 1 (by decide), hmsg 2 (by decide), hmsg 3 (by decide), rfl]
  have hh := SimRun.of_hash (ecall_at 21 rfl u rfl) rfl
    (hashArgumentsValid_of u 0x1000#64 0x1040#64 1 rfl rfl h12 le_rfl (by decide) (by decide) (by decide) (by decide)) hq
  refine Sim.bind (n := 1) (K := 0) (n' := 193954) (K' := 191454) (P := fun t a => t = writeHash u a) (SimRun.conseq hh le_rfl ?_) ?_
  · rintro t a c ⟨h1, rfl⟩ _
    exact ⟨h1, le_rfl⟩
  · rintro t a rfl
    have hm : MemEqOutside [(0x1000, 0x1060)] s (writeHash u a) := fun b hb => by
      have hb' := hb _ (List.mem_singleton.mpr rfl)
      have ne : ∀ k : Nat, 0x1040 ≤ k → k < 0x1060 → b ≠ BitVec.ofNat 64 k := fun k h1 h2 he => by
        rw [he, bv_ofNat_toNat_of_lt (by omega)] at hb'; omega
      rw [writeHash_getMem_ne u a b (by rw [h12]; exact ne 0x1040 (by decide) (by decide)) (by rw [h12]; exact ne 0x1048 (by decide) (by decide))
        (by rw [h12]; exact ne 0x1050 (by decide) (by decide)) (by rw [h12]; exact ne 0x1058 (by decide) (by decide))]
      exact hw b (by simp only [List.mem_singleton, forall_eq]; omega)
    have hg : ∀ r, (writeHash u a).getReg r = u.getReg r := fun r => writeHash_regsPreserved [] u a r (by simp)
    obtain ⟨w0, w1, w2, w3⟩ := writeHash_getMem_words u a
    rw [h12] at w0 w1 w2 w3
    refine dig_run HT PS _ rfl p a (hf.next (hg .x2) hm (by decide) (by decide) (hg .x4)) (fun i hi => ?_) (hraw.keep (eqOn hm (by decide))) hp (sig_keep hsig (eqOn hm (by decide)))
      (zero_keep z1 (eqOn hm (by decide))) (zero_keep z2 (eqOn hm (by decide)))
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
    exacts [w0, w1, w2, w3]

theorem parsed_eq (msg : Message) (p : ParsedSig) : verifyParsedTopM pk msg p = hQuery (wireHMsg p.r msg) >>= afterHash pk p := by
  unfold verifyParsedTopM
  refine bind_congr fun a => ?_
  unfold afterHash
  rcases decodeHMsg a with _ | ⟨gd, carry⟩
  · rfl
  · unfold afterDecode afterDigest
    generalize authTopJoin = J
    simp only
    cases J p.authTopRem carry 0 <;> rfl

/-- The start: the first instruction calls the table decoder, which leaves the table where `RODATA_LO` says and goes on to `unpack_sig` with
the return address of the call. -/
theorem boot_run (msg : Message) (sig : Sig) : ∃ u, Steps verifyImage (initialState vfSub .verify (msg, pk, sig)) (1 + 3243) (1 + 3243) u ∧
    u.pc = VF_PC_unpack_sig ∧ u.getReg .x1 = PV 1 ∧ Fr pk u ∧ MsgInMem u msg ∧ readBuffer u 80 S_BYTES = sig ∧
    ∀ a : Word, 2856 ≤ a.toNat → a.toNat < RODATA_LO → u.getMem a = 0 := by
  obtain ⟨h1, h2, h3, h4, h5, hleb, htail, h7⟩ := verify_init msg pk sig
  set s := initialState vfSub .verify (msg, pk, sig)
  have hk : RODATA_LO = 0xfffa70 := rfl
  have hv : VF_DB = 0xfffdc0 := rfl
  have hb := blk v0 (by decide) s h1 trivial
  obtain ⟨u, hr, hp, hx2, hw, hm, hreg, hx4⟩ := RodecV.vf_run (v0.res.toState s) rfl h2 (hleb.of_getMem_eq fun _ _ => rfl)
  have hlo : ∀ a : Word, a.toNat < RODATA_LO → u.getMem a = s.getMem a := fun a ha => hm a (.inl ha)
  have eq : ∀ rs : List (Nat × Nat), (rs.all fun r => decide (r.2 ≤ RODATA_LO)) = true → EqOn rs s u := fun rs h a ⟨r, hr, _, h2⟩ => by
    have := List.all_eq_true.mp h r hr
    simp only [decide_eq_true_eq] at this
    exact hlo a (by omega)
  refine ⟨u, hb.trans hr, hp, (hreg .x1 (by decide)).trans rfl, ⟨hx2, fun i hi => ?_, pk_keep h3 (eq ioR (by decide)), hx4⟩, msg_keep h4 (eq ioR (by decide)),
    (raw_keep (eq rawR (by decide))).trans h5, fun a h h' => (hlo a h').trans (h7 a h (by omega))⟩
  by_cases h : i < 160
  · exact (hk ▸ hw i h :)
  · exact (hm _ (.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))).trans (htail i (by omega) hi)

/-- The whole program. -/
theorem all_run (UN : UnpackSpec) (HT : HtTopSpec) (PS : PathSpec) (msg : Message) (sig : Sig) : Sim (initialState vfSub .verify (msg, pk, sig)) (verifyIdeal pk msg sig) 255129 252628 Done := by
  obtain ⟨u, hboot, hpu, -, fu, h4, h5, h7⟩ := boot_run (pk := pk) msg sig
  refine Sim.steps hboot 3244 (by decide) (by decide) (n := 251885) (K := 249384) ?_
  obtain ⟨t, k, c, hk, hc, hst, g4⟩ := UN u sig hpu fu.tp fu.ro h5 (fu.ok (by decide)) fu.hi
  refine Sim.steps hst unpackCycles hk hc (n := 193978) (K := 191477) ?_
  rw [verifyIdeal_eq_top]
  cases hd : decodeSig sig with
  | none =>
    rw [hd] at g4
    exact (fail_run _ (g4.trans rfl)).mono (by decide) (by decide)
  | some p =>
    rw [hd] at g4
    obtain ⟨g1, g2, g3, g5⟩ := g4
    rw [fu.stk] at g3
    simp only
    rw [parsed_eq]
    have z : ∀ b, 2856 ≤ b → b + 0x18000 ≤ RODATA_LO → Zero u b := fun b h h' a ha ha' => h7 a (by omega) (by omega)
    exact (hash_run HT PS _ (g1.trans rfl) p msg (fu.next (g2 .x2 (by decide)) g3 (by decide) (by decide) (g2 .x4 (by decide)))
      (msg_keep (s := u) h4 (eqOn g3 (by decide))) ⟨sig, (raw_keep (s := u) (eqOn g3 (by decide))).trans h5, hd⟩ (Bind2.encode_decode hd).1 g5
      (zero_keep (s := u) (z 0x10000 (by decide) (by decide)) (eqOn g3 (by decide)))
      (zero_keep (s := u) (z 0x28000 (by decide) (by decide)) (eqOn g3 (by decide)))).mono (by decide) (by decide)

end ShrincsGolfCandidate.S2769.Machine.VerifyTopP
