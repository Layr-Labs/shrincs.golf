-- Modified 2026-12-24. Move the verifier rank generator (117 words) from the appended boot extension into the 118-word NOP run at 0x30c8; verifier 11,736 bytes, +2 startup cycles; total 46,976 bytes.
-- Modified 2026-12-18 by Kasimir. Use the paired 2,753-byte wire and matching carry.
-- Modified 2026-12-18 by Kasimir. Paired verifier including the HT0 row and three-instruction startup.
-- Modified 2026-12-17. Adapt the layer bounds of yukonautominer PR 1012 to the 98684-cycle startup. The total bound is 245428 + 130 * 2259 = 539098.
-- Modified 2026-12-17. The generated verifier tables need 93554 steps and 98684 cycles, within the previous startup allowance.
-- Modified 2026-12-17 (Yukon, PR 996 rank generator in the PR 1006 verifier): the verifier start-up is 972 steps shorter (PR 996 rank generator +1,668, end-pointer quad loop -2,640): VF_OWN 256,423 -> 255,451, bound 130 * 2,259 + VF_OWN = 549,121 <= 550,800.
-- Modified by ty-perbole. Integrate Sikloon-btc PR 994 (9a7f6b94) path routes with the packed verifier startup.
-- Combined bound including the verifier tape decoder and new routes is 256,423.
-- Modified 2026-12-16. Restore the verifier fold tape from a 528-byte payload before table synthesis, charging 5,478 steps and cycles.
-- Modified 2026-12-16. Rebase prasincs PR 992 boot loops on PiHiker PR 993 key generation and short verifier.
-- Modified 2026-12-16. Rebase prasincs PR 992 P3/P4 verifier loops onto Sikloon-btc PR 991 and adjust handoff, cycle counts and size.
-- Modified 2026-12-17 (Yukon, pad chain): the pad chain costs 372 cycles and the branch dispatcher saves 6; the own-cycle bound rises to 250,892.
-- Modified 2026-12-16 (Yukon, digit calls): the digit calls cost 223 cycles; the own-cycle bound rises to 250,526.
-- Modified 2026-12-16 (Yukon, scan loop): the scan loop costs 1,091 cycles; the own-cycle bound rises to 250,303.
-- Modified 2026-12-16 (Yukon, limb loop): the limb-copy loop saves 88 cycles; the own-cycle bound drops to 249,212.
-- Modified 2026-12-16 (Yukon, group loop): the suffix loop saves 26 cycles; the own-cycle bound drops to 249,300.
-- Modified 2026-12-16 by PiHiker. Store the rank runs as keys to a two-byte dictionary.
-- Modified 2026-12-16 by PiHiker. Batch row copies in groups of four.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker. Verifier packing after Sikloon-btc PR 980 (f26e9c78aa8), on hashsmasher420 PR 979. Repack the reflected decoder and three helpers.
-- Modified 2026-12-16 by PiHiker. Cycle proof adapted from @hashsmasher420, PR #979, 4553fa5f66d0 (Apache-2.0).
-- Modified 2026-12-16 by PiHiker. Read all 133 chain fields with one counted loop.
-- Modified 2026-12-16 by PiHiker. Budget the 87 extra jumps in the verifier.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.BudCount
import ShrincsGolfCandidate.Match.ProgramSearchDefs
import ShrincsGolfCandidate.Match.Machine.VerifyTopRun
import ShrincsGolfCandidate.Match.Machine.Unpack
import ShrincsGolfCandidate.Match.Machine.Slot
set_option debug.skipKernelTC true

/-! # The verify program, from its start to `bgs_verify` -/

namespace ShrincsGolfCandidate.S2769.Machine.Survive.VerifyTopP

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

def PairedPathSpec : Prop :=
  ∀ (s : MachineState) (sig : Sig) (p : ParsedSig) (pos : HTPos),
    s.pc = VF_PC_path_slots → readBuffer s 80 2753 = sig → decodeSig sig = some p →
    s.getMem 0x10f0#64 = BitVec.ofNat 64 pos.lf1.val →
    s.getMem 0x1100#64 = BitVec.ofNat 64 pos.lf3.val →
    (∀ i : Fin N_MERKLE, s.getMem (BitVec.ofNat 64 (0x4000 + 8 * (143 + i.val))) = BitVec.ofNat 64 (p.hi i)) →
    ∃ t k cyc, k ≤ 2443 ∧ cyc ≤ 2443 ∧ Steps verifyImage s k cyc t ∧
      Ret s t allClob [(0x30a0, 0x3520)] ∧ t.getReg .x10 = 1#64 ∧ SlotsInMem t pos p

/-- The subroutine contract used at the call at instruction 61. -/
def BgsVerifySpec : Prop :=
  ∀ (s : MachineState) (_hpc : s.pc = VF_PC_bgs_verify) (gd : PairedVerify.Item) (p : ParsedSig) (_hro : RodataAt s) (_pool : Extra s) (_hsig : SigInMem s p)
    (_hgd : DigMem s gd) (_hsl : SlotsInMem s gd.pos p) (_hp : Encodable p) (_hsp : StackOK s 144) (_hhi : (s.getReg .x2).toNat ≤ Mid.bookBase),
    SimRun verifyImage s (PairedVerify.verifyM PairedVerify.books gd p) 23875 (fun t r c =>
      Ret s t allClob [(0x1000, 0x1060), (0x1240, 0x1260), stk s 144] ∧ NodeRegs t .x10 .x11 .x12 r.1 ∧ NodeRegs t .x13 .x14 .x15 r.2 ∧
      c.cycles ≤ ORACLE_QUERY_RISCV_CYCLES * c.blocks + 23875)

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
theorem bgs_run_of_bgs (BG : BgsVerifySpec) (HT : HtSpec) (s : MachineState) (hpc : s.pc = PV 32) (gd : PairedVerify.Item) (p : ParsedSig) (top : Nat) (hf : Fr pk s)
    (hp : Encodable p) (hsig : SigInMem s p) (hgd : DigMem s gd) (hb : top * (PK_R * 2 ^ mBit 3 1) < MERKLE_RADIX) (hsl : SlotsInMem s gd.pos p) (hat : TopSlot s pk top) :
    Sim s (PairedVerify.verifyM PairedVerify.books gd p >>= fun m => PairedVerify.layersM gd.pos p (pkUnpackSum pk) top 3 0 m >>= fun o => pure (final pk o)) 131067 131067 Done := by
  refine Sim.steps (blk v61 (by decide) s hpc trivial) 1 (by decide) (by decide) (n := 131066) (K := 131066) ?_
  set u := v61.res.toState s
  have fu : Fr pk u := hf.same rfl fun _ => rfl
  have su : SigInMem u p := sig_keep hsig fun _ _ => rfl
  have du : DigMem u gd := dg_keep hgd fun _ _ => rfl
  have lu : SlotsInMem u gd.pos p := slots_keep hsl fun _ _ => rfl
  have au : TopSlot u pk top := top_keep hat fun _ _ => rfl
  have h := BG u rfl gd p fu.ro fu.pool su du lu hp (fu.ok (by decide)) fu.hi
  refine Sim.bind (n := 23875) (K := 23875) (n' := 107191) (K' := 107191)
    (P := fun t r => t.pc = PV 33 ∧ t.getReg .x2 = u.getReg .x2 ∧ MemEqOutside [(0x1000, 0x1060), (0x1240, 0x1260), (STACK_TOP - 144, STACK_TOP)] u t ∧
      NodeRegs t .x10 .x11 .x12 r.1 ∧ NodeRegs t .x13 .x14 .x15 r.2)
    (SimRun.conseq h le_rfl ?_) ?_
  · rintro t r c ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ _
    rw [fu.stk] at h3
    exact ⟨⟨rpc 33 h1 rfl (by decide), h2 .x2 (by decide), h3, h4, h5⟩, h6⟩
  · rintro t r ⟨h1, h2, h3, h4, h5⟩
    exact ht_jump HT t h1 gd p top r (fu.next h2 h3 (by decide) (by decide)) hp (sig_keep su (eqOn h3 (by decide))) (dg_keep du (eqOn h3 (by decide)))
      hb (slots_keep lu (eqOn h3 (by decide))) (top_keep au (eqOn h3 (by decide))) h4 h5

/-- Verification after the top sibling. A function of `o`: the kernel must not evaluate `PairedVerify.authTopJoin`. -/
def afterJoin (pk : PublicKey) (p : ParsedSig) (gd : PairedVerify.Item) (o : Option Nat) : OracleComp HashSpec Bool :=
  match o with
  | none => pure false
  | some top =>
    if !padOK gd.pos p then pure false
    else PairedVerify.verifyM PairedVerify.books gd p >>= fun m => PairedVerify.layersM gd.pos p (pkUnpackSum pk) top 3 0 m >>= fun o => pure (final pk o)
/-- Verification after a good digest. -/
def afterDigest (pk : PublicKey) (p : ParsedSig) (gd : PairedVerify.Item) (carry : Nat) : OracleComp HashSpec Bool := afterJoin pk p gd (PairedVerify.authTopJoin p.authTopRem carry)

/-- The received signature. -/
structure Raw (s : MachineState) (p : ParsedSig) : Prop where
  ex : ∃ sig, readBuffer s 80 S_BYTES = sig ∧ decodeSig sig = some p
theorem Raw.keep {s t : MachineState} {p : ParsedSig} (h : Raw s p) {ws : List (Nat × Nat)}
    (hm : MemEqOutside ws s t) (hal : ∀ r ∈ ws, r.1 % 8 = 0 ∧ r.2 % 8 = 0)
    (hlo : ∀ r ∈ ws, 2833 ≤ r.1) : Raw t p := by
  obtain ⟨sig, h1, h2⟩ := h.ex
  exact ⟨sig, (keep_sig hm hal hlo).trans h1, h2⟩

theorem slots_run_of_bgs (BG : BgsVerifySpec) (HT : HtSpec) (PS : PairedPathSpec) (s : MachineState) (hpc : s.pc = PV 30) (gd : PairedVerify.Item) (p : ParsedSig) (top : Nat) (hf : Fr pk s) (hr : Raw s p)
    (hp : Encodable p) (hsig : SigInMem s p) (hgd : DigMem s gd) (hb : top * (PK_R * 2 ^ mBit 3 1) < MERKLE_RADIX)
    (hat : TopSlot s pk top) :
    Sim s (if !padOK gd.pos p then pure false else PairedVerify.verifyM PairedVerify.books gd p >>= fun m => PairedVerify.layersM gd.pos p (pkUnpackSum pk) top 3 0 m >>= fun o => pure (final pk o)) 133512 133512 Done := by
  refine Sim.steps (blk v59 (by decide) s hpc trivial) 1 (by decide) (by decide) (n := 133511) (K := 133511) ?_
  set u := v59.res.toState s
  have fu : Fr pk u := hf.same rfl fun _ => rfl
  have su : SigInMem u p := sig_keep hsig fun _ _ => rfl
  have du : DigMem u gd := dg_keep hgd fun _ _ => rfl
  have au : TopSlot u pk top := top_keep hat fun _ _ => rfl
  obtain ⟨sig, r1, r2⟩ := hr.ex
  have rawu : readBuffer u 80 S_BYTES = sig :=
    (keep_sig (s := s) (t := u) (ranges := []) (fun _ _ => rfl) (by decide) (by decide)).trans r1
  obtain ⟨t, k, c, hk, hc, hst, ⟨h1, h2, h3⟩, ok, sl⟩ :=
    PS u sig p gd.pos rfl rawu r2 (du.leaf 1 (by decide)) (du.leaf 3 (by decide)) su.hi
  refine Sim.steps hst 2443 hk hc (n := 131068) (K := 131068) ?_
  have p1 : (v60.res.toState t).pc = if (t.getReg .x10 == 0#64) then PV 59 else PV 32 := rfl
  refine Sim.steps (blk v60 (by decide) t (rpc 31 h1 rfl (by decide)) trivial) 1 (by decide) (by decide) (n := 131067) (K := 131067) ?_
  have hpad : padOK gd.pos p = true := by
    rw [padOK, (stream_route gd.pos).2]
    exact decide_eq_true p.stream.isLt
  rw [ok, if_neg (by decide)] at p1
  rw [if_neg (by simp [hpad])]
  exact bgs_run_of_bgs BG HT _ p1 gd p top ((fu.next (h2 .x2 (by decide)) h3 (by decide) (by decide)).same rfl fun _ => rfl) hp
    (sig_keep (sig_keep su (eqOn h3 (by decide))) fun _ _ => rfl) (dg_keep (dg_keep du (eqOn h3 (by decide))) fun _ _ => rfl) hb
    (slots_keep sl fun _ _ => rfl) (top_keep (top_keep au (eqOn h3 (by decide))) fun _ _ => rfl)

theorem join_run_of_bgs (BG : BgsVerifySpec) (HT : HtSpec) (PS : PairedPathSpec)
    (s : MachineState) (hpc : s.pc = VF_PC_top) (gd : PairedVerify.Item) (p : ParsedSig) (carry : Nat)
    (hc : carry < PairedVerify.T) (hf : Fr pk s) (hr : Raw s p) (hp : Encodable p)
    (hsig : SigInMem s p) (hgd : DigMem s gd) (h8 : s.getReg .x8 = BitVec.ofNat 64 carry) :
    Sim s (afterDigest pk p gd carry) 133573 133573 Done := by
  obtain ⟨t, k, c, hk, hcy, hst, regs, hm, post⟩ :=
    top_spec s pk _ _ hp.2.2.1 hc hpc hf.ro hf.pk hsig.top h8
  refine Sim.steps hst 61 (by omega) hcy (n := 133512) (K := 133512) ?_
  unfold afterDigest
  cases hd : PairedVerify.authTopJoin p.authTopRem carry with
  | none =>
    rw [hd] at post
    exact (fail_run _ post).mono (by decide) (by decide)
  | some top =>
    rw [hd] at post
    obtain ⟨pc, slot, hb⟩ := post
    exact slots_run_of_bgs BG HT PS t pc gd p top (hf.next (regs .x2 (by decide)) hm (by decide) (by decide))
      (hr.keep hm (by decide) (by decide)) hp (sig_keep hsig (eqOn hm (by decide)))
      (dg_keep hgd (eqOn hm (by decide))) hb slot

def afterDecode (pk : PublicKey) (p : ParsedSig) (d : Option (PairedVerify.Item × Nat)) : OracleComp HashSpec Bool :=
  match d with
  | none => pure false
  | some (gd, carry) => afterDigest pk p gd carry
/-- Verification after the first hash call. -/
def afterHash (pk : PublicKey) (p : ParsedSig) (a : BitVec 256) : OracleComp HashSpec Bool := afterDecode pk p (PairedVerify.read a)

theorem dig_run_of_bgs (BG : BgsVerifySpec) (HT : HtSpec) (PS : PairedPathSpec)
    (s : MachineState) (hpc : s.pc = PV 25) (p : ParsedSig) (a : BitVec 256)
    (hf : Fr pk s) (hh : HoutAt s a) (hr : Raw s p) (hp : Encodable p) (hsig : SigInMem s p) :
    Sim s (afterHash pk p a) 134004 134004 Done := by
  obtain ⟨t, k, c, hk, hcy, hst, regs, hm, post⟩ := digest_spec s a hpc (Mid.Pack.data_slices hf.pool).2.2.1 hh
  refine Sim.steps hst 431 (by omega) hcy (n := 133573) (K := 133573) ?_
  unfold afterHash
  cases hd : PairedVerify.read a with
  | none =>
    rw [hd] at post
    exact (fail_run _ post).mono (by decide) (by decide)
  | some q =>
    obtain ⟨gd, carry⟩ := q
    rw [hd] at post
    obtain ⟨pc, dg, hc, h8⟩ := post
    exact join_run_of_bgs BG HT PS t pc gd p carry hc (hf.next (regs .x2 (by decide)) hm (by decide) (by decide))
      (hr.keep hm (by decide) (by decide)) hp (sig_keep hsig (eqOn hm (by decide))) dg h8

/-- The message hash. -/
theorem hash_run_of_bgs (BG : BgsVerifySpec) (HT : HtSpec) (PS : PairedPathSpec) (s : MachineState) (hpc : s.pc = PV 2) (p : ParsedSig) (msg : Message) (hf : Fr pk s) (hmsg : MsgInMem s msg)
    (hraw : Raw s p) (hp : Encodable p) (hsig : SigInMem s p) :
    Sim s (hQuery (wireHMsg (widen p.r) msg) >>= afterHash pk p) 134027 134026 Done := by
  refine Sim.steps (blk v2 (by decide) s hpc trivial) 22 (by decide) (by decide) (n := 134005) (K := 134004) ?_
  have hw : MemEqOutside [(0x1000, 0x1040)] s (v2.res.toState s) := writes s _ (by decide)
  set u := v2.res.toState s with hu
  have hq : hashInput u = wireHMsg (widen p.r) msg := by
    refine hashInput_eq_mkQuery u 0x1000#64 1 le_rfl _ rfl rfl (by decide) (by decide) fun j hj => ?_
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [rfl, hsig.r0.trans (widen_lo _).symm, hsig.r1.trans (widen_hi _).symm, hmsg 0 (by decide), hmsg 1 (by decide), hmsg 2 (by decide), hmsg 3 (by decide), rfl]
  have hh := SimRun.of_hash (ecall_at 24 rfl u rfl) rfl
    (hashArgumentsValid_of u 0x1000#64 0x1040#64 1 rfl rfl rfl le_rfl (by decide) (by decide) (by decide) (by decide)) hq
  refine Sim.bind (n := 1) (K := 0) (n' := 134004) (K' := 134004) (P := fun t a => t = writeHash u a) (SimRun.conseq hh le_rfl ?_) ?_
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
    refine dig_run_of_bgs BG HT PS _ rfl p a (hf.next (hg .x2) hm (by decide) (by decide)) (fun i hi => ?_) (hraw.keep hm (by decide) (by decide)) hp (sig_keep hsig (eqOn hm (by decide)))
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
    exacts [w0, w1, w2, w3]

theorem parsed_eq (msg : Message) (p : ParsedSig) : PairedVerify.verifyParsedM pk msg p = hQuery (wireHMsg (widen p.r) msg) >>= afterHash pk p := by
  -- Abstract each input before unfolding the match that consumes it.
  unfold PairedVerify.verifyParsedM
  generalize hQuery (wireHMsg (widen p.r) msg) = query
  unfold afterHash
  generalize PairedVerify.read = digest
  unfold afterDecode afterDigest
  generalize PairedVerify.authTopJoin = join
  -- Keep the join abstract during the conversion, even after proof reduction.
  as_aux_lemma =>
    unfold afterJoin
    generalize padOK = pad, PairedVerify.verifyM PairedVerify.books = fts, PairedVerify.layersM = layers, pkUnpackSum pk = pkSum
    as_aux_lemma => rfl

/-- The whole program. -/
theorem all_run_of_bgs (BG : BgsVerifySpec) (HT : HtSpec) (PS : PairedPathSpec) (msg : Message) (sig : Sig) : Sim (initialState vfSub .verify (msg, pk, sig)) (PairedVerify.verifyIdeal pk msg sig) 254250 254249 Done := by
  obtain ⟨s, st, pc, ra, sp, hpk, hmsg, hsig, ro, pool, zero⟩ := verify_start_init msg pk sig
  refine Sim.steps st 103225 (by decide) le_rfl (n := 151025) (K := 151024) ?_
  rw [pool_shared] at pool
  have hf : Fr pk s := ⟨sp, ro, hpk, pool⟩
  obtain ⟨t, k, c, hk, hc, hst, g2, g3, g4⟩ := unpack_spec s sig pc ro hsig
  refine Sim.steps hst 16997 hk hc (n := 134028) (K := 134027) ?_
  rw [PairedVerify.verifyIdeal_eq]
  cases hd : decodeSig sig with
  | none =>
    rw [hd] at g4
    exact (fail_run _ g4).mono (by decide) (by decide)
  | some p =>
    rw [hd] at g4
    obtain ⟨g1, ok, ds, hs, raw⟩ := g4
    have p1 : (v1.res.toState t).pc = if (t.getReg .x10 == 0#64) then PV 59 else PV 2 := rfl
    refine Sim.steps (blk v1 (by decide) t (rpc 1 g1 ra (by decide)) trivial) 1 (by decide) (by decide) (n := 134027) (K := 134026) ?_
    rw [ok, if_neg (by decide)] at p1
    simp only
    rw [parsed_eq]
    have hr : Raw s p := ⟨sig, hsig, hd⟩
    have ctr (l : Nat) (hl : l < 4) : t.getMem (BitVec.ofNat 64 (0x1070 + 8*l)) = 0 := by
      have ha := bv_ofNat_toNat_of_lt (n := 0x1070 + 8*l) (by omega)
      rw [g3 _ (by
        intro r hr
        simp at hr
        rw [ha]
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega)]
      exact zero _ (by omega) (by omega)
    exact hash_run_of_bgs BG HT PS _ p1 p msg ((hf.next (g2 .x2 (by decide)) g3 (by decide) (by decide)).same rfl fun _ => rfl)
      (msg_keep (s := s) hmsg (eqOn g3 (by decide)))
      ((hr.keep g3 (by decide) (by decide)).keep (ws := []) (fun _ _ => rfl) (by decide) (by decide))
      (Bind2.encode_decode hd).1 (sig_keep (sigInMem_of_raw hd hs raw ctr) fun _ _ => rfl)

end ShrincsGolfCandidate.S2769.Machine.Survive.VerifyTopP

namespace ShrincsGolfCandidate.S2769.Machine.Survive

open ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds

set_option maxRecDepth 8000

/-- The non-HASH cycle allowance includes the final exit. -/
abbrev VF_OWN : Nat := 254250
theorem vf_sum : ORACLE_QUERY_RISCV_CYCLES * 2258 + VF_OWN ≤ 550600 := by decide

theorem verify_sim_of_bgs (BG : VerifyTopP.BgsVerifySpec) (HT : VerifyTopP.HtSpec) (PS : VerifyTopP.PairedPathSpec) (msg : Message) (pk : PublicKey) (sig : Sig) : ExecSim
    (fun e ok blks _ => e.exit = (if ok then .success else .failure) ∧ e.compressions = blks ∧ e.cycles ≤ ORACLE_QUERY_RISCV_CYCLES * blks + VF_OWN)
    (Riscv.execute verifyImage CYCLE_LIMIT (initialState vfSub .verify (msg, pk, sig))) (PairedVerify.verifyIdeal pk msg sig) :=
  (VerifyTopP.all_run_of_bgs (pk := pk) BG HT PS msg sig).halt (by decide) fun t ok c ⟨⟨h1, h2, h3⟩, h4⟩ _ => by
    refine ⟨h1, h2, ?_, rfl, ?_⟩
    · cases ok <;> simp [h3]
    · simp only [VF_OWN]; omega

end ShrincsGolfCandidate.S2769.Machine.Survive

namespace ShrincsGolfCandidate.S2769.Machine.Survive

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Top
open ShrincsGolfCandidate.S2769.Red (Sizes69)
open ShrincsGolfCandidate.S2795.Scheme (hQuery compBlocks)
open ShrincsGolfCandidate.S2795.Transfer (calls)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

variable {image : Program → Image}

theorem verify_initial_eq (hv : image .verify = verifyImage) (msg : Message) (pk : PublicKey) (sig : Sig) :
    initialState (sub69 layout69 image) .verify (msg, pk, sig) = initialState vfSub .verify (msg, pk, sig) := by
  have e : ∀ i : Image, i = verifyImage → initialState (sub69 layout69 fun _ => i) .verify (msg, pk, sig) = initialState vfSub .verify (msg, pk, sig) := by
    rintro i rfl; rfl
  exact e _ hv

/-- The run, for every hash. -/
theorem verify_eval (BG : VerifyTopP.BgsVerifySpec) (HT : VerifyTopP.HtSpec) (PS : VerifyTopP.PairedPathSpec) (hv : image .verify = verifyImage) (h : Hash) (msg : Message) (pk : PublicKey) (sig : Sig) :
    let r := evalWithAnswerFn h ((sub69 layout69 image).run .verify (msg, pk, sig))
    r.output = evalWithAnswerFn h ((fun ok => if ok then some () else none) <$> PairedVerify.verifyIdeal pk msg sig) ∧
      r.compressions = compBlocks h ((fun ok : Bool => if ok then some () else none) <$> PairedVerify.verifyIdeal pk msg sig) ∧
      calls h ((sub69 layout69 image).run .verify (msg, pk, sig)) = calls h ((fun ok : Bool => if ok then some () else none) <$> PairedVerify.verifyIdeal pk msg sig) ∧
      r.cycles ≤ 550600 := by
  have ho := eval_run_output (sub69 layout69 image) .verify (msg, pk, sig) h
  have hb := eval_run_compressions (sub69 layout69 image) .verify (msg, pk, sig) h
  have hy := eval_run_cycles (sub69 layout69 image) .verify (msg, pk, sig) h
  have hc := hashCalls_run (sub69 layout69 image) .verify (msg, pk, sig) h
  rw [verify_initial_eq hv, show (sub69 layout69 image).image .verify = verifyImage from hv] at ho hb hy hc
  obtain ⟨h1, h2, h3⟩ := (verify_sim_of_bgs BG HT PS msg pk sig).eval h
  have hk := PairedVerify.compBlocks_verifyIdeal_le h pk msg sig
  have hs := vf_sum
  refine ⟨ho.trans ?_, (hb.trans h2).trans (compBlocks_map h _ _).symm, (hc.trans ((verify_sim_of_bgs BG HT PS msg pk sig).hashCalls_eq h)).trans (hashCalls_map h _ _).symm, ?_⟩
  · rw [evalWithAnswerFn_map]
    cases hx : evalWithAnswerFn h (PairedVerify.verifyIdeal pk msg sig) <;> rw [hx] at h1
    · exact if_neg fun hx => by cases h1.symm.trans hx
    · exact if_pos h1
  · rw [hy]; simp only [ORACLE_QUERY_RISCV_CYCLES] at h3 hs; exact h3.trans (by omega)


def pairedVerifier (input : Input Sizes69 .verify) :=
  (fun ok : Bool => if ok then some () else none) <$>
    PairedVerify.verifyIdeal input.2.1 input.1 input.2.2

def PairedVerifierOk (image : Program → Image) : Prop :=
  ∀ (h : Hash) (input : Input Sizes69 .verify),
    let r := evalWithAnswerFn h ((sub69 layout69 image).run .verify input)
    r.output = evalWithAnswerFn h (pairedVerifier input) ∧ r.compressions = compBlocks h (pairedVerifier input) ∧
      calls h ((sub69 layout69 image).run .verify input) = calls h (pairedVerifier input) ∧ r.cycles < CYCLE_LIMIT

/-- Output, compressions, calls and termination. -/
theorem verify_ok_of (BG : VerifyTopP.BgsVerifySpec) (HT : VerifyTopP.HtSpec) (PS : VerifyTopP.PairedPathSpec) (hv : image .verify = verifyImage) (h : Hash) (input : Input Sizes69 .verify) :
    let r := evalWithAnswerFn h ((sub69 layout69 image).run .verify input)
    r.output = evalWithAnswerFn h (pairedVerifier input) ∧ r.compressions = compBlocks h (pairedVerifier input) ∧
      calls h ((sub69 layout69 image).run .verify input) = calls h (pairedVerifier input) ∧ r.cycles < CYCLE_LIMIT := by
  obtain ⟨msg, pk, sig⟩ := input
  obtain ⟨h1, h2, h3, h4⟩ := verify_eval BG HT PS hv h msg pk sig
  exact ⟨h1, h2, h3, lt_of_le_of_lt h4 (by decide)⟩

theorem progOkP_of (BG : VerifyTopP.BgsVerifySpec) (HT : VerifyTopP.HtSpec) (PS : VerifyTopP.PairedPathSpec)
    (hv : image .verify = verifyImage) : PairedVerifierOk image :=
  verify_ok_of BG HT PS hv

theorem verify_cycles_of (BG : VerifyTopP.BgsVerifySpec) (HT : VerifyTopP.HtSpec) (PS : VerifyTopP.PairedPathSpec) (hv : image .verify = verifyImage) : (sub69 layout69 image).VerificationCycles 550600 :=
  fun h (msg, pk, sig) => (verify_eval BG HT PS hv h msg pk sig).2.2.2

/-- The direct run also has the ideal compression bound, including on malformed inputs. -/
theorem verify_compressions_of (BG : VerifyTopP.BgsVerifySpec) (HT : VerifyTopP.HtSpec) (PS : VerifyTopP.PairedPathSpec) (hv : image .verify = verifyImage)
    (h : Hash) (input : Input Sizes69 .verify) :
    (evalWithAnswerFn h ((sub69 layout69 image).run .verify input)).compressions ≤ 2258 := by
  obtain ⟨msg, pk, sig⟩ := input
  exact (verify_eval BG HT PS hv h msg pk sig).2.1.trans_le
    ((compBlocks_map h (fun ok : Bool => if ok then some () else none)
      (PairedVerify.verifyIdeal pk msg sig)).trans_le (PairedVerify.compBlocks_verifyIdeal_le h pk msg sig))

end ShrincsGolfCandidate.S2769.Machine.Survive
