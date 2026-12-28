-- Wave 3B-2b paired 2,753-byte VerifyTopCore (49-word entry, 104,193-cycle BootPackVf startup, VF_OWN = 252,593, total = 546,133 <= 550,600).
import ShrincsGolfCandidate.Match.BudCount
import ShrincsGolfCandidate.Match.ProgramSearchDefs
import ShrincsGolfCandidate.Match.Machine.VerifyTopRun
import ShrincsGolfCandidate.Match.Machine.Unpack
import ShrincsGolfCandidate.Match.Machine.PathSlots
import ShrincsGolfCandidate.Match.Machine.Slot
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2769.Machine.Survive.VerifyTopP
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
set_option maxRecDepth 8000

abbrev PairedPathSpec : Prop := PathSpec

def BgsVerifySpec : Prop :=
  ∀ (s : MachineState) (_hpc : s.pc = VF_PC_bgs_verify) (gd : PairedVerify.Item) (p : ParsedSig) (_hro : RodataAt s) (_pool : Extra s) (_hsig : SigInMem s p)
    (_hgd : DigMem s gd) (_hsl : SlotsInMem s gd.pos p) (_hp : Encodable p) (_hsp : StackOK s 144) (_hhi : (s.getReg .x2).toNat ≤ Mid.bookBase),
    SimRun verifyImage s (PairedVerify.verifyM PairedVerify.books gd p) 23875 (fun t r c =>
      Ret s t allClob [(0x1000, 0x1060), (0x1240, 0x1260), stk s 144] ∧ NodeRegs t .x10 .x11 .x12 r.1 ∧ NodeRegs t .x13 .x14 .x15 r.2 ∧
      c.cycles ≤ ORACLE_QUERY_RISCV_CYCLES * c.blocks + 23875)

variable {pk : PublicKey}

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

theorem bgs_run_of_bgs (BG : BgsVerifySpec) (HT : HtSpec) (s : MachineState) (hpc : s.pc = PV 24) (gd : PairedVerify.Item) (p : ParsedSig) (top : Nat) (hf : Fr pk s)
    (hp : Encodable p) (hsig : SigInMem s p) (hgd : DigMem s gd) (hb : top * (PK_R * 2 ^ mBit 3 1) < MERKLE_RADIX) (hsl : SlotsInMem s gd.pos p) (hat : TopSlot s pk top) :
    Sim s (PairedVerify.verifyM PairedVerify.books gd p >>= fun m => PairedVerify.layersM gd.pos p (pkUnpackSum pk) top 3 0 m >>= fun o => pure (final pk o)) 122826 122826 Done := by
  refine Sim.steps (blk v61 (by decide) s hpc trivial) 1 (by decide) (by decide) (n := 122825) (K := 122825) ?_
  set u := v61.res.toState s
  have fu : Fr pk u := hf.same rfl fun _ => rfl
  have su : SigInMem u p := sig_keep hsig fun _ _ => rfl
  have du : DigMem u gd := dg_keep hgd fun _ _ => rfl
  have lu : SlotsInMem u gd.pos p := slots_keep hsl fun _ _ => rfl
  have au : TopSlot u pk top := top_keep hat fun _ _ => rfl
  have h := BG u rfl gd p fu.ro fu.pool su du lu hp (fu.ok (by decide)) fu.hi
  refine Sim.bind (n := 23875) (K := 23875) (n' := 98950) (K' := 98950)
    (P := fun t r => t.pc = PV 25 ∧ t.getReg .x2 = u.getReg .x2 ∧ MemEqOutside [(0x1000, 0x1060), (0x1240, 0x1260), (STACK_TOP - 144, STACK_TOP)] u t ∧
      NodeRegs t .x10 .x11 .x12 r.1 ∧ NodeRegs t .x13 .x14 .x15 r.2)
    (SimRun.conseq h le_rfl ?_) ?_
  · rintro t r c ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ _
    rw [fu.stk] at h3
    exact ⟨⟨rpc 25 h1 rfl (by decide), h2 .x2 (by decide), h3, h4, h5⟩, h6⟩
  · rintro t r ⟨h1, h2, h3, h4, h5⟩
    exact ht_jump HT t h1 gd p top r (fu.next h2 h3 (by decide) (by decide)) hp (sig_keep su (eqOn h3 (by decide))) (dg_keep du (eqOn h3 (by decide)))
      hb (slots_keep lu (eqOn h3 (by decide))) (top_keep au (eqOn h3 (by decide))) h4 h5

def afterJoin (pk : PublicKey) (p : ParsedSig) (gd : PairedVerify.Item) (o : Option Nat) : OracleComp HashSpec Bool :=
  match o with
  | none => pure false
  | some top =>
    if !padOK gd.pos p then pure false
    else PairedVerify.verifyM PairedVerify.books gd p >>= fun m => PairedVerify.layersM gd.pos p (pkUnpackSum pk) top 3 0 m >>= fun o => pure (final pk o)
def afterDigest (pk : PublicKey) (p : ParsedSig) (gd : PairedVerify.Item) (carry : Nat) : OracleComp HashSpec Bool :=
  afterJoin pk p gd (PairedVerify.authTopJoin p.authTopRem carry)

structure Raw (s : MachineState) (p : ParsedSig) : Prop where
  ex : ∃ sig, readBuffer s 80 2753 = sig ∧ decodeSig sig = some p
theorem Raw.keep {s t : MachineState} {p : ParsedSig} (h : Raw s p) {ws : List (Nat × Nat)}
    (hm : MemEqOutside ws s t) (hal : ∀ r ∈ ws, r.1 % 8 = 0 ∧ r.2 % 8 = 0)
    (hlo : ∀ r ∈ ws, 2834 ≤ r.1) : Raw t p := by
  obtain ⟨sig, h1, h2⟩ := h.ex
  exact ⟨sig, (keep_sig hm hal hlo).trans h1, h2⟩

theorem slots_run_of_bgs (BG : BgsVerifySpec) (HT : HtSpec) (PS : PairedPathSpec) (s : MachineState) (hpc : s.pc = PV 23) (gd : PairedVerify.Item) (p : ParsedSig) (top : Nat) (hf : Fr pk s) (hr : Raw s p)
    (hp : Encodable p) (hsig : SigInMem s p) (hgd : DigMem s gd) (hb : top * (PK_R * 2 ^ mBit 3 1) < MERKLE_RADIX)
    (hat : TopSlot s pk top) :
    Sim s (if !padOK gd.pos p then pure false else PairedVerify.verifyM PairedVerify.books gd p >>= fun m => PairedVerify.layersM gd.pos p (pkUnpackSum pk) top 3 0 m >>= fun o => pure (final pk o)) 125378 125378 Done := by
  refine Sim.steps (blk v59 (by decide) s hpc trivial) 1 (by decide) (by decide) (n := 125377) (K := 125377) ?_
  set u := v59.res.toState s
  have fu : Fr pk u := hf.same rfl fun _ => rfl
  have su : SigInMem u p := sig_keep hsig fun _ _ => rfl
  have du : DigMem u gd := dg_keep hgd fun _ _ => rfl
  have au : TopSlot u pk top := top_keep hat fun _ _ => rfl
  obtain ⟨sig, r1, r2⟩ := hr.ex
  have rawu : readBuffer u 80 2753 = sig :=
    (keep_sig (s := s) (t := u) (ranges := []) (fun _ _ => rfl) (by decide) (by decide)).trans r1
  obtain ⟨t, k, c, hk, hc, hst, ⟨h1, h2, h3⟩, _, sl⟩ :=
    PS u sig p gd.pos rfl rawu r2 (du.leaf 1 (by decide)) (du.leaf 3 (by decide)) su.hi fu.path
  refine (Sim.steps hst 2551 hk hc (n := 122826) (K := 122826) ?_).mono (by decide) (by decide)
  have hpad : padOK gd.pos p = true := by
    rw [padOK, (stream_route gd.pos).2]
    exact decide_eq_true p.stream.isLt
  rw [if_neg (by simp [hpad])]
  exact bgs_run_of_bgs BG HT _ (rpc 24 h1 rfl (by decide)) gd p top ((fu.next (h2 .x2 (by decide)) h3 (by decide) (by decide)).same rfl fun _ => rfl) hp
    (sig_keep su (eqOn h3 (by decide))) (dg_keep du (eqOn h3 (by decide))) hb
    sl (top_keep au (eqOn h3 (by decide)))

theorem join_run_of_bgs (BG : BgsVerifySpec) (HT : HtSpec) (PS : PairedPathSpec)
    (s : MachineState) (hpc : s.pc = VF_PC_top) (gd : PairedVerify.Item) (p : ParsedSig) (carry : Nat)
    (hc : carry < PairedVerify.T) (hf : Fr pk s) (hr : Raw s p) (hp : Encodable p)
    (hsig : SigInMem s p) (hgd : DigMem s gd) (h8 : s.getReg .x8 = BitVec.ofNat 64 carry) :
    Sim s (afterDigest pk p gd carry) 125442 125442 Done := by
  obtain ⟨t, k, c, hk, hcy, hst, regs, hm, post⟩ :=
    top_spec s pk _ _ hp.2.2.1 hc hpc hf.ro hf.pk hsig.top h8
  refine Sim.steps hst 64 (by omega) hcy (n := 125378) (K := 125378) ?_
  unfold afterDigest
  cases hd : PairedVerify.authTopJoin p.authTopRem carry with
  | none =>
    rw [hd] at post
    exact (fail_run _ post).mono (by decide) (by decide)
  | some top =>
    rw [hd] at post
    obtain ⟨pc, slot, _, hb⟩ := post
    exact slots_run_of_bgs BG HT PS t pc gd p top (hf.next (regs .x2 (by decide)) hm (by decide) (by decide))
      (hr.keep hm (by decide) (by decide)) hp (sig_keep hsig (eqOn hm (by decide)))
      (dg_keep hgd (eqOn hm (by decide))) hb slot

def afterDecode (pk : PublicKey) (p : ParsedSig) (d : Option (PairedVerify.Item × Nat)) : OracleComp HashSpec Bool :=
  match d with
  | none => pure false
  | some (gd, carry) => afterDigest pk p gd carry
def afterHash (pk : PublicKey) (p : ParsedSig) (a : BitVec 256) : OracleComp HashSpec Bool :=
  afterDecode pk p (PairedVerify.read a)

theorem dig_run_of_bgs (BG : BgsVerifySpec) (HT : HtSpec) (PS : PairedPathSpec)
    (s : MachineState) (hpc : s.pc = PV 19) (p : ParsedSig) (a : BitVec 256)
    (h12 : s.getReg .x12 = 0x1040#64) (hf : Fr pk s) (hh : HoutAt s a) (hr : Raw s p) (hp : Encodable p) (hsig : SigInMem s p) :
    Sim s (afterHash pk p a) 125859 125859 Done := by
  obtain ⟨t, k, c, hk, hcy, hst, regs, hm, post⟩ := digest_spec s a hpc h12 (Mid.Pack.data_slices hf.pool).2.2.1 hh
  refine Sim.steps hst 417 (by omega) hcy (n := 125442) (K := 125442) ?_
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

theorem hash_run_of_bgs (BG : BgsVerifySpec) (HT : HtSpec) (PS : PairedPathSpec) (s : MachineState) (hpc : s.pc = PV 1) (p : ParsedSig) (msg : Message) (hf : Fr pk s) (hmsg : MsgInMem s msg)
    (hraw : Raw s p) (hp : Encodable p) (hsig : SigInMem s p) :
    Sim s (hQuery (wireHMsg (widen p.r) msg) >>= afterHash pk p) 125883 125882 Done := by
  refine Sim.steps (follow_run v2 (CodeAt.sub codeAt_entryWords 1 17 (by decide)) ⟨hashAt,trivial⟩ s hpc trivial) 23 (by decide) (by decide) (n := 125860) (K := 125859) ?_
  have hw : MemEqOutside [(0x1000, 0x1040)] s (v2.res.toState s) := writes s _ (by decide)
  set u := v2.res.toState s with hu
  have hq : hashInput u = wireHMsg (widen p.r) msg := by
    refine hashInput_eq_mkQuery u 0x1000#64 1 le_rfl _ rfl rfl (by decide) (by decide) fun j hj => ?_
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [rfl, hsig.r0.trans (widen_lo _).symm, hsig.r1.trans (widen_hi _).symm, hmsg 0 (by decide), hmsg 1 (by decide), hmsg 2 (by decide), hmsg 3 (by decide), rfl]
  have hh := SimRun.of_hash (ecall_at 18 rfl u rfl) rfl
    (hashArgumentsValid_of u 0x1000#64 0x1040#64 1 rfl rfl rfl le_rfl (by decide) (by decide) (by decide) (by decide)) hq
  refine Sim.bind (n := 1) (K := 0) (n' := 125859) (K' := 125859) (P := fun t a => t = writeHash u a) (SimRun.conseq hh le_rfl ?_) ?_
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
    refine dig_run_of_bgs BG HT PS _ rfl p a ((hg .x12).trans h12) (hf.next (hg .x2) hm (by decide) (by decide)) (fun i hi => ?_) (hraw.keep hm (by decide) (by decide)) hp (sig_keep hsig (eqOn hm (by decide)))
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
    exacts [w0, w1, w2, w3]

theorem parsed_eq (msg : Message) (p : ParsedSig) : PairedVerify.verifyParsedM pk msg p = hQuery (wireHMsg (widen p.r) msg) >>= afterHash pk p := by
  unfold PairedVerify.verifyParsedM
  generalize hQuery (wireHMsg (widen p.r) msg) = query
  unfold afterHash
  generalize PairedVerify.read = digest
  unfold afterDecode afterDigest
  generalize PairedVerify.authTopJoin = join
  as_aux_lemma =>
    unfold afterJoin
    generalize padOK = pad, PairedVerify.verifyM PairedVerify.books = fts, PairedVerify.layersM = layers, pkUnpackSum pk = pkSum
    as_aux_lemma => rfl

theorem all_run_of_bgs (BG : BgsVerifySpec) (HT : HtSpec) (PS : PairedPathSpec) (msg : Message) (sig : Sig) : Sim (initialState vfSub .verify (msg, pk, sig)) (PairedVerify.verifyIdeal pk msg sig) 255876 255875 Done := by
  obtain ⟨s, st, pc, ra, sp, hpk, hmsg, hsig, ro, pool, hpath, tab, zero⟩ := verify_startup msg pk sig
  refine Sim.steps st 111185 (by decide) (by decide) (n := 144691) (K := 144690) ?_
  rw [pool_shared] at pool
  have hf : Fr pk s := ⟨sp, ro, hpk, pool, hpath⟩
  obtain ⟨t, k, c, hk, hc, hst, g2, g3, g4⟩ := unpack_spec s sig pc ro tab hsig
  refine Sim.steps hst 18708 hk hc (n := 125983) (K := 125982) ?_
  rw [PairedVerify.verifyIdeal_eq]
  cases hd : decodeSig sig with
  | none =>
    rw [hd] at g4
    exact (fail_run _ g4).mono (by decide) (by decide)
  | some p =>
    rw [hd] at g4
    obtain ⟨g1, ds, hs, raw⟩ := g4
    have p1 : t.pc = PV 1 := rpc 1 g1 ra (by decide)
    simp only
    rw [parsed_eq]
    have hr : Raw s p := ⟨sig, hsig, hd⟩
    have ctr (l : Nat) (hl : l < 4) : t.getMem (BitVec.ofNat 64 (0x1070 + 8*l)) = 0 := by
      have ha := bv_ofNat_toNat_of_lt (n := 0x1070 + 8*l) (by omega)
      rw [g3 _ (by
        intro r hr
        simp at hr
        rw [ha]
        rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega)]
      exact zero _ (by omega) (by omega) (by omega)
    exact (hash_run_of_bgs BG HT PS t p1 p msg (hf.next (g2 .x2 (by decide)) g3 (by decide) (by decide))
      (msg_keep (s := s) hmsg (eqOn g3 (by decide)))
      (hr.keep g3 (by decide) (by decide))
      (Bind2.encode_decode hd).1 (sig_keep (sigInMem_of_raw hd hs raw ctr) fun _ _ => rfl)).mono (by decide) (by decide)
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
abbrev VF_OWN : Nat := 255876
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
theorem verify_compressions_of (BG : VerifyTopP.BgsVerifySpec) (HT : VerifyTopP.HtSpec) (PS : VerifyTopP.PairedPathSpec) (hv : image .verify = verifyImage)
    (h : Hash) (input : Input Sizes69 .verify) :
    (evalWithAnswerFn h ((sub69 layout69 image).run .verify input)).compressions ≤ 2258 := by
  obtain ⟨msg, pk, sig⟩ := input
  exact (verify_eval BG HT PS hv h msg pk sig).2.1.trans_le
    ((compBlocks_map h (fun ok : Bool => if ok then some () else none)
      (PairedVerify.verifyIdeal pk msg sig)).trans_le (PairedVerify.compBlocks_verifyIdeal_le h pk msg sig))
end ShrincsGolfCandidate.S2769.Machine.Survive
