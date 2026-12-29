import ShrincsGolfCandidate.Match.Machine.VerifyTopBase
import ShrincsGolfCandidate.Match.Bind2Codec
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
def Done (t:MachineState) (ok:Bool):Prop :=
  fetch verifyImage t = some (.base .ECALL) ∧ t.getReg .x5 = 1#64 ∧ t.getReg .x10 = if ok then 0#64 else 1#64
theorem ecall_at (k:Nat) (h:front[k]? = some 0x00000073#32) (t:MachineState) (hpc:t.pc = PV k) :
    fetch verifyImage t = some (.base .ECALL):=by
  rw [CodeAt.fetch_at frontAt k _ h t hpc, decode_ecall]
theorem fail_run (s:MachineState) (hpc:s.pc = PV 991):Sim s (pure false) 2 2 Done :=
  Sim.steps (blk v97 (by decide) s hpc trivial) 2 (by decide) (by decide) (Sim.pure ⟨ecall_at 993 rfl _ rfl, rfl, rfl⟩)
theorem beq_two {k pk:PublicKey}:(k == pk) =
    (decide (k.extractLsb' 0 64 = pk.extractLsb' 0 64) && decide (k.extractLsb' 64 64 = pk.extractLsb' 64 64)):=by
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases h:i < 64
    · have:=congrArg (fun x => x.getLsbD i) h1
      simpa [hi, h] using this
    · have:=congrArg (fun x => x.getLsbD (i - 64)) h2
      simpa [hi, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega] using this
def KeyAt (s:MachineState) (k:PublicKey):Prop:=s.getMem 0x1040#64 = k.extractLsb' 0 64 ∧ s.getMem 0x1048#64 = k.extractLsb' 64 64
theorem cmp_run (s:MachineState) (hpc:s.pc = PV 984) (bs:VfBases s) (raw:PublicKey) (pk:PublicKey) (hh:KeyAt s raw) (hk:PkInMem s pk) :
    Sim s (pure (raw == pk)) 11 11 Done:=by
  have e0:s.getMem 4160#64 = raw.extractLsb' 0 64:=hh.1
  have e1:s.getMem 4168#64 = raw.extractLsb' 64 64:=hh.2
  have p1:(v86.res.toState s).pc = if (s.getMem 4160#64 != s.getMem 32#64) then PV 991 else PV 987:=by
    change (if (s.getMem (s.getReg .x3 + 64#64) != s.getMem 32#64) then PV 991 else PV 987) = _
    rw [bs.1]; rfl
  rw [e0, hk.1] at p1
  rw [beq_two]
  refine Sim.steps (blk v86 (by decide) s hpc (by simp only [Result.obligs,v86.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,bs.1] <;> decide)) 5 (by decide) (by decide) (n:=6) (K:=6) ?_
  by_cases h0:raw.extractLsb' 0 64 = pk.extractLsb' 0 64
  · rw [if_neg (by simp [h0])] at p1
    set u:=v91.res.toState (v86.res.toState s) with hu
    have d10:u.getReg .x10 = s.getMem 4168#64 - s.getMem 40#64:=by
      change s.getMem (s.getReg .x3 + 72#64) - s.getMem 40#64 = _
      rw [bs.1]; rfl
    have p2:u.pc = if (u.getReg .x10 == 0#64) then PV 992 else PV 991:=rfl
    rw [d10, e1, hk.2] at p2
    refine Sim.steps (blk v91 (by decide) _ p1 (by change accessValid (s.getReg .x3 + 72#64) 8 = true; rw [bs.1]; decide)) 4 (by decide) (by decide) (n:=2) (K:=2) ?_
    by_cases h1:raw.extractLsb' 64 64 = pk.extractLsb' 64 64
    · rw [if_pos (by simp [h1])] at p2
      refine (Sim.steps (blk v94 (by decide) _ p2 trivial) 1 (by decide) (by decide) (Sim.pure ⟨ecall_at 993 rfl _ rfl, rfl, ?_⟩)).mono (by decide) (by decide)
      rw [decide_eq_true h0, decide_eq_true h1]
      change u.getReg .x10 = _
      rw [d10, e1, hk.2, h1, BitVec.sub_self]; rfl
    · have hne:(raw.extractLsb' 64 64 - pk.extractLsb' 64 64 == 0#64) = false:=by
        simp only [beq_eq_false_iff_ne, ne_eq]
        intro h; apply h1; have:=congrArg (· + pk.extractLsb' 64 64) h; simpa [BitVec.sub_add_cancel] using this
      rw [hne, if_neg (by decide)] at p2
      rw [decide_eq_false h1, Bool.and_false]
      exact (fail_run _ p2).mono (by decide) (by decide)
  · rw [if_pos (by simp [h0])] at p1
    rw [decide_eq_false h0, Bool.false_and]
    exact (fail_run _ p1).mono (by decide) (by decide)
theorem rpc {t u:MachineState} (k:Nat) (h:t.pc = u.getReg .x1 &&& ~~~1#64) (hx:u.getReg .x1 = PV k) (d:PV k &&& ~~~1#64 = PV k):t.pc = PV k:=by
  rw [h, hx, d]
structure Fr (pk:PublicKey) (s:MachineState):Prop where
  x2:s.getReg .x2 = BitVec.ofNat 64 STACK_TOP
  ro:VfRodataAt s
  pk:PkInMem s pk
  pool:Extra s
  path:DataAt pathDisk 0xf90 s
variable {pk:PublicKey}
theorem Fr.next {s t:MachineState} (h:Fr pk s) (h2:t.getReg .x2 = s.getReg .x2) {ws:List (Nat × Nat)} (hm:MemEqOutside ws s t)
    (d:disj staticR ws = true) (d':disj ioR ws = true):Fr pk t :=
  ⟨h2.trans h.x2, ro_keep h.ro (ro_part (eqOn hm d)), pk_keep h.pk (eqOn hm d'), extra_keep h.pool (eqOn hm d), path_keep h.path (eqOn hm d')⟩
theorem Fr.same {s t:MachineState} (h:Fr pk s) (h2:t.getReg .x2 = s.getReg .x2) (hm : ∀ a, t.getMem a = s.getMem a):Fr pk t :=
  h.next h2 (ws:=[]) (fun a _ => hm a) rfl rfl
theorem Fr.stk {s:MachineState} (h:Fr pk s) (n:Nat):stk s n = (STACK_TOP - n, STACK_TOP):=by
  unfold S2795.Machine.Specs.stk; rw [h.x2]; rfl
theorem Fr.ok {s:MachineState} (h:Fr pk s) {n:Nat} (hn:n ≤ 1024):StackOK s n:=by
  unfold StackOK; rw [h.x2, bv_ofNat_toNat_of_lt (by decide)]
  refine ⟨by decide, ?_, by decide⟩
  unfold STACK_TOP; omega
theorem Fr.hi {s:MachineState} (h:Fr pk s):(s.getReg .x2).toNat ≤ Mid.bookBase:=by rw [h.x2]; decide
def final (pk:PublicKey) (o:Option PublicKey):Bool:=match o with | none => false | some k => k == pk
def Handoff (gd:PairedVerify.Item) (s0 s:MachineState) (m:Node × Node):Prop :=
  let sp:=BitVec.ofNat 64 ((s0.getReg .x2).toNat - 160)
  s.pc = VF_PC_ht_verify ∧
  s.getReg .x2 = sp ∧
  s.getMem sp = s0.getMem sp ∧
  RegsPreserved (.x2 :: allClob) s0 s ∧
  MemEqOutside [(0x1000, 0x1060), stk s0 160] s0 s ∧
  NodeRegs s .x12 .x13 .x14 m.1 ∧
  NodeRegs s .x15 .x16 .x17 m.2 ∧ s.getReg .x5 = 0x30a0#64 + BitVec.ofNat 64 (gd.pos.uLog - 1) <<< 5
def HtSpec:Prop :=
  ∀ (s0 s:MachineState) (gd:PairedVerify.Item) (p:ParsedSig) (pk:PublicKey) (authTop:Nat) (msg:Node × Node),
    Handoff gd s0 s msg → VfBases s0 → Encodable p →
    authTop * (PK_R * 2 ^ mBit 3 1) < MERKLE_RADIX → VfRodataAt s0 → Extra s0 → SigInMem s0 p → DigMem s0 gd → SlotsInMem s0 gd.pos p → TopSlot s0 pk authTop →
    StackOK s0 512 → (s0.getReg .x2).toNat ≤ Mid.bookBase →
    SimRun verifyImage s (PairedVerify.layersM gd.pos p (pkUnpackSum pk) authTop 3 0 msg) 98932 (fun t r c =>
      c.cycles ≤ ORACLE_QUERY_RISCV_CYCLES * c.blocks + 98932 ∧
      match r with
      | none => t.pc = VF_PC_vf_fail ∨ t.pc = 0x252c#64
      | some k => (t.pc = 0x1f60#64 ∧ RegsPreserved allClob s0 t ∧ MemEqOutside [(0x1000, 0x1060), (0x1240, 0x1400), (0x1600, 0x1800), (0x3600, 0x4000), stk s0 512] s0 t) ∧
          t.getMem 0x1040#64 = k.extractLsb' 0 64 ∧ t.getMem 0x1048#64 = k.extractLsb' 64 64)
shrincs_block htBad:=symRun {} [0xa51ff06f#32] 0x252c#64 1
theorem bad_run (s:MachineState) (hpc:s.pc = VF_PC_vf_fail ∨ s.pc = 0x252c#64):Sim s (pure false) 3 3 Done:=by
  rcases hpc with h | h
  · exact (fail_run s h).mono (by decide) (by decide)
  · exact Sim.steps (symRun_sound htBad codeAt_suffixReject s h trivial) 1 (by decide) (by decide) (fail_run _ rfl)
end ShrincsGolfCandidate.S2769.Machine.Survive.VerifyTopP
