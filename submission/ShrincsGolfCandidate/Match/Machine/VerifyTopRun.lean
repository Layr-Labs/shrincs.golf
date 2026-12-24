-- Modified 2026-12-18 by Kasimir. Use the paired 2,753-byte wire and matching carry.
-- Modified 2026-12-18 by Kasimir. Dispatch the paired verifier and preserve its static table region.
-- Modified 2026-12-17. Use the 144-word verifier fold from yukonautominer PR 1012 (a058aedc, submission 775fe7aa) at 0x2cdc.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- Modified 2026-12-16 by PiHiker. Verifier packing after Sikloon-btc PR 980 (f26e9c78aa8), on hashsmasher420 PR 979. Repack the reflected decoder and three helpers.
-- Modified 2026-12-16 by PiHiker. Cycle proof adapted from @hashsmasher420, PR #979, 4553fa5f66d0 (Apache-2.0).
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.Machine.VerifyTopBase
import ShrincsGolfCandidate.Match.Bind2Codec
set_option debug.skipKernelTC true

/-!
# The verify program, from its end to its start

Each lemma runs the program from one block to the exit, with the rest of the ideal verifier.
-/

namespace ShrincsGolfCandidate.S2769.Machine.Survive.VerifyTopP

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

/-- The program stands at an exit call with answer `ok`. -/
def Done (t : MachineState) (ok : Bool) : Prop :=
  fetch verifyImage t = some (.base .ECALL) ∧ t.getReg .x5 = 1#64 ∧ t.getReg .x10 = if ok then 0#64 else 1#64

theorem ecall_at (k : Nat) (h : entryWords[k]? = some 0x00000073#32) (t : MachineState) (hpc : t.pc = PV k) (hk : 1 ≤ k := by decide) :
    fetch verifyImage t = some (.base .ECALL) := by
  have hk_lt : k < 62 := by
    have : k < entryWords.length := by
      cases heq : entryWords[k]? with
      | none => rw [heq] at h; cases h
      | some _ => exact (List.getElem?_eq_some_iff.mp heq).1
    have hlen : entryWords.length = 62 := by decide +kernel
    omega
  have hc := codeAt_entry_sub k 1 hk (by omega)
  have h0 : ((entryWords.drop k).take 1)[0]? = some 0x00000073#32 := by
    rw [List.getElem?_take_of_lt (by decide), List.getElem?_drop, Nat.add_zero, h]
  rw [CodeAt.fetch_at hc 0 0x00000073#32 h0 t (by simpa using hpc), decode_ecall]

theorem fail_run (s : MachineState) (hpc : s.pc = PV 59) : Sim s (pure false) 2 2 Done :=
  Sim.steps (blk v97 (by decide) s hpc trivial) 2 (by decide) (by decide) (Sim.pure ⟨ecall_at 61 rfl _ rfl, rfl, rfl⟩)

theorem beq_two {k pk : PublicKey} : (k == pk) =
    (decide (k.extractLsb' 0 64 = pk.extractLsb' 0 64) && decide (k.extractLsb' 64 64 = pk.extractLsb' 64 64)) := by
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases h : i < 64
    · have := congrArg (fun x => x.getLsbD i) h1
      simpa [hi, h] using this
    · have := congrArg (fun x => x.getLsbD (i - 64)) h2
      simpa [hi, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega] using this

/-- The public key that the last hash gives, where the program reads it. -/
def KeyAt (s : MachineState) (k : PublicKey) : Prop := s.getMem 0x1040#64 = k.extractLsb' 0 64 ∧ s.getMem 0x1048#64 = k.extractLsb' 64 64

theorem cmp_run (s : MachineState) (hpc : s.pc = PV 48) (raw : PublicKey) (pk : PublicKey) (hh : KeyAt s raw) (hk : PkInMem s pk) :
    Sim s (pure (raw == pk)) 11 11 Done := by
  have e0 : s.getMem 4160#64 = raw.extractLsb' 0 64 := hh.1
  have e1 : s.getMem 4168#64 = raw.extractLsb' 64 64 := hh.2
  have p1 : (v86.res.toState s).pc = if (s.getMem 4160#64 != s.getMem 32#64) then PV 59 else PV 53 := rfl
  rw [e0, hk.1] at p1
  rw [beq_two]
  refine Sim.steps (blk v86 (by decide) s hpc trivial) 5 (by decide) (by decide) (n := 6) (K := 6) ?_
  by_cases h0 : raw.extractLsb' 0 64 = pk.extractLsb' 0 64
  · rw [if_neg (by simp [h0])] at p1
    have p2 : (v91.res.toState (v86.res.toState s)).pc = if (s.getMem 4168#64 != s.getMem 40#64) then PV 59 else PV 56 := rfl
    rw [e1, hk.2] at p2
    refine Sim.steps (blk v91 (by decide) _ p1 (show accessValid 4168#64 8 = true by decide)) 3 (by decide) (by decide) (n := 3) (K := 3) ?_
    by_cases h1 : raw.extractLsb' 64 64 = pk.extractLsb' 64 64
    · rw [if_neg (by simp [h1])] at p2
      refine (Sim.steps (blk v94 (by decide) _ p2 trivial) 2 (by decide) (by decide) (Sim.pure ⟨ecall_at 58 rfl _ rfl, rfl, ?_⟩)).mono (by decide) (by decide)
      rw [decide_eq_true h0, decide_eq_true h1]; rfl
    · rw [if_pos (by simp [h1])] at p2
      rw [decide_eq_false h1, Bool.and_false]
      exact (fail_run _ p2).mono (by decide) (by decide)
  · rw [if_pos (by simp [h0])] at p1
    rw [decide_eq_false h0, Bool.false_and]
    exact (fail_run _ p1).mono (by decide) (by decide)

/-- Return address. -/
theorem rpc {t u : MachineState} (k : Nat) (h : t.pc = u.getReg .x1 &&& ~~~1#64) (hx : u.getReg .x1 = PV k) (d : PV k &&& ~~~1#64 = PV k) : t.pc = PV k := by
  rw [h, hx, d]

/-- What stays true all the way. -/
structure Fr (pk : PublicKey) (s : MachineState) : Prop where
  x2 : s.getReg .x2 = BitVec.ofNat 64 STACK_TOP
  ro : RodataAt s
  pk : PkInMem s pk
  pool : Extra s

variable {pk : PublicKey}

theorem Fr.next {s t : MachineState} (h : Fr pk s) (h2 : t.getReg .x2 = s.getReg .x2) {ws : List (Nat × Nat)} (hm : MemEqOutside ws s t)
    (d : disj staticR ws = true) (d' : disj ioR ws = true) : Fr pk t :=
  ⟨h2.trans h.x2, ro_keep h.ro (ro_part (eqOn hm d)), pk_keep h.pk (eqOn hm d'), extra_keep h.pool (eqOn hm d)⟩
theorem Fr.same {s t : MachineState} (h : Fr pk s) (h2 : t.getReg .x2 = s.getReg .x2) (hm : ∀ a, t.getMem a = s.getMem a) : Fr pk t :=
  h.next h2 (ws := []) (fun a _ => hm a) rfl rfl
theorem Fr.stk {s : MachineState} (h : Fr pk s) (n : Nat) : stk s n = (STACK_TOP - n, STACK_TOP) := by
  unfold S2795.Machine.Specs.stk; rw [h.x2]; rfl
theorem Fr.ok {s : MachineState} (h : Fr pk s) {n : Nat} (hn : n ≤ 1024) : StackOK s n := by
  unfold StackOK; rw [h.x2, bv_ofNat_toNat_of_lt (by decide)]
  refine ⟨by decide, ?_, by decide⟩
  unfold STACK_TOP; omega
theorem Fr.hi {s : MachineState} (h : Fr pk s) : (s.getReg .x2).toNat ≤ Mid.bookBase := by rw [h.x2]; decide

/-- Answer after the four layers. -/
def final (pk : PublicKey) (o : Option PublicKey) : Bool := match o with | none => false | some k => k == pk

/-- `ht_verify`: the four layers. The caller compares the first two words of the last hash with the public key. -/
def HtSpec : Prop :=
  ∀ (s : MachineState) (gd : PairedVerify.Item) (p : ParsedSig) (pk : PublicKey) (authTop : Nat) (msg : Node × Node), s.pc = VF_PC_ht_verify → Encodable p →
    authTop * (PK_R * 2 ^ mBit 3 1) < MERKLE_RADIX → RodataAt s → Extra s → SigInMem s p → DigMem s gd → SlotsInMem s gd.pos p → TopSlot s pk authTop →
    StackOK s 512 → (s.getReg .x2).toNat ≤ Mid.bookBase →
    NodeRegs s .x10 .x11 .x12 msg.1 → NodeRegs s .x13 .x14 .x15 msg.2 →
    SimRun verifyImage s (PairedVerify.layersM gd.pos p (pkUnpackSum pk) authTop 3 0 msg) 107165 (fun t r c =>
      Ret s t allClob [(0x1000, 0x1060), (0x1240, 0x1400), (0x1600, 0x1800), (0x3600, 0x4000), stk s 512] ∧ c.cycles ≤ ORACLE_QUERY_RISCV_CYCLES * c.blocks + 107165 ∧
      match r with
      | none => t.getReg .x10 = 0#64
      | some k => t.getReg .x10 = 1#64 ∧ t.getMem 0x1040#64 = k.extractLsb' 0 64 ∧ t.getMem 0x1048#64 = k.extractLsb' 64 64)

/-- `ht_verify` and the comparison with the public key. -/
theorem ht_run (HT : HtSpec) (s : MachineState) (hpc : s.pc = PV 40) (gd : PairedVerify.Item) (p : ParsedSig) (top : Nat) (m : Node × Node) (hf : Fr pk s)
    (hp : Encodable p) (hsig : SigInMem s p) (hgd : DigMem s gd) (hb : top * (PK_R * 2 ^ mBit 3 1) < MERKLE_RADIX) (hsl : SlotsInMem s gd.pos p) (hat : TopSlot s pk top)
    (hL : NodeRegs s .x9 .x18 .x19 m.1) (hR : NodeRegs s .x20 .x21 .x22 m.2) :
    Sim s (PairedVerify.layersM gd.pos p (pkUnpackSum pk) top 3 0 m >>= fun o => pure (final pk o)) 107184 107184 Done := by
  refine Sim.steps (blk v78 (by decide) s hpc trivial) 7 (by decide) (by decide) (n := 107177) (K := 107177) ?_
  set u := v78.res.toState s
  have hm : ∀ a, u.getMem a = s.getMem a := fun _ => rfl
  have fu : Fr pk u := hf.same rfl hm
  have h := HT u gd p pk top m rfl hp hb fu.ro fu.pool (sig_keep hsig fun _ _ => rfl) (dg_keep hgd fun _ _ => rfl) (slots_keep hsl fun _ _ => rfl) (top_keep hat fun _ _ => rfl) (fu.ok (by decide)) fu.hi hL hR
  refine Sim.bind (n := 107165) (K := 107165) (n' := 12) (K' := 12)
    (P := fun t r => t.pc = PV 47 ∧ Fr pk t ∧ match r with | none => t.getReg .x10 = 0#64 | some raw => t.getReg .x10 = 1#64 ∧ KeyAt t raw)
    (SimRun.conseq h le_rfl ?_) ?_
  · rintro t r c ⟨⟨h1, h2, h3⟩, h4, h5⟩ _
    rw [fu.stk] at h3
    exact ⟨⟨rpc 47 h1 rfl (by decide), fu.next (h2 .x2 (by decide)) h3 (by decide) (by decide), h5⟩, h4⟩
  · rintro t r ⟨h1, h2, h3⟩
    have p1 : (v85.res.toState t).pc = if (t.getReg .x10 == 0#64) then PV 59 else PV 48 := rfl
    refine Sim.steps (blk v85 (by decide) t h1 trivial) 1 (by decide) (by decide) (n := 11) (K := 11) ?_
    cases r with
    | none =>
      rw [h3, if_pos (by decide)] at p1
      exact (fail_run _ p1).mono (by decide) (by decide)
    | some raw =>
      rw [h3.1, if_neg (by decide)] at p1
      exact cmp_run _ p1 raw pk h3.2 h2.pk

theorem ht_jump (HT : HtSpec) (s : MachineState) (hpc : s.pc = PV 33) (gd : PairedVerify.Item) (p : ParsedSig) (top : Nat) (m : Node × Node) (hf : Fr pk s)
    (hp : Encodable p) (hsig : SigInMem s p) (hgd : DigMem s gd) (hb : top * (PK_R * 2 ^ mBit 3 1) < MERKLE_RADIX) (hsl : SlotsInMem s gd.pos p) (hat : TopSlot s pk top)
    (hL : NodeRegs s .x10 .x11 .x12 m.1) (hR : NodeRegs s .x13 .x14 .x15 m.2) :
    Sim s (PairedVerify.layersM gd.pos p (pkUnpackSum pk) top 3 0 m >>= fun o => pure (final pk o)) 107191 107191 Done := by
  refine Sim.steps (blk v62 (by decide) s hpc trivial) 7 (by decide) (by decide) (n := 107184) (K := 107184) ?_
  set u := v62.res.toState s
  have fu : Fr pk u := hf.same rfl fun _ => rfl
  exact ht_run HT u rfl gd p top m fu hp (sig_keep hsig fun _ _ => rfl) (dg_keep hgd fun _ _ => rfl)
    hb (slots_keep hsl fun _ _ => rfl) (top_keep hat fun _ _ => rfl) hL hR

end ShrincsGolfCandidate.S2769.Machine.Survive.VerifyTopP
