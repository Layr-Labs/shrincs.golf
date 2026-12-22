-- Modified 2026-12-22 (Yukon, HTV: ht_verify rejects go to the fail exit; ours)
-- Modified 2026-12-22 (Yukon, B44: verifier fail-exit, gate and hash-stub peepholes on 14bfdedf (jackylee0424), relinked; ours)
-- Modified 2026-12-21 (Yukon, P3v: verifier peepholes, SmMerge sharing, and modular residue/carry-add helper sharing; ours)
-- Modified 2026-12-19 (Yukon, CL-c: exact per-role chain budgets in the merged chain loop, proof only; ours): HT totals -480
-- Modified 2026-12-19 (Yukon, TL: the verifier fold's ten unrolled tree-word stores become a 3-word loop and the fold tail and boot code shift up 7 words; idea: RKursatV, submission 0ba8e4cd): verify 9,584 -> 9,556 B, VF_OWN +80
-- Modified 2026-12-19 (Yukon, RL: verifier relink, 14 nop words dropped and every jump across them re-encoded; ours): verify 9,640 -> 9,584 B, VF_OWN -18
-- Modified 2026-12-19 (Yukon, CL: one merged chain loop for the verifier fold; idea: RKursatV, submission 0ba8e4cd): HT totals -164
-- Modified 2026-12-19 (Yukon, F10c: one pair loop for plain and table chains and a short root loop; idea: RKursatV, submission 0ba8e4cd)
-- Modified 2026-12-19 (Yukon, F10b: one walk loop for plain and table chains; idea: RKursatV, submission 0ba8e4cd)
-- Modified 2026-12-19 (Yukon, F10a: one mask loop for both parities in the verifier fold; idea: RKursatV, submission 0ba8e4cd): HT bound +28.
-- Modified 2026-12-19 (Yukon, #8: the merge routine's three 192-bit adds share one copy and the packed root's two hash frames become a 2-turn loop, leaving holes at 0x1fc4 and 0x21e0; idea: RKursatV, submission 0ba8e4cd): cost constants (+84 FTS merges, +7 packed root; VF_OWN 242,352 -> 242,443)
-- Modified 2026-12-18 (Yukon, VC2: unpacker head in the entry block's skipped moves; the patched-constant approach follows RKursatV, submission b9562a43): `ht_run` starts at the call (PV 42) with the node registers in x10..x15, which the skipped moves would only have restored; it keeps its 7-step allowance.
-- Modified 2026-12-18 (Yukon, Q4 = P4 = W2a on PR 1018: tighter proved verify cycle bounds (FTS level/whole, HT tail, chain cover), proof only, programs unchanged; Yukon W2a port, from Yukon link W2a, after ty-perbole PR 1006, Sikloon-btc PR 1002, PiHiker PR 993 and matejbester PR 974).
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- Modified 2026-12-16 by PiHiker. Verifier packing after Sikloon-btc PR 980 (f26e9c78aa8), on hashsmasher420 PR 979. Repack the reflected decoder and three helpers.
-- Modified 2026-12-16 by PiHiker. Cycle proof adapted from @hashsmasher420, PR #979, 4553fa5f66d0 (Apache-2.0).
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.Match.Machine.VerifyTopBase
import ShrincsGolfCandidate.Match.Bind2Codec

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

def Done (t : MachineState) (ok : Bool) : Prop :=
  fetch verifyImage t = some (.base .ECALL) ∧ t.getReg .x5 = 1#64 ∧ t.getReg .x10 = if ok then 0#64 else 1#64

theorem ecall_at (k : Nat) (h : entryWords[k]? = some 0x00000073#32) (t : MachineState) (hpc : t.pc = PV k) :
    fetch verifyImage t = some (.base .ECALL) := by
  rw [CodeAt.fetch_at codeAt_entryWords k _ h t hpc, decode_ecall]

theorem fail_run (s : MachineState) (hpc : s.pc = PV 46) : Sim s (pure false) 2 2 Done :=
  Sim.steps (blk v97 (by decide) s hpc trivial) 2 (by decide) (by decide) (Sim.pure ⟨ecall_at 48 rfl _ rfl, rfl, rfl⟩)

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

def KeyAt (s : MachineState) (k : PublicKey) : Prop := s.getMem 0x1040#64 = k.extractLsb' 0 64 ∧ s.getMem 0x1048#64 = k.extractLsb' 64 64

theorem cmp_run (s : MachineState) (hpc : s.pc = PV 37) (raw : PublicKey) (pk : PublicKey) (hh : KeyAt s raw) (hk : PkInMem s pk) :
    Sim s (pure (raw == pk)) 11 11 Done := by
  have e0 : s.getMem 4160#64 = raw.extractLsb' 0 64 := hh.1
  have e1 : s.getMem 4168#64 = raw.extractLsb' 64 64 := hh.2
  have p1 : (v86.res.toState s).pc = if (s.getMem 4160#64 != s.getMem 32#64) then PV 46 else PV 42 := rfl
  rw [e0, hk.1] at p1
  rw [beq_two]
  refine Sim.steps (blk v86 (by decide) s hpc trivial) 5 (by decide) (by decide) (n := 6) (K := 6) ?_
  by_cases h0 : raw.extractLsb' 0 64 = pk.extractLsb' 0 64
  · rw [if_neg (by simp [h0])] at p1
    set u := v91.res.toState (v86.res.toState s) with hu
    have d10 : u.getReg .x10 = s.getMem 4168#64 - s.getMem 40#64 := rfl
    have p2 : u.pc = if (u.getReg .x10 == 0#64) then PV 47 else PV 46 := rfl
    rw [d10, e1, hk.2] at p2
    refine Sim.steps (blk v91 (by decide) _ p1 (show accessValid 4168#64 8 = true by decide)) 4 (by decide) (by decide) (n := 2) (K := 2) ?_
    by_cases h1 : raw.extractLsb' 64 64 = pk.extractLsb' 64 64
    · rw [if_pos (by simp [h1])] at p2
      refine (Sim.steps (blk v94 (by decide) _ p2 trivial) 1 (by decide) (by decide) (Sim.pure ⟨ecall_at 48 rfl _ rfl, rfl, ?_⟩)).mono (by decide) (by decide)
      rw [decide_eq_true h0, decide_eq_true h1]
      change u.getReg .x10 = _
      rw [d10, e1, hk.2, h1, BitVec.sub_self]; rfl
    · have hne : (raw.extractLsb' 64 64 - pk.extractLsb' 64 64 == 0#64) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        intro h; apply h1; have := congrArg (· + pk.extractLsb' 64 64) h; simpa [BitVec.sub_add_cancel] using this
      rw [hne, if_neg (by decide)] at p2
      rw [decide_eq_false h1, Bool.and_false]
      exact (fail_run _ p2).mono (by decide) (by decide)
  · rw [if_pos (by simp [h0])] at p1
    rw [decide_eq_false h0, Bool.false_and]
    exact (fail_run _ p1).mono (by decide) (by decide)

theorem rpc {t u : MachineState} (k : Nat) (h : t.pc = u.getReg .x1 &&& ~~~1#64) (hx : u.getReg .x1 = PV k) (d : PV k &&& ~~~1#64 = PV k) : t.pc = PV k := by
  rw [h, hx, d]

structure Fr (pk : PublicKey) (s : MachineState) : Prop where
  x2 : s.getReg .x2 = BitVec.ofNat 64 STACK_TOP
  ro : RodataAt s
  pk : PkInMem s pk

variable {pk : PublicKey}

theorem Fr.next {s t : MachineState} (h : Fr pk s) (h2 : t.getReg .x2 = s.getReg .x2) {ws : List (Nat × Nat)} (hm : MemEqOutside ws s t)
    (d : disj roR ws = true) (d' : disj ioR ws = true) : Fr pk t :=
  ⟨h2.trans h.x2, ro_keep h.ro (eqOn hm d), pk_keep h.pk (eqOn hm d')⟩
theorem Fr.same {s t : MachineState} (h : Fr pk s) (h2 : t.getReg .x2 = s.getReg .x2) (hm : ∀ a, t.getMem a = s.getMem a) : Fr pk t :=
  h.next h2 (ws := []) (fun a _ => hm a) rfl rfl
theorem Fr.stk {s : MachineState} (h : Fr pk s) (n : Nat) : stk s n = (STACK_TOP - n, STACK_TOP) := by
  unfold S2795.Machine.Specs.stk; rw [h.x2]; rfl
theorem Fr.ok {s : MachineState} (h : Fr pk s) {n : Nat} (hn : n ≤ 1024) : StackOK s n := by
  unfold StackOK; rw [h.x2, bv_ofNat_toNat_of_lt (by decide)]
  refine ⟨by decide, ?_, by decide⟩
  unfold STACK_TOP; omega
theorem Fr.hi {s : MachineState} (h : Fr pk s) : (s.getReg .x2).toNat ≤ RO_FOLD_ODD := by rw [h.x2]; decide

def final (pk : PublicKey) (o : Option PublicKey) : Bool := match o with | none => false | some k => k == pk

def HtSpec : Prop :=
  ∀ (s : MachineState) (gd : GoodDigest) (p : ParsedSig) (pk : PublicKey) (authTop : Nat) (msg : Node × Node), s.pc = VF_PC_ht_verify → Encodable p →
    authTop * (PK_R * 2 ^ mBit 3 1) < MERKLE_RADIX → RodataAt s → SigInMem s p → DigMem s gd → SlotsInMem s gd.pos p → TopSlot s pk authTop →
    StackOK s 512 → (s.getReg .x2).toNat ≤ RO_FOLD_ODD →
    NodeRegs s .x10 .x11 .x12 msg.1 → NodeRegs s .x13 .x14 .x15 msg.2 →
    SimRun verifyImage s (layersM gd.pos p (pkUnpackSum pk) authTop 3 0 msg) 101397 (fun t r c =>
      c.cycles ≤ ORACLE_QUERY_RISCV_CYCLES * c.blocks + 101397 ∧
      match r with
      | none => t.pc = VF_PC_vf_fail ∨ t.pc = 0x21c4#64
      | some k => Ret s t allClob [(0x1000, 0x1060), (0x1240, 0x1400), (0x1600, 0x1800), (0x3600, 0x4000), stk s 512] ∧
          t.getMem 0x1040#64 = k.extractLsb' 0 64 ∧ t.getMem 0x1048#64 = k.extractLsb' 64 64)

shrincs_block htBad := symRun {} [0xef5fe06f#32] 0x21c4#64 1

theorem bad_run (s : MachineState) (hpc : s.pc = VF_PC_vf_fail ∨ s.pc = 0x21c4#64) : Sim s (pure false) 3 3 Done := by
  rcases hpc with h | h
  · exact (fail_run s h).mono (by decide) (by decide)
  · exact Sim.steps (symRun_sound htBad codeAt_suffixReject s h trivial) 1 (by decide) (by decide) (fail_run _ rfl)

theorem ht_run (HT : HtSpec) (s : MachineState) (hpc : s.pc = PV 36) (gd : GoodDigest) (p : ParsedSig) (top : Nat) (m : Node × Node) (hf : Fr pk s)
    (hp : Encodable p) (hsig : SigInMem s p) (hgd : DigMem s gd) (hb : top * (PK_R * 2 ^ mBit 3 1) < MERKLE_RADIX) (hsl : SlotsInMem s gd.pos p) (hat : TopSlot s pk top)
    (hL : NodeRegs s .x10 .x11 .x12 m.1) (hR : NodeRegs s .x13 .x14 .x15 m.2) :
    Sim s (layersM gd.pos p (pkUnpackSum pk) top 3 0 m >>= fun o => pure (final pk o)) 101416 101416 Done := by
  refine Sim.steps (blk v78 (by decide) s hpc trivial) 7 (by decide) (by decide) (n := 101409) (K := 101409) ?_
  set u := v78.res.toState s
  have hm : ∀ a, u.getMem a = s.getMem a := fun _ => rfl
  have fu : Fr pk u := hf.same rfl hm
  have h := HT u gd p pk top m rfl hp hb fu.ro (sig_keep hsig fun _ _ => rfl) (dg_keep hgd fun _ _ => rfl) (slots_keep hsl fun _ _ => rfl) (top_keep hat fun _ _ => rfl) (fu.ok (by decide)) fu.hi hL hR
  refine Sim.bind (n := 101397) (K := 101397) (n' := 12) (K' := 12)
    (P := fun t r => match r with | none => t.pc = VF_PC_vf_fail ∨ t.pc = 0x21c4#64 | some raw => t.pc = PV 37 ∧ Fr pk t ∧ KeyAt t raw)
    (SimRun.conseq h le_rfl ?_) ?_
  · rintro t r c ⟨h4, h5⟩ _
    refine ⟨?_, h4⟩
    cases r with
    | none => exact h5
    | some k =>
      obtain ⟨⟨h1, h2, h3⟩, h6⟩ := h5
      rw [fu.stk] at h3
      exact ⟨rpc 37 h1 rfl (by decide), fu.next (h2 .x2 (by decide)) h3 (by decide) (by decide), h6⟩
  · rintro t r h3
    cases r with
    | none => exact (bad_run t h3).mono (by decide) (by decide)
    | some raw => exact (cmp_run _ h3.1 raw pk h3.2.2 h3.2.1.pk).mono (by decide) (by decide)

theorem ht_jump (HT : HtSpec) (s : MachineState) (hpc : s.pc = PV 26) (gd : GoodDigest) (p : ParsedSig) (top : Nat) (m : Node × Node) (hf : Fr pk s)
    (hp : Encodable p) (hsig : SigInMem s p) (hgd : DigMem s gd) (hb : top * (PK_R * 2 ^ mBit 3 1) < MERKLE_RADIX) (hsl : SlotsInMem s gd.pos p) (hat : TopSlot s pk top)
    (hL : NodeRegs s .x10 .x11 .x12 m.1) (hR : NodeRegs s .x13 .x14 .x15 m.2) :
    Sim s (layersM gd.pos p (pkUnpackSum pk) top 3 0 m >>= fun o => pure (final pk o)) 101423 101423 Done := by
  refine Sim.steps (blk v62 (by decide) s hpc trivial) 7 (by decide) (by decide) (n := 101416) (K := 101416) ?_
  set u := v62.res.toState s
  have fu : Fr pk u := hf.same rfl fun _ => rfl
  exact ht_run HT u rfl gd p top m fu hp (sig_keep hsig fun _ _ => rfl) (dg_keep hgd fun _ _ => rfl)
    hb (slots_keep hsl fun _ _ => rfl) (top_keep hat fun _ _ => rfl) hL hR

end ShrincsGolfCandidate.S2769.Machine.Survive.VerifyTopP
