import ShrincsGolfCandidate.S2795.Machine.VerifyTopBase
import ShrincsGolfCandidate.S2795.Machine.Unpack
import ShrincsGolfCandidate.S2795.Machine.FtsVer
import ShrincsGolfCandidate.S2795.Machine.HtVer
import ShrincsGolfCandidate.S2795.Machine.Dig
import ShrincsGolfCandidate.S2795.Machine.WotsDp
import ShrincsGolfCandidate.S2795.CodecProof

/-!
# The verify program, from its end to its start

Each lemma runs the program from one block to the exit, with the rest of the ideal verifier.
-/

namespace ShrincsGolfCandidate.S2795.Machine.VerifyTopP

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

/-- A fetch fault ends the execution as a rejection, at no cycle cost. -/
theorem execute_fault {image : Image} {s : MachineState} (fuel : Nat) (hf : fetch image s = none) :
    Riscv.execute image (fuel + 1) s =
      pure { exit := .failure, state := s, cycles := 0, compressions := 0 } := by
  simp [Riscv.execute, hf]

/-- `SimRun.halt` extended with a second way to stop: a fetch fault (`exit := .failure`, no extra cycle). -/
theorem simRun_haltOrFault {image : Image} {s : MachineState} {α : Type}
    {ideal : OracleComp HashSpec α} {m fuel : Nat}
    {P : MachineState → α → ExecCost → Prop}
    {R : Execution → α → Nat → Nat → Prop}
    (hrun : SimRun image s ideal m P) (hfuel : m + 1 ≤ fuel)
    (hend : ∀ t a c, P t a c → c.steps ≤ m →
      (fetch image t = some (.base .ECALL) ∧ t.getReg .x5 = 1#64 ∧
        R { exit := if t.getReg .x10 = 0 then .success else .failure,
            state := t,
            cycles := c.cycles + 1,
            compressions := c.blocks } a c.blocks c.calls) ∨
      (fetch image t = none ∧
        R { exit := .failure,
            state := t,
            cycles := c.cycles,
            compressions := c.blocks } a c.blocks c.calls)) :
    ExecSim R (Riscv.execute image fuel s) ideal := by
  have hb : ideal >>= pure = ideal := bind_pure ideal
  rw [← hb]
  apply hrun fuel (by omega) pure R
  intro t a c hp hst
  have hfk : (fuel - c.steps - 1) + 1 = fuel - c.steps := by omega
  rcases hend t a c hp.1 hst with ⟨hf, ht0, hr⟩ | ⟨hf, hr⟩
  · rw [← hfk, execute_halt (fuel - c.steps - 1) hf ht0]
    apply ExecSim.pure
    simpa [Execution.charge, Nat.add_zero] using hr
  · rw [← hfk, execute_fault (fuel - c.steps - 1) hf]
    apply ExecSim.pure
    simpa [Execution.charge, Nat.add_zero] using hr

/-- The program stands at an exit call with answer `ok`, or (rejection only) at a misaligned `pc`, where the fetch
faults: a failed check branches to `pc + 2`. -/
def Done (t : MachineState) (ok : Bool) : Prop :=
  (fetch verifyImage t = some (.base .ECALL) ∧ t.getReg .x5 = 1#64 ∧ t.getReg .x10 = if ok then 0#64 else 1#64) ∨
  (ok = false ∧ fetch verifyImage t = none)

/-- Two bytes behind instruction `k` of `vf_start`. -/
abbrev PF (k : Nat) : Word := 0x1000#64 + BitVec.ofNat 64 (4 * k + 2)

theorem fetch_fault (k : Nat) {s : MachineState} (hpc : s.pc = PF k) : fetch verifyImage s = none := by
  have hne : s.pc.toNat % 4 ≠ 0 := by
    rw [hpc]; simp only [PF, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  unfold fetch; rw [if_neg (fun hc => hne hc.2)]

theorem ecall_at (k : Nat) (h : CODE_vf_start[k]? = some 0x00000073#32) (t : MachineState) (hpc : t.pc = PV k) :
    fetch verifyImage t = some (.base .ECALL) := by
  rw [CodeAt.fetch_at codeAt_VF_vf_start k _ h t hpc, decode_ecall]

theorem fail_run (k : Nat) (s : MachineState) (hpc : s.pc = PF k) : Sim s (pure false) 2 2 Done :=
  (Sim.pure (Or.inr ⟨rfl, fetch_fault k hpc⟩)).mono (by decide) (by decide)

theorem beq_two {raw : BitVec 256} {pk : PublicKey} : (pkRootOf raw == pk) =
    (decide (raw.extractLsb' 0 64 = pk.extractLsb' 0 64) && decide (raw.extractLsb' 64 64 = pk.extractLsb' 64 64)) := by
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro rfl
    constructor <;> (apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [pkRootOf, hi]; try omega)
  · rintro ⟨h1, h2⟩
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases h : i < 64
    · have := congrArg (fun x => x.getLsbD i) h1
      simpa [pkRootOf, hi, h] using this
    · have := congrArg (fun x => x.getLsbD (i - 64)) h2
      simpa [pkRootOf, hi, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega] using this

theorem cmp_run (s : MachineState) (hpc : s.pc = PV 57) (raw : BitVec 256) (pk : PublicKey) (hh : HoutAt s raw) (hk : PkInMem s pk) :
    Sim s (pure (pkRootOf raw == pk)) 11 11 Done := by
  have e0 : s.getMem 4160#64 = raw.extractLsb' 0 64 := hh 0 (by decide)
  have e1 : s.getMem 4168#64 = raw.extractLsb' 64 64 := hh 1 (by decide)
  have p1 : (v76.res.toState s).pc = if (s.getMem 4160#64 != s.getMem 32#64) then PF 60 else PV 61 := rfl
  rw [e0, hk.1] at p1
  rw [beq_two]
  refine Sim.steps (blk v76 (by decide) s hpc trivial) 5 (by decide) (by decide) (n := 6) (K := 6) ?_
  by_cases h0 : raw.extractLsb' 0 64 = pk.extractLsb' 0 64
  · rw [if_neg (by simp [h0])] at p1
    have p2 : (v81.res.toState (v76.res.toState s)).pc = if (s.getMem 4168#64 != s.getMem 40#64) then PF 63 else PV 64 := rfl
    rw [e1, hk.2] at p2
    refine Sim.steps (blk v81 (by decide) _ p1 (show accessValid 4168#64 8 = true by decide)) 3 (by decide) (by decide) (n := 3) (K := 3) ?_
    by_cases h1 : raw.extractLsb' 64 64 = pk.extractLsb' 64 64
    · rw [if_neg (by simp [h1])] at p2
      refine (Sim.steps (blk v84 (by decide) _ p2 trivial) 2 (by decide) (by decide) (Sim.pure (Or.inl ⟨ecall_at 66 rfl _ rfl, rfl, ?_⟩))).mono (by decide) (by decide)
      rw [decide_eq_true h0, decide_eq_true h1]; rfl
    · rw [if_pos (by simp [h1])] at p2
      rw [decide_eq_false h1, Bool.and_false]
      exact (fail_run 63 _ p2).mono (by decide) (by decide)
  · rw [if_pos (by simp [h0])] at p1
    rw [decide_eq_false h0, Bool.false_and]
    exact (fail_run 60 _ p1).mono (by decide) (by decide)

/-- Return address. -/
theorem rpc {t u : MachineState} (k : Nat) (h : t.pc = u.getReg .x1 &&& ~~~1#64) (hx : u.getReg .x1 = PV k) (d : PV k &&& ~~~1#64 = PV k) : t.pc = PV k := by
  rw [h, hx, d]

/-- What stays true all the way. -/
structure Fr (pk : PublicKey) (s : MachineState) : Prop where
  x2 : s.getReg .x2 = BitVec.ofNat 64 RODATA_LO
  ro : RodataAt s
  pk : PkInMem s pk

variable {pk : PublicKey}

theorem Fr.next {s t : MachineState} (h : Fr pk s) (h2 : t.getReg .x2 = s.getReg .x2) {ws : List (Nat × Nat)} (hm : MemEqOutside ws s t)
    (d : disj roR ws = true) (d' : disj ioR ws = true) : Fr pk t :=
  ⟨h2.trans h.x2, ro_keep h.ro (eqOn hm d), pk_keep h.pk (eqOn hm d')⟩
theorem Fr.same {s t : MachineState} (h : Fr pk s) (h2 : t.getReg .x2 = s.getReg .x2) (hm : ∀ a, t.getMem a = s.getMem a) : Fr pk t :=
  h.next h2 (ws := []) (fun a _ => hm a) rfl rfl
theorem Fr.stk {s : MachineState} (h : Fr pk s) (n : Nat) : stk s n = (RODATA_LO - n, RODATA_LO) := by
  unfold Specs.stk; rw [h.x2]; rfl
theorem Fr.ok {s : MachineState} (h : Fr pk s) {n : Nat} (hn : n ≤ 300) : StackOK s n := by
  unfold StackOK; rw [h.x2, bv_ofNat_toNat_of_lt (by decide)]
  refine ⟨by decide, ?_, by decide⟩
  unfold RODATA_LO; omega
theorem Fr.hi {s : MachineState} (h : Fr pk s) : (s.getReg .x2).toNat ≤ RODATA_LO := by rw [h.x2]; decide

/-- Answer after the four layers. -/
def final (pk : PublicKey) (o : Option (BitVec 256)) : Bool := match o with | none => false | some raw => pkRootOf raw == pk

/-- `ht_verify` and the comparison with the public key. -/
theorem ht_run (s : MachineState) (hpc : s.pc = PV 55) (gd : GoodDigest) (p : ParsedSig) (carry : Nat) (top : Node) (m : Node × Node) (hf : Fr pk s)
    (hp : Encodable p) (hat0 : authTopJoin p.authTopRem carry 0 = some top) (hsig : SigInMem s p) (hgd : DigestInMem s gd) (hat : NodeAt s ADDR_AUTH_TOP top)
    (hdp : ∀ l < 4, DpInMem s (dpA l) (htW l) (htV l)) (hL : NodeRegs s .x10 .x11 .x12 m.1) (hR : NodeRegs s .x13 .x14 .x15 m.2) :
    Sim s (layersM pk gd.pos p carry top 3 0 m >>= fun o => pure (final pk o)) 112019 110019 Done := by
  refine Sim.steps (blk v68 (by decide) s hpc trivial) 7 (by decide) (by decide) (n := 112012) (K := 110012) ?_
  set u := v68.res.toState s
  have hm : ∀ a, u.getMem a = s.getMem a := fun _ => rfl
  have fu : Fr pk u := hf.same rfl hm
  have h := htVerify_spec u rfl pk gd p carry top m hp fu.pk hat0 fu.ro (sig_keep hsig fun _ _ => rfl) (dg_keep hgd fun _ _ => rfl) hat hdp (fu.ok (by decide)) fu.hi hL hR
  refine Sim.bind (n := 112000) (K := 110000) (n' := 12) (K' := 12)
    (P := fun t r => t.pc = PV 56 ∧ Fr pk t ∧ match r with | none => t.getReg .x10 = 0#64 | some raw => t.getReg .x10 = 1#64 ∧ HoutAt t raw)
    (SimRun.conseq h le_rfl ?_) ?_
  · rintro t r c ⟨⟨h1, h2, h3⟩, h4, h5⟩ _
    rw [fu.stk] at h3
    exact ⟨⟨rpc 56 h1 rfl (by decide), fu.next (h2 .x2 (by decide)) h3 (by decide) (by decide), h5⟩, h4.1⟩
  · rintro t r ⟨h1, h2, h3⟩
    have p1 : (v75.res.toState t).pc = if (t.getReg .x10 == 0#64) then PF 56 else PV 57 := rfl
    refine Sim.steps (blk v75 (by decide) t h1 trivial) 1 (by decide) (by decide) (n := 11) (K := 11) ?_
    cases r with
    | none =>
      rw [h3, if_pos (by decide)] at p1
      exact (fail_run 56 _ p1).mono (by decide) (by decide)
    | some raw =>
      rw [h3.1, if_neg (by decide)] at p1
      exact cmp_run _ p1 raw pk h3.2 h2.pk

/-- Memory where the counting tables go. -/
def Zero (s : MachineState) (b : Nat) : Prop := ∀ a : Word, b ≤ a.toNat → a.toNat < b + 0x18000 → s.getMem a = 0

end ShrincsGolfCandidate.S2795.Machine.VerifyTopP
