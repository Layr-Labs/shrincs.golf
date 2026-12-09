import ShrincsGolfCandidate.Match.Machine.VerifyTopBase
import ShrincsGolfCandidate.Match.Machine.Dig
import ShrincsGolfCandidate.Match.Machine.WotsDp
import ShrincsGolfCandidate.Match.Bind2Codec

/-!
# The verify program, from its end to its start

Each lemma runs the program from one block to the exit, with the rest of the ideal verifier.
-/

namespace ShrincsGolfCandidate.S2769.Machine.VerifyTopP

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

theorem ecall_at (k : Nat) (h : CODE_vf_start[k]? = some 0x00000073#32) (t : MachineState) (hpc : t.pc = PV k) :
    fetch verifyImage t = some (.base .ECALL) := by
  rw [CodeAt.fetch_at codeAt_VF_vf_start k _ h t hpc, decode_ecall]

theorem fail_run (s : MachineState) (hpc : s.pc = PV 69) : Sim s (pure false) 2 2 Done :=
  Sim.steps (blk v97 (by decide) s hpc trivial) 2 (by decide) (by decide) (Sim.pure ⟨ecall_at 71 rfl _ rfl, rfl, rfl⟩)

/-- The accepting exit, where `ht_verify` ends when the top node matches the public key. -/
theorem ok_run (s : MachineState) (hpc : s.pc = PV 66) : Sim s (pure true) 2 2 Done :=
  Sim.steps (blk v94 (by decide) s hpc trivial) 2 (by decide) (by decide) (Sim.pure ⟨ecall_at 68 rfl _ rfl, rfl, rfl⟩)

/-- Return address. -/
theorem rpc {t u : MachineState} (k : Nat) (h : t.pc = u.getReg .x1 &&& ~~~1#64) (hx : u.getReg .x1 = PV k) (d : PV k &&& ~~~1#64 = PV k) : t.pc = PV k := by
  rw [h, hx, d]

/-- What stays true all the way. -/
structure Fr (pk : PublicKey) (s : MachineState) : Prop where
  x2 : s.getReg .x2 = BitVec.ofNat 64 RODATA_LO
  ro : RodataAt s
  pk : PkInMem s pk
  /-- `tp`, the base register set by the decoder tail and kept by every routine. -/
  tp : s.getReg .x4 = 0x1000#64

variable {pk : PublicKey}

theorem Fr.next {s t : MachineState} (h : Fr pk s) (h2 : t.getReg .x2 = s.getReg .x2) {ws : List (Nat × Nat)} (hm : MemEqOutside ws s t)
    (d : disj roR ws = true) (d' : disj ioR ws = true) (h4 : t.getReg .x4 = s.getReg .x4) : Fr pk t :=
  ⟨h2.trans h.x2, ro_keep h.ro (eqOn hm d), pk_keep h.pk (eqOn hm d'), h4.trans h.tp⟩
theorem Fr.same {s t : MachineState} (h : Fr pk s) (h2 : t.getReg .x2 = s.getReg .x2) (hm : ∀ a, t.getMem a = s.getMem a)
    (h4 : t.getReg .x4 = s.getReg .x4) : Fr pk t :=
  h.next h2 (ws := []) (fun a _ => hm a) rfl rfl h4
theorem Fr.stk {s : MachineState} (h : Fr pk s) (n : Nat) : stk s n = (RODATA_LO - n, RODATA_LO) := by
  unfold S2795.Machine.Specs.stk; rw [h.x2]; rfl
theorem Fr.ok {s : MachineState} (h : Fr pk s) {n : Nat} (hn : n ≤ 300) : StackOK s n := by
  unfold StackOK; rw [h.x2, bv_ofNat_toNat_of_lt (by decide)]
  refine ⟨by decide, ?_, by decide⟩
  unfold RODATA_LO; omega
theorem Fr.hi {s : MachineState} (h : Fr pk s) : (s.getReg .x2).toNat ≤ RODATA_LO := by rw [h.x2]; decide

/-- `ht_verify`, entered from `bgs_verify`: it ends at one of the two exits (the comparison with the public key is its own). -/
theorem ht_run (HT : HtTopSpec) (s : MachineState) (hpc : s.pc = VF_PC_ht_verify) (gd : GoodDigest) (p : ParsedSig) (carry : Nat) (m : Node × Node)
    (hf : Fr pk s) (hp : Encodable p) (hcarry : carry < HMSG_T) (hsig : SigInMem s p) (hgd : DigestInMem s gd)
    (hb : (K_TOP * p.authTopRem * HMSG_T + carry) * 2 ^ mBit 3 1 < MERKLE_RADIX) (hsl : SlotsInMem s gd.pos p)
    (hat : TopSlot s (K_TOP * p.authTopRem * HMSG_T + carry)) (hdp : ∀ l < 4, DpInMem s (dpA l) (htW l) (htV l))
    (hL : NodeRegs s .x10 .x11 .x12 m.1) (hR : NodeRegs s .x13 .x14 .x15 m.2) :
    Sim s (layersTopM pk gd.pos p carry m) 118502 117002 Done := by
  rw [← bind_pure (layersTopM pk gd.pos p carry m)]
  have h := HT s pk gd p carry m hpc hf.tp hp hcarry hb hf.pk hf.ro hsig hgd hsl hat hdp (hf.ok (by decide)) hf.hi hL hR
  refine Sim.bind (n := 118500) (K := 117000) (n' := 2) (K' := 2)
    (P := fun t ok => match ok with | false => t.pc = PV 69 | true => t.pc = PV 66)
    (SimRun.conseq h le_rfl ?_) ?_
  · rintro t ok c ⟨h4, h5⟩ _
    exact ⟨by cases ok <;> exact h5, h4.1⟩
  · rintro t ok h1
    cases ok with
    | false => exact fail_run _ h1
    | true => exact ok_run _ h1

/-- The tables survive writes outside them. -/
theorem dps_keep {s t : MachineState} (h : ∀ l < 4, DpInMem s (dpA l) (htW l) (htV l)) {ws : List (Nat × Nat)} (hm : MemEqOutside ws s t)
    (d : ∀ l < 4, disj [(dpA l, dpA l + 0x18000)] ws = true) : ∀ l < 4, DpInMem t (dpA l) (htW l) (htV l) := fun l hl => by
  interval_cases l <;> exact dp_keep (h _ (by decide)) (eqOn hm (d _ (by decide))) (by decide) (by decide)

/-- `bgs_verify`: it closes its frame and runs into `ht_verify` with its two nodes in `a0`..`a5`. -/
theorem bgs_run (HT : HtTopSpec) (s : MachineState) (hpc : s.pc = PV 65) (gd : GoodDigest) (p : ParsedSig) (carry : Nat) (hf : Fr pk s)
    (hp : Encodable p) (hcarry : carry < HMSG_T) (hsig : SigInMem s p) (hgd : DigestInMem s gd)
    (hb : (K_TOP * p.authTopRem * HMSG_T + carry) * 2 ^ mBit 3 1 < MERKLE_RADIX) (hsl : SlotsInMem s gd.pos p)
    (hat : TopSlot s (K_TOP * p.authTopRem * HMSG_T + carry)) (hdp : ∀ l < 4, DpInMem s (dpA l) (htW l) (htV l)) :
    Sim s (ftsVerifyM gd p >>= layersTopM pk gd.pos p carry) 149503 147003 Done := by
  refine Sim.steps (blk v69 (by decide) s hpc trivial) 1 (by decide) (by decide) (n := 149502) (K := 147002) ?_
  set u := v69.res.toState s
  have fu : Fr pk u := hf.same rfl (fun _ => rfl) rfl
  have su : SigInMem u p := sig_keep hsig fun _ _ => rfl
  have du : DigestInMem u gd := dg_keep hgd fun _ _ => rfl
  have lu : SlotsInMem u gd.pos p := slots_keep hsl fun _ _ => rfl
  have au : TopSlot u (K_TOP * p.authTopRem * HMSG_T + carry) := top_keep hat fun _ _ => rfl
  have pu : ∀ l < 4, DpInMem u (dpA l) (htW l) (htV l) := dps_keep (ws := []) hdp (fun _ _ => rfl) (by decide)
  have hn : p.non 4 < 128 := by
    rw [ParsedSig.non, dif_pos (by decide)]; exact lt_trans (hp.2.1 4) (by decide)
  have h := bgsVerify_spec u rfl fu.tp gd p fu.ro su du lu hp.2.2.2.2.2.2 hn (fu.ok (by decide)) fu.hi
  refine Sim.bind (n := 31000) (K := 30000) (n' := 118502) (K' := 117002)
    (P := fun t r => t.pc = VF_PC_ht_verify ∧ t.getReg .x2 = u.getReg .x2 ∧ t.getReg .x4 = u.getReg .x4 ∧ MemEqOutside [(0x1000, 0x1060), (0x1240, 0x1260), (RODATA_LO - 144, RODATA_LO)] u t ∧
      NodeRegs t .x10 .x11 .x12 r.1 ∧ NodeRegs t .x13 .x14 .x15 r.2)
    (SimRun.conseq h le_rfl ?_) ?_
  · rintro t r c ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ _
    rw [fu.stk] at h3
    exact ⟨⟨h1, h2 .x2 (by decide), h2 .x4 (by decide), h3, h4, h5⟩, h6.1⟩
  · rintro t r ⟨h1, h2, h2', h3, h4, h5⟩
    exact ht_run HT t h1 gd p carry r (fu.next h2 h3 (by decide) (by decide) h2') hp hcarry (sig_keep su (eqOn h3 (by decide))) (dg_keep du (eqOn h3 (by decide)))
      hb (slots_keep lu (eqOn h3 (by decide))) (top_keep au (eqOn h3 (by decide))) (dps_keep pu h3 (by decide)) h4 h5

/-- Memory where the counting tables go. -/
def Zero (s : MachineState) (b : Nat) : Prop := ∀ a : Word, b ≤ a.toNat → a.toNat < b + 0x18000 → s.getMem a = 0

end ShrincsGolfCandidate.S2769.Machine.VerifyTopP
