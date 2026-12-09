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

theorem fail_run (s : MachineState) (hpc : s.pc = PV 85) : Sim s (pure false) 2 2 Done :=
  Sim.steps (blk v97 (by decide) s hpc trivial) 2 (by decide) (by decide) (Sim.pure ⟨ecall_at 87 rfl _ rfl, rfl, rfl⟩)

/-- The accepting exit, where `ht_verify` ends when the top node matches the public key. -/
theorem ok_run (s : MachineState) (hpc : s.pc = PV 82) : Sim s (pure true) 2 2 Done :=
  Sim.steps (blk v94 (by decide) s hpc trivial) 2 (by decide) (by decide) (Sim.pure ⟨ecall_at 84 rfl _ rfl, rfl, rfl⟩)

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
  unfold S2795.Machine.Specs.stk; rw [h.x2]; rfl
theorem Fr.ok {s : MachineState} (h : Fr pk s) {n : Nat} (hn : n ≤ 300) : StackOK s n := by
  unfold StackOK; rw [h.x2, bv_ofNat_toNat_of_lt (by decide)]
  refine ⟨by decide, ?_, by decide⟩
  unfold RODATA_LO; omega
theorem Fr.hi {s : MachineState} (h : Fr pk s) : (s.getReg .x2).toNat ≤ RODATA_LO := by rw [h.x2]; decide

/-- `ht_verify`: it ends at one of the two exits (the comparison with the public key is its own). -/
theorem ht_run (HT : HtTopSpec) (s : MachineState) (hpc : s.pc = PV 75) (gd : GoodDigest) (p : ParsedSig) (carry : Nat) (m : Node × Node) (hf : Fr pk s)
    (hp : Encodable p) (hcarry : carry < HMSG_T) (hsig : SigInMem s p) (hgd : DigestInMem s gd)
    (hb : (K_TOP * p.authTopRem * HMSG_T + carry) * 2 ^ mBit 3 1 < MERKLE_RADIX) (hsl : SlotsInMem s gd.pos p)
    (hat : TopSlot s (K_TOP * p.authTopRem * HMSG_T + carry)) (hdp : ∀ l < 4, DpInMem s (dpA l) (htW l) (htV l))
    (hL : NodeRegs s .x9 .x18 .x19 m.1) (hR : NodeRegs s .x20 .x21 .x22 m.2) :
    Sim s (layersTopM pk gd.pos p carry m) 118519 117019 Done := by
  rw [← bind_pure (layersTopM pk gd.pos p carry m)]
  refine Sim.steps (blk v78 (by decide) s hpc trivial) 7 (by decide) (by decide) (n := 118512) (K := 117012) ?_
  set u := v78.res.toState s
  have hm : ∀ a, u.getMem a = s.getMem a := fun _ => rfl
  have fu : Fr pk u := hf.same rfl hm
  have h := HT u pk gd p carry m rfl hp hcarry hb fu.pk fu.ro (sig_keep hsig fun _ _ => rfl) (dg_keep hgd fun _ _ => rfl) (slots_keep hsl fun _ _ => rfl) (top_keep hat fun _ _ => rfl) hdp (fu.ok (by decide)) fu.hi hL hR
  refine Sim.bind (n := 118500) (K := 117000) (n' := 12) (K' := 12)
    (P := fun t ok => match ok with | false => t.pc = PV 85 | true => t.pc = PV 82)
    (SimRun.conseq h le_rfl ?_) ?_
  · rintro t ok c ⟨h4, h5⟩ _
    exact ⟨by cases ok <;> exact h5, h4.1⟩
  · rintro t ok h1
    cases ok with
    | false => exact (fail_run _ h1).mono (by decide) (by decide)
    | true => exact (ok_run _ h1).mono (by decide) (by decide)

/-- Memory where the counting tables go. -/
def Zero (s : MachineState) (b : Nat) : Prop := ∀ a : Word, b ≤ a.toNat → a.toNat < b + 0x18000 → s.getMem a = 0

/-- The two tables. -/
theorem dp_run (HT : HtTopSpec) (s : MachineState) (hpc : s.pc = PV 59) (gd : GoodDigest) (p : ParsedSig) (carry : Nat) (m : Node × Node) (hf : Fr pk s)
    (hp : Encodable p) (hcarry : carry < HMSG_T) (hsig : SigInMem s p) (hgd : DigestInMem s gd)
    (hb : (K_TOP * p.authTopRem * HMSG_T + carry) * 2 ^ mBit 3 1 < MERKLE_RADIX) (hsl : SlotsInMem s gd.pos p)
    (hat : TopSlot s (K_TOP * p.authTopRem * HMSG_T + carry)) (z1 : Zero s 0x10000) (z2 : Zero s 0x28000)
    (hL : NodeRegs s .x10 .x11 .x12 m.1) (hR : NodeRegs s .x13 .x14 .x15 m.2) :
    Sim s (layersTopM pk gd.pos p carry m) 160535 159035 Done := by
  refine Sim.steps (blk v62 (by decide) s hpc trivial) 11 (by decide) (by decide) (n := 160524) (K := 159024) ?_
  set u := v62.res.toState s
  have fu : Fr pk u := hf.same rfl fun _ => rfl
  obtain ⟨t, k, c, hk, hc, hst, ⟨h1, h2, h3⟩, h4⟩ := buildDp_spec codeAt_VF_build_dp0_only u rfl 1 (by decide) z1 rfl rfl rfl rfl
  refine Sim.steps hst 21000 hk hc (n := 139524) (K := 138024) ?_
  replace h3 : MemEqOutside [(0x10000, 0x28000)] u t := h3
  have ft := fu.next (h2 .x2 (by decide)) h3 (by decide) (by decide)
  refine Sim.steps (blk v73 (by decide) t (rpc 70 h1 rfl (by decide)) trivial) 5 (by decide) (by decide) (n := 139519) (K := 138019) ?_
  set v := v73.res.toState t
  have fv : Fr pk v := ft.same rfl fun _ => rfl
  have z2' : Zero v 0x28000 := zero_keep z2 (eqOn (t := t) (s := u) h3 (by decide))
  obtain ⟨w, k', c', hk', hc', hst', ⟨g1, g2, g3⟩, g4⟩ := buildDp_spec codeAt_VF_build_dp0_only v rfl 2 (by decide) z2' rfl rfl rfl rfl
  refine Sim.steps hst' 21000 hk' hc' (n := 118519) (K := 117019) ?_
  replace g3 : MemEqOutside [(0x28000, 0x40000)] v w := g3
  have hu : RegsPreserved (.x1 :: leafClob) u w := fun r hr => (g2 r fun h => hr (.tail _ h)).trans ((show v.getReg r = t.getReg r by
    cases r <;> first | rfl | exact absurd (by decide) hr).trans (h2 r fun h => hr (.tail _ h)))
  have e1 : MemEqOutside [(0x10000, 0x40000)] u w := fun a ha => by
    have := ha _ (List.mem_singleton.mpr rfl)
    exact (g3 a (by simp only [List.mem_singleton, forall_eq]; omega)).trans (h3 a (by simp only [List.mem_singleton, forall_eq]; omega))
  have d1 : DpInMem w 0x10000 43 400 := dp_keep (s := v) h4 (eqOn g3 (by decide)) (by decide) (by decide)
  refine ht_run HT w (rpc 75 g1 rfl (by decide)) gd p carry m (fv.next (g2 .x2 (by decide)) g3 (by decide) (by decide)) hp hcarry (sig_keep (s := u) (sig_keep hsig fun _ _ => rfl) (eqOn e1 (by decide)))
    (dg_keep (s := u) (dg_keep hgd fun _ _ => rfl) (eqOn e1 (by decide))) hb (slots_keep (s := u) (slots_keep hsl fun _ _ => rfl) (eqOn e1 (by decide))) (top_keep (s := u) (top_keep hat fun _ _ => rfl) (eqOn e1 (by decide)))
    (fun l hl => ?_) ?_ ?_
  · rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl
    exacts [dpInMem_mono g4 (by decide), d1, g4, d1]
  · exact ⟨(hu .x9 (by decide)).trans hL.1, (hu .x18 (by decide)).trans hL.2.1, (hu .x19 (by decide)).trans hL.2.2⟩
  · exact ⟨(hu .x20 (by decide)).trans hR.1, (hu .x21 (by decide)).trans hR.2.1, (hu .x22 (by decide)).trans hR.2.2⟩

end ShrincsGolfCandidate.S2769.Machine.VerifyTopP
