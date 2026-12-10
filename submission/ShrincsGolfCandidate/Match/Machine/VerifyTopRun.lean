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
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Img hiding CODE_bgs_verify CODE_run_chain CODE_hash_merge_m CODE_hout_nodem CODE_hout_node_c1 CODE_unrank_cw CODE_check_hmsg CODE_decode_hmsg_fields CODE_unrank_wots CODE_unpack_sig CODE_ht_verify
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

/-- The program stands at an exit call with answer `ok`. -/
def Done (t : MachineState) (ok : Bool) : Prop :=
  fetch verifyImage t = some (.base .ECALL) ∧ t.getReg .x5 = 1#64 ∧ t.getReg .x10 = if ok then 0#64 else 1#64

theorem ecall_at (k : Nat) (h : CODE_vf_start[k]? = some 0x00000073#32) (t : MachineState) (hpc : t.pc = PV k) :
    fetch verifyImage t = some (.base .ECALL) := by
  rw [CodeAt.fetch_at codeAt_VF_vf_start k _ h t hpc, decode_ecall]

theorem fail_run (s : MachineState) (hpc : s.pc = PV 91) : Sim s (pure false) 2 2 Done :=
  Sim.steps (blk v91 (by decide) s hpc trivial) 2 (by decide) (by decide) (Sim.pure ⟨ecall_at 93 rfl _ rfl, rfl, rfl⟩)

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

theorem cmp_run (s : MachineState) (hpc : s.pc = PV 82) (hgp : s.getReg .x3 = 0x1000#64) (raw : PublicKey) (pk : PublicKey) (hh : KeyAt s raw) (hk : PkInMem s pk) :
    Sim s (pure (raw == pk)) 11 11 Done := by
  have e0 : s.getMem 4160#64 = raw.extractLsb' 0 64 := hh.1
  have e1 : s.getMem 4168#64 = raw.extractLsb' 64 64 := hh.2
  have g0 : s.getReg .x3 + 64#64 = 4160#64 := by rw [hgp]; rfl
  have g8 : s.getReg .x3 + 64#64 + 8#64 = 4168#64 := by rw [hgp]; rfl
  have p1 : (v82.res.toState s).pc = if (s.getMem 4160#64 != s.getMem 32#64) then PV 91 else PV 86 := by
    simp only [Result.toState_pc, v82.res, E.eval, BinOp.eval, CmpOp.eval, g0]; rfl
  rw [e0, hk.1] at p1
  refine Sim.steps (blk v82 (by decide) s hpc (by simp only [Result.obligs, v82.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, g0]; decide)) 5 (by decide) (by decide) (n := 6) (K := 6) ?_
  rw [beq_two]
  by_cases h0 : raw.extractLsb' 0 64 = pk.extractLsb' 0 64
  · rw [if_neg (by simp [h0])] at p1
    have p2 : (v86.res.toState (v82.res.toState s)).pc = if (s.getMem 4168#64 != s.getMem 40#64) then PV 91 else PV 89 := by
      simp only [Result.toState_pc, v86.res, Result.toState_getReg, Result.toState_getMem, v82.res, RegFile.get, memEval, E.eval, BinOp.eval, CmpOp.eval, g8]; rfl
    rw [e1, hk.2] at p2
    refine Sim.steps (blk v86 (by decide) _ p1 (by simp only [Result.obligs, v86.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, Result.toState_getReg, v82.res, RegFile.get, BinOp.eval, g8]; decide)) 3 (by decide) (by decide) (n := 3) (K := 3) ?_
    by_cases h1 : raw.extractLsb' 64 64 = pk.extractLsb' 64 64
    · rw [if_neg (by simp [h1])] at p2
      have s89 := blk v89 (by decide) _ p2 trivial
      have s92 := blk v92 (by decide) (v89.res.toState (v86.res.toState (v82.res.toState s))) rfl trivial
      refine (Sim.steps (s89.trans s92) 3 (by decide) (by decide) (Sim.pure ⟨ecall_at 93 rfl _ rfl, rfl, ?_⟩)).mono (by decide) (by decide)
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
  x2 : s.getReg .x2 = BitVec.ofNat 64 RODATA_LO
  x3 : s.getReg .x3 = 0x1000#64
  x4 : s.getReg .x4 = 0x2000#64
  ro : RodataAt s
  pk : PkInMem s pk

variable {pk : PublicKey}

theorem Fr.next {s t : MachineState} (h : Fr pk s) (h2 : t.getReg .x2 = s.getReg .x2) (h3 : t.getReg .x3 = s.getReg .x3) (h4 : t.getReg .x4 = s.getReg .x4)
    {ws : List (Nat × Nat)} (hm : MemEqOutside ws s t) (d : disj roR ws = true) (d' : disj ioR ws = true) : Fr pk t :=
  ⟨h2.trans h.x2, h3.trans h.x3, h4.trans h.x4, ro_keep h.ro (eqOn hm d), pk_keep h.pk (eqOn hm d')⟩
theorem Fr.same {s t : MachineState} (h : Fr pk s) (h2 : t.getReg .x2 = s.getReg .x2) (h3 : t.getReg .x3 = s.getReg .x3) (h4 : t.getReg .x4 = s.getReg .x4)
    (hm : ∀ a, t.getMem a = s.getMem a) : Fr pk t :=
  h.next h2 h3 h4 (ws := []) (fun a _ => hm a) rfl rfl
theorem Fr.stk {s : MachineState} (h : Fr pk s) (n : Nat) : stk s n = (RODATA_LO - n, RODATA_LO) := by
  unfold S2795.Machine.Specs.stk; rw [h.x2]; rfl
theorem Fr.ok {s : MachineState} (h : Fr pk s) {n : Nat} (hn : n ≤ 300) : StackOK s n := by
  unfold StackOK; rw [h.x2, bv_ofNat_toNat_of_lt (by decide)]
  refine ⟨by decide, ?_, by decide⟩
  unfold RODATA_LO; omega
theorem Fr.hi {s : MachineState} (h : Fr pk s) : (s.getReg .x2).toNat ≤ RODATA_LO := by rw [h.x2]; decide

/-- `ht_verify` and the comparison with the public key. -/
theorem ht_run (HT : HtTopSpecGp) (s : MachineState) (hpc : s.pc = PV 74) (gd : GoodDigest) (p : ParsedSig) (carry : Nat) (m : Node × Node) (hf : Fr pk s)
    (hp : Encodable p) (hcarry : carry < HMSG_T) (hsig : SigInMem s p) (hgd : DigestInMem s gd)
    (hb : (K_TOP * p.authTopRem * HMSG_T + carry) * 2 ^ mBit 3 1 < MERKLE_RADIX) (hsl : SlotsInMem s gd.pos p)
    (hat : TopSlot s (K_TOP * p.authTopRem * HMSG_T + carry)) (hdp : ∀ l < 4, DpInMem s (dpA l) (htW l) (htV l))
    (hL : NodeRegs s .x9 .x18 .x19 m.1) (hR : NodeRegs s .x20 .x21 .x22 m.2) :
    Sim s (layersTopM pk gd.pos p carry m) 118519 116019 Done := by
  rw [← bind_pure (layersTopM pk gd.pos p carry m)]
  refine Sim.steps (blk v74 (by decide) s hpc trivial) 7 (by decide) (by decide) (n := 118512) (K := 116012) ?_
  set u := v74.res.toState s
  have hm : ∀ a, u.getMem a = s.getMem a := fun _ => rfl
  have fu : Fr pk u := hf.same rfl rfl rfl hm
  have h := HT u pk gd p carry m rfl fu.x3 fu.x4 hp hcarry hb fu.pk fu.ro (sig_keep hsig fun _ _ => rfl) (dg_keep hgd fun _ _ => rfl) (slots_keep hsl fun _ _ => rfl) (top_keep hat fun _ _ => rfl) hdp (fu.ok (by decide)) fu.hi hL hR
  refine Sim.bind (n := 118500) (K := 116000) (n' := 12) (K' := 12)
    (P := fun t ok => t.pc = PV 81 ∧ Fr pk t ∧ match ok with | false => t.getReg .x10 = 0#64 | true => t.getReg .x10 = 1#64 ∧ KeyAt t pk)
    (SimRun.conseq h le_rfl ?_) ?_
  · rintro t ok c ⟨⟨h1, h2, h3⟩, h4, h5⟩ _
    rw [fu.stk] at h3
    exact ⟨⟨rpc 81 h1 rfl (by decide), fu.next (h2 .x2 (by decide)) (h2 .x3 (by decide)) (h2 .x4 (by decide)) h3 (by decide) (by decide), h5⟩, h4.1⟩
  · rintro t ok ⟨h1, h2, h3⟩
    have p1 : (v81.res.toState t).pc = if (t.getReg .x10 == 0#64) then PV 91 else PV 82 := rfl
    refine Sim.steps (blk v81 (by decide) t h1 trivial) 1 (by decide) (by decide) (n := 11) (K := 11) ?_
    cases ok with
    | false =>
      rw [h3, if_pos (by decide)] at p1
      exact (fail_run _ p1).mono (by decide) (by decide)
    | true =>
      rw [h3.1, if_neg (by decide)] at p1
      simpa only [beq_self_eq_true] using cmp_run _ p1 h2.x3 pk pk h3.2 h2.pk

/-- Memory where the counting tables go. -/
def Zero (s : MachineState) (b : Nat) : Prop := ∀ a : Word, b ≤ a.toNat → a.toNat < b + 0x18000 → s.getMem a = 0

/-- The two tables. -/
theorem dp_run (HT : HtTopSpecGp) (s : MachineState) (hpc : s.pc = PV 58) (gd : GoodDigest) (p : ParsedSig) (carry : Nat) (m : Node × Node) (hf : Fr pk s)
    (hp : Encodable p) (hcarry : carry < HMSG_T) (hsig : SigInMem s p) (hgd : DigestInMem s gd)
    (hb : (K_TOP * p.authTopRem * HMSG_T + carry) * 2 ^ mBit 3 1 < MERKLE_RADIX) (hsl : SlotsInMem s gd.pos p)
    (hat : TopSlot s (K_TOP * p.authTopRem * HMSG_T + carry)) (z1 : Zero s 0x10000) (z2 : Zero s 0x28000)
    (hL : NodeRegs s .x10 .x11 .x12 m.1) (hR : NodeRegs s .x13 .x14 .x15 m.2) :
    Sim s (layersTopM pk gd.pos p carry m) 160535 158035 Done := by
  refine Sim.steps (blk v58 (by decide) s hpc trivial) 11 (by decide) (by decide) (n := 160524) (K := 158024) ?_
  set u := v58.res.toState s
  have fu : Fr pk u := hf.same rfl rfl rfl fun _ => rfl
  obtain ⟨t, k, c, hk, hc, hst, ⟨h1, h2, h3⟩, h4⟩ := buildDp_spec codeAt_VF_build_dp0_only u rfl 1 (by decide) z1 rfl rfl rfl rfl
  refine Sim.steps hst 21000 hk hc (n := 139524) (K := 137024) ?_
  replace h3 : MemEqOutside [(0x10000, 0x28000)] u t := h3
  have ft := fu.next (h2 .x2 (by decide)) (h2 .x3 (by decide)) (h2 .x4 (by decide)) h3 (by decide) (by decide)
  refine Sim.steps (blk v69 (by decide) t (rpc 69 h1 rfl (by decide)) trivial) 5 (by decide) (by decide) (n := 139519) (K := 137019) ?_
  set v := v69.res.toState t
  have fv : Fr pk v := ft.same rfl rfl rfl fun _ => rfl
  have z2' : Zero v 0x28000 := zero_keep z2 (eqOn (t := t) (s := u) h3 (by decide))
  obtain ⟨w, k', c', hk', hc', hst', ⟨g1, g2, g3⟩, g4⟩ := buildDp_spec codeAt_VF_build_dp0_only v rfl 2 (by decide) z2' rfl rfl rfl rfl
  refine Sim.steps hst' 21000 hk' hc' (n := 118519) (K := 116019) ?_
  replace g3 : MemEqOutside [(0x28000, 0x40000)] v w := g3
  have hu : RegsPreserved (.x1 :: leafClob) u w := fun r hr => (g2 r fun h => hr (.tail _ h)).trans ((show v.getReg r = t.getReg r by
    cases r <;> first | rfl | exact absurd (by decide) hr).trans (h2 r fun h => hr (.tail _ h)))
  have e1 : MemEqOutside [(0x10000, 0x40000)] u w := fun a ha => by
    have := ha _ (List.mem_singleton.mpr rfl)
    exact (g3 a (by simp only [List.mem_singleton, forall_eq]; omega)).trans (h3 a (by simp only [List.mem_singleton, forall_eq]; omega))
  have d1 : DpInMem w 0x10000 43 400 := dp_keep (s := v) h4 (eqOn g3 (by decide)) (by decide) (by decide)
  refine ht_run HT w (rpc 74 g1 rfl (by decide)) gd p carry m (fv.next (g2 .x2 (by decide)) (g2 .x3 (by decide)) (g2 .x4 (by decide)) g3 (by decide) (by decide)) hp hcarry (sig_keep (s := u) (sig_keep hsig fun _ _ => rfl) (eqOn e1 (by decide)))
    (dg_keep (s := u) (dg_keep hgd fun _ _ => rfl) (eqOn e1 (by decide))) hb (slots_keep (s := u) (slots_keep hsl fun _ _ => rfl) (eqOn e1 (by decide))) (top_keep (s := u) (top_keep hat fun _ _ => rfl) (eqOn e1 (by decide)))
    (fun l hl => ?_) ?_ ?_
  · rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl
    exacts [dpInMem_mono g4 (by decide), d1, g4, d1]
  · exact ⟨(hu .x9 (by decide)).trans hL.1, (hu .x18 (by decide)).trans hL.2.1, (hu .x19 (by decide)).trans hL.2.2⟩
  · exact ⟨(hu .x20 (by decide)).trans hR.1, (hu .x21 (by decide)).trans hR.2.1, (hu .x22 (by decide)).trans hR.2.2⟩

end ShrincsGolfCandidate.S2769.Machine.VerifyTopP
