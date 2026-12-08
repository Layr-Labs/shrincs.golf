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

/-- The program stands at an exit call with answer `ok`. -/
def Done (t : MachineState) (ok : Bool) : Prop :=
  fetch verifyImage t = some (.base .ECALL) ∧ t.getReg .x5 = 1#64 ∧ t.getReg .x10 = if ok then 0#64 else 1#64

theorem ecall_at (k : Nat) (h : CODE_vf_start[k]? = some 0x00000073#32) (t : MachineState) (hpc : t.pc = PV k) :
    fetch verifyImage t = some (.base .ECALL) := by
  rw [CodeAt.fetch_at codeAt_VF_vf_start k _ h t hpc, decode_ecall]

theorem fail_run (s : MachineState) (hpc : s.pc = PV 68) : Sim s (pure false) 2 2 Done :=
  Sim.steps (blk v87 (by decide) s hpc trivial) 2 (by decide) (by decide) (Sim.pure ⟨ecall_at 70 rfl _ rfl, rfl, rfl⟩)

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

theorem cmp_run (s : MachineState) (hpc : s.pc = PV 58) (raw : BitVec 256) (pk : PublicKey) (hh : HoutAt s raw) (hk : PkInMem s pk) :
    Sim s (pure (pkRootOf raw == pk)) 11 11 Done := by
  have e0 : s.getMem 4160#64 = raw.extractLsb' 0 64 := hh 0 (by decide)
  have e1 : s.getMem 4168#64 = raw.extractLsb' 64 64 := hh 1 (by decide)
  have p1 : (v76.res.toState s).pc = if (s.getMem 4160#64 != s.getMem 32#64) then PV 68 else PV 62 := rfl
  rw [e0, hk.1] at p1
  rw [beq_two]
  refine Sim.steps (blk v76 (by decide) s hpc trivial) 5 (by decide) (by decide) (n := 6) (K := 6) ?_
  by_cases h0 : raw.extractLsb' 0 64 = pk.extractLsb' 0 64
  · rw [if_neg (by simp [h0])] at p1
    have p2 : (v81.res.toState (v76.res.toState s)).pc = if (s.getMem 4168#64 != s.getMem 40#64) then PV 68 else PV 65 := rfl
    rw [e1, hk.2] at p2
    refine Sim.steps (blk v81 (by decide) _ p1 (show accessValid 4168#64 8 = true by decide)) 3 (by decide) (by decide) (n := 3) (K := 3) ?_
    by_cases h1 : raw.extractLsb' 64 64 = pk.extractLsb' 64 64
    · rw [if_neg (by simp [h1])] at p2
      refine (Sim.steps (blk v84 (by decide) _ p2 trivial) 2 (by decide) (by decide) (Sim.pure ⟨ecall_at 67 rfl _ rfl, rfl, ?_⟩)).mono (by decide) (by decide)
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

/-- `ht_verify` and the comparison with the public key. The two nodes are where `bgs_verify` left them. -/
theorem ht_run (s : MachineState) (hpc : s.pc = PV 56) (gd : GoodDigest) (p : ParsedSig) (top : Node) (m : Node × Node) (hf : Fr pk s)
    (hp : Encodable p) (hsig : SigInMem s p) (hgd : DigestInMem s gd) (hat : NodeAt s ADDR_AUTH_TOP top) (hdp : ∀ l < 4, DpInMem s (dpA l) (htW l) (htV l))
    (hL : NodeRegs s .x10 .x11 .x12 m.1) (hR : NodeRegs s .x13 .x14 .x15 m.2) :
    Sim s (layersM gd.pos p top 3 0 m >>= fun o => pure (final pk o)) 112019 110019 Done := by
  refine Sim.steps (blk v68 (by decide) s hpc trivial) 7 (by decide) (by decide) (n := 112012) (K := 110012) ?_
  set u := v68.res.toState s
  have hm : ∀ a, u.getMem a = s.getMem a := fun _ => rfl
  have fu : Fr pk u := hf.same rfl hm
  have h := htVerify_spec u rfl gd p top m hp fu.ro (sig_keep hsig fun _ _ => rfl) (dg_keep hgd fun _ _ => rfl) hat hdp (fu.ok (by decide)) fu.hi hL hR
  refine Sim.bind (n := 112000) (K := 110000) (n' := 12) (K' := 12)
    (P := fun t r => t.pc = PV 57 ∧ Fr pk t ∧ match r with | none => t.getReg .x10 = 0#64 | some raw => t.getReg .x10 = 1#64 ∧ HoutAt t raw)
    (SimRun.conseq h le_rfl ?_) ?_
  · rintro t r c ⟨⟨h1, h2, h3⟩, h4, h5⟩ _
    rw [fu.stk] at h3
    exact ⟨⟨rpc 57 h1 rfl (by decide), fu.next (h2 .x2 (by decide)) h3 (by decide) (by decide), h5⟩, h4.1⟩
  · rintro t r ⟨h1, h2, h3⟩
    have p1 : (v75.res.toState t).pc = if (t.getReg .x10 == 0#64) then PV 68 else PV 58 := rfl
    refine Sim.steps (blk v75 (by decide) t h1 trivial) 1 (by decide) (by decide) (n := 11) (K := 11) ?_
    cases r with
    | none =>
      rw [h3, if_pos (by decide)] at p1
      exact (fail_run _ p1).mono (by decide) (by decide)
    | some raw =>
      rw [h3.1, if_neg (by decide)] at p1
      exact cmp_run _ p1 raw pk h3.2 h2.pk

/-- `bgs_verify`, with the two tables already built: it leaves them alone, and its two nodes go to `ht_verify` as they are. -/
theorem bgs_run (s : MachineState) (hpc : s.pc = PV 55) (gd : GoodDigest) (p : ParsedSig) (top : Node) (hf : Fr pk s)
    (hp : Encodable p) (hsig : SigInMem s p) (hgd : DigestInMem s gd) (hat : NodeAt s ADDR_AUTH_TOP top) (hdp : ∀ l < 4, DpInMem s (dpA l) (htW l) (htV l)) :
    Sim s (ftsVerifyM gd p >>= fun m => layersM gd.pos p top 3 0 m >>= fun o => pure (final pk o)) 143020 140020 Done := by
  refine Sim.steps (blk v67 (by decide) s hpc trivial) 1 (by decide) (by decide) (n := 143019) (K := 140019) ?_
  set u := v67.res.toState s
  have fu : Fr pk u := hf.same rfl fun _ => rfl
  have su : SigInMem u p := sig_keep hsig fun _ _ => rfl
  have du : DigestInMem u gd := dg_keep hgd fun _ _ => rfl
  have au : NodeAt u (BitVec.ofNat 64 0x3520) top := hat
  have hdu : ∀ l < 4, DpInMem u (dpA l) (htW l) (htV l) := hdp
  have h := bgsVerify_spec u rfl gd p fu.ro su du (fu.ok (by decide)) fu.hi
  refine Sim.bind (n := 31000) (K := 30000) (n' := 112019) (K' := 110019)
    (P := fun t r => t.pc = PV 56 ∧ t.getReg .x2 = u.getReg .x2 ∧ MemEqOutside [(0x1000, 0x1060), (0x1240, 0x1260), (RODATA_LO - 144, RODATA_LO)] u t ∧
      NodeRegs t .x10 .x11 .x12 r.1 ∧ NodeRegs t .x13 .x14 .x15 r.2)
    (SimRun.conseq h le_rfl ?_) ?_
  · rintro t r c ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ _
    rw [fu.stk] at h3
    exact ⟨⟨rpc 56 h1 rfl (by decide), h2 .x2 (by decide), h3, h4, h5⟩, h6.1⟩
  · rintro t r ⟨h1, h2, h3, h4, h5⟩
    have d0 : DpInMem t 0x28000 55 430 := dp_keep (s := u) (hdu 0 (by decide)) (eqOn h3 (by decide)) (by decide) (by decide)
    have d1 : DpInMem t 0x10000 43 389 := dp_keep (s := u) (hdu 1 (by decide)) (eqOn h3 (by decide)) (by decide) (by decide)
    refine ht_run t h1 gd p top r (fu.next h2 h3 (by decide) (by decide)) hp (sig_keep su (eqOn h3 (by decide))) (dg_keep du (eqOn h3 (by decide)))
      (node_keep (rs := atR) au (eqOn h3 (by decide)) (by decide) (by decide)) (fun l hl => ?_) h4 h5
    rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl
    exacts [d0, d1, d0, d1]

/-- Memory where the counting tables go. -/
def Zero (s : MachineState) (b : Nat) : Prop := ∀ a : Word, b ≤ a.toNat → a.toNat < b + 0x18000 → s.getMem a = 0

/-- The two tables, then `bgs_verify`. -/
theorem dp_run (s : MachineState) (hpc : s.pc = PV 45) (gd : GoodDigest) (p : ParsedSig) (top : Node) (hf : Fr pk s)
    (hp : Encodable p) (hsig : SigInMem s p) (hgd : DigestInMem s gd) (hat : NodeAt s ADDR_AUTH_TOP top) (z1 : Zero s 0x10000) (z2 : Zero s 0x28000) :
    Sim s (ftsVerifyM gd p >>= fun m => layersM gd.pos p top 3 0 m >>= fun o => pure (final pk o)) 185030 182030 Done := by
  refine Sim.steps (blk v52 (by decide) s hpc trivial) 5 (by decide) (by decide) (n := 185025) (K := 182025) ?_
  set u := v52.res.toState s
  have fu : Fr pk u := hf.same rfl fun _ => rfl
  obtain ⟨t, k, c, hk, hc, hst, ⟨h1, h2, h3⟩, h4⟩ := buildDp_spec codeAt_VF_build_dp0_only u rfl 1 (by decide) z1 rfl rfl rfl rfl
  refine Sim.steps hst 21000 hk hc (n := 164025) (K := 161025) ?_
  replace h3 : MemEqOutside [(0x10000, 0x28000)] u t := h3
  have ft := fu.next (h2 .x2 (by decide)) h3 (by decide) (by decide)
  refine Sim.steps (blk v63 (by decide) t (rpc 50 h1 rfl (by decide)) trivial) 5 (by decide) (by decide) (n := 164020) (K := 161020) ?_
  set v := v63.res.toState t
  have fv : Fr pk v := ft.same rfl fun _ => rfl
  have z2' : Zero v 0x28000 := zero_keep z2 (eqOn (t := t) (s := u) h3 (by decide))
  obtain ⟨w, k', c', hk', hc', hst', ⟨g1, g2, g3⟩, g4⟩ := buildDp_spec codeAt_VF_build_dp0_only v rfl 0 (by decide) z2' rfl rfl rfl rfl
  refine Sim.steps hst' 21000 hk' hc' (n := 143020) (K := 140020) ?_
  replace g3 : MemEqOutside [(0x28000, 0x40000)] v w := g3
  have e1 : MemEqOutside [(0x10000, 0x40000)] u w := fun a ha => by
    have := ha _ (List.mem_singleton.mpr rfl)
    exact (g3 a (by simp only [List.mem_singleton, forall_eq]; omega)).trans (h3 a (by simp only [List.mem_singleton, forall_eq]; omega))
  have d1 : DpInMem w 0x10000 43 389 := dp_keep (s := v) h4 (eqOn g3 (by decide)) (by decide) (by decide)
  refine bgs_run w (rpc 55 g1 rfl (by decide)) gd p top (fv.next (g2 .x2 (by decide)) g3 (by decide) (by decide)) hp (sig_keep (s := u) (sig_keep hsig fun _ _ => rfl) (eqOn e1 (by decide)))
    (dg_keep (s := u) (dg_keep hgd fun _ _ => rfl) (eqOn e1 (by decide))) (node_keep (s := u) (a := 0x3520) (rs := atR) hat (eqOn e1 (by decide)) (by decide) (by decide))
    (fun l hl => ?_)
  rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl
  exacts [g4, d1, g4, d1]

end ShrincsGolfCandidate.S2795.Machine.VerifyTopP
