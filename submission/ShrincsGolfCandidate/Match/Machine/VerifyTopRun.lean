import ShrincsGolfCandidate.Match.Machine.VerifyTopBase
import ShrincsGolfCandidate.Match.Machine.Dig
import ShrincsGolfCandidate.Match.Machine.WotsDp
import ShrincsGolfCandidate.Match.Bind2Codec

/-!
S=2,758 constants (HI_A 135, HMSG_T 108,200, sig layout) follow altantosun's submission dc167b73 (PR #790).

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

theorem fail_run (s : MachineState) (hpc : s.pc = PV 56) : Sim s (pure false) 2 2 Done :=
  Sim.steps (blk v97 (by decide) s hpc trivial) 2 (by decide) (by decide) (Sim.pure ⟨ecall_at 58 rfl _ rfl, rfl, rfl⟩)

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

theorem cmp_run (s : MachineState) (hpc : s.pc = PV 49) (h3 : s.getReg .x3 = 0x1000#64) (raw : PublicKey) (pk : PublicKey) (hh : KeyAt s raw) (hk : PkInMem s pk) :
    Sim s (pure (raw == pk)) 11 11 Done := by
  have e0 : s.getMem 4160#64 = raw.extractLsb' 0 64 := hh.1
  have e1 : s.getMem 4168#64 = raw.extractLsb' 64 64 := hh.2
  have p1 : (v86.res.toState s).pc = if (s.getMem 4160#64 != s.getMem 32#64) then PV 56 else PV 52 := rfl
  rw [e0, hk.1] at p1
  rw [beq_two]
  refine Sim.steps (blkG3 v86 (by decide) s hpc h3 trivial) 5 (by decide) (by decide) (n := 6) (K := 6) ?_
  by_cases h0 : raw.extractLsb' 0 64 = pk.extractLsb' 0 64
  · rw [if_neg (by simp [h0])] at p1
    have p2 : (v91.res.toState (v86.res.toState s)).pc = if (s.getMem 4168#64 - s.getMem 40#64 == 0#64) then PV 57 else PV 56 := rfl
    have x2 : (v91.res.toState (v86.res.toState s)).getReg .x10 = s.getMem 4168#64 - s.getMem 40#64 := rfl
    rw [e1, hk.2] at p2 x2
    have g3 : (v86.res.toState s).getReg .x3 = 0x1000#64 := rfl
    refine Sim.steps (blkG3 v91 (by decide) _ p1 g3 (by first | trivial | simp [Result.obligs, v91.res, Oblig.all] | decide)) 4 (by decide) (by decide) (n := 2) (K := 2) ?_
    by_cases h1 : raw.extractLsb' 64 64 = pk.extractLsb' 64 64
    · rw [h1, BitVec.sub_self] at p2 x2
      rw [if_pos (show (0#64 == 0#64) = true from rfl)] at p2
      refine (Sim.steps (blk v94 (by decide) _ p2 trivial) 1 (by decide) (by decide) (Sim.pure ⟨ecall_at 58 rfl _ rfl, rfl, ?_⟩)).mono (by decide) (by decide)
      rw [decide_eq_true h0, decide_eq_true h1]; exact x2
    · rw [if_neg (by simp only [beq_iff_eq]; intro hc; exact h1 (by bv_omega))] at p2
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
  x2 : s.getReg .x2 = 0xffe000#64
  ro : RodataAt s
  pk : PkInMem s pk
  mt : CodeW.Dig.M.MidTabAt s

variable {pk : PublicKey}

theorem Fr.next {s t : MachineState} (h : Fr pk s) (h2 : t.getReg .x2 = s.getReg .x2) {ws : List (Nat × Nat)} (hm : MemEqOutside ws s t)
    (d : disj roR ws = true) (d' : disj ioR ws = true) : Fr pk t :=
  ⟨h2.trans h.x2, ro_keep h.ro (eqOn hm d), pk_keep h.pk (eqOn hm d'), mt_keep h.mt (eqOn hm d)⟩
theorem Fr.same {s t : MachineState} (h : Fr pk s) (h2 : t.getReg .x2 = s.getReg .x2) (hm : ∀ a, t.getMem a = s.getMem a) : Fr pk t :=
  h.next h2 (ws := []) (fun a _ => hm a) rfl rfl
theorem Fr.stk {s : MachineState} (h : Fr pk s) (n : Nat) : stk s n = (0xffe000 - n, 0xffe000) := by
  unfold S2795.Machine.Specs.stk; rw [h.x2]; rfl
theorem Fr.ok {s : MachineState} (h : Fr pk s) {n : Nat} (hn : n ≤ 300) : StackOK s n := by
  unfold StackOK; rw [h.x2, bv_ofNat_toNat_of_lt (by decide)]
  refine ⟨by decide, ?_, by decide⟩
  omega
theorem Fr.hi {s : MachineState} (h : Fr pk s) : (s.getReg .x2).toNat ≤ RODATA_LO := by rw [h.x2]; decide

/-- Answer after the four layers. -/
def final (pk : PublicKey) (o : Option PublicKey) : Bool := match o with | none => false | some k => k == pk

/-- `ht_verify` and the comparison with the public key. `bgs_verify` runs into it, the two nodes where it left them; it leaves for
the comparison or for the failing exit by itself. -/
theorem ht_run (HT : HtSpec) (s : MachineState) (hpc : s.pc = VF_PC_ht_verify) (gd : GoodDigest) (p : ParsedSig) (top : Nat) (m : Node × Node) (hf : Fr pk s)
    (hp : Encodable p) (hsig : SigInMem s p) (hgd : DigMem s gd) (hb : top * 2 ^ mBit 3 1 < MERKLE_RADIX) (hsl : SlotsInMem s gd.pos p) (hat : TopSlot s top) (hdp : ∀ l < 4, DpInMem s (dpA l) (htW l) (htV l))
    (h22 : s.getReg .x22 = 0x30a0#64) (hL : NodeAt s (s.getReg .x2 + 18446744073709551560#64) m.1) (hR : NodeAt s (s.getReg .x2 + 18446744073709551584#64) m.2) (hx3 : s.getReg .x3 = 0x1000#64) :
    Sim s (layersM gd.pos p top 3 0 m >>= fun o => pure (final pk o)) 105019 103019 Done := by
  have h := HT s gd p top m hpc hp hb hf.ro hsig hgd hsl hat hdp (hf.ok (by decide)) hf.hi h22 hL hR hx3
  refine Sim.mono (n := 105011) (K := 103011) ?_ (by decide) (by decide)
  refine Sim.bind (n := 105000) (K := 103000) (n' := 11) (K' := 11)
    (P := fun t r => match r with | none => t.pc = PV 56 | some raw => t.pc = PV 49 ∧ PkInMem t pk ∧ KeyAt t raw ∧ t.getReg .x3 = 0x1000#64)
    (SimRun.conseq h le_rfl ?_) ?_
  · rintro t r c ⟨⟨hG, h3⟩, h4, h5⟩ _
    rw [hf.stk] at h3
    refine ⟨?_, h4.1⟩
    cases r with
    | none => exact Eq.trans h5 (by decide)
    | some raw => exact ⟨Eq.trans h5.1 (by decide), pk_keep hf.pk (eqOn h3 (by decide)), h5.2, (hG .x3 (by decide)).trans hx3⟩
  · rintro t r h3
    cases r with
    | none => exact (fail_run _ h3).mono (by decide) (by decide)
    | some raw => exact cmp_run _ h3.1 h3.2.2.2 raw pk h3.2.2.1 h3.2.1

/-- Memory where the counting tables go. -/
def Zero (s : MachineState) (b : Nat) : Prop := ∀ a : Word, b ≤ a.toNat → a.toNat < b + 0x18000 → s.getMem a = 0

/-- `bgs_verify`, with the two tables already built: it leaves them alone and runs into `ht_verify`, its two nodes as they are. -/
theorem bgs_run (HT : HtSpec) (s : MachineState) (hpc : s.pc = PV 48) (gd : GoodDigest) (p : ParsedSig) (top : Nat) (hf : Fr pk s)
    (hp : Encodable p) (hsig : SigInMem s p) (hgd : DigMem s gd) (hb : top * 2 ^ mBit 3 1 < MERKLE_RADIX) (hsl : SlotsInMem s gd.pos p) (hat : TopSlot s top)
    (hdp : ∀ l < 4, DpInMem s (dpA l) (htW l) (htV l)) (k3 : s.getReg .x3 = 0x1000#64) :
    Sim s (ftsVerifyM gd p >>= fun m => layersM gd.pos p top 3 0 m >>= fun o => pure (final pk o)) 132020 129020 Done := by
  refine Sim.steps (blk v61 (by decide) s hpc trivial) 1 (by decide) (by decide) (n := 132019) (K := 129019) ?_
  have ku : (v61.res.toState s).getReg .x3 = 0x1000#64 := k3
  set u := v61.res.toState s
  have fu : Fr pk u := hf.same rfl fun _ => rfl
  have su : SigInMem u p := sig_keep hsig fun _ _ => rfl
  have du : DigMem u gd := dg_keep hgd fun _ _ => rfl
  have lu : SlotsInMem u gd.pos p := slots_keep hsl fun _ _ => rfl
  have au : TopSlot u top := top_keep hat fun _ _ => rfl
  have hdu : ∀ l < 4, DpInMem u (dpA l) (htW l) (htV l) := hdp
  have hn : p.non 4 < 128 := by
    rw [ParsedSig.non, dif_pos (by decide)]; exact lt_trans (hp.2.1 4) (by decide)
  have h := bgsVerify_spec u rfl gd p fu.ro su du lu hp.2.2.2.2.2.2 hn (fu.ok (by decide)) fu.hi ku
  refine Sim.bind (n := 27000) (K := 26000) (n' := 105019) (K' := 103019)
    (P := fun t r => t.pc = VF_PC_ht_verify ∧ t.getReg .x2 = u.getReg .x2 ∧ MemEqOutside [(0x1000, 0x1060), (0x1240, 0x1260), (0xffe000 - 144, 0xffe000)] u t ∧
      NodeAt t (t.getReg .x2 + 18446744073709551560#64) r.1 ∧ NodeAt t (t.getReg .x2 + 18446744073709551584#64) r.2 ∧ t.getReg .x22 = 0x30a0#64 ∧ t.getReg .x3 = 0x1000#64)
    (SimRun.conseq h le_rfl ?_) ?_
  · rintro t r c ⟨⟨h1, h2, h3, h7, h8⟩, h4, h5, h6⟩ _
    rw [fu.stk] at h3
    exact ⟨⟨h1, h2 .x2 (by decide), h3, h4, h5, h7, h8⟩, h6.1⟩
  · rintro t r ⟨h1, h2, h3, h4, h5, h22, hx3⟩
    have d0 : DpInMem t 0x28000 54 444 := dp_keep (s := u) (hdu 0 (by decide)) (eqOn h3 (by decide)) (by decide) (by decide)
    have d1 : DpInMem t 0x10000 43 400 := dp_keep (s := u) (hdu 1 (by decide)) (eqOn h3 (by decide)) (by decide) (by decide)
    refine ht_run HT t h1 gd p top r (fu.next h2 h3 (by decide) (by decide)) hp (sig_keep su (eqOn h3 (by decide))) (dg_keep du (eqOn h3 (by decide)))
      hb (slots_keep lu (eqOn h3 (by decide))) (top_keep au (eqOn h3 (by decide))) (fun l hl => ?_) h22 h4 h5 hx3
    rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl
    exacts [d0, d1, d0, fun k hk x hx => d1 k hk x (by change x ≤ 399 at hx; omega)]

/-- The two tables, then `bgs_verify`. -/
theorem dp_run (HT : HtSpec) (s : MachineState) (hpc : s.pc = PV 39) (gd : GoodDigest) (p : ParsedSig) (top : Nat) (hf : Fr pk s)
    (hp : Encodable p) (hsig : SigInMem s p) (hgd : DigMem s gd) (hb : top * 2 ^ mBit 3 1 < MERKLE_RADIX) (hsl : SlotsInMem s gd.pos p) (hat : TopSlot s top)
    (z1 : Zero s 0x10000) (z2 : Zero s 0x28000) (k3 : s.getReg .x3 = 0x1000#64) :
    Sim s (ftsVerifyM gd p >>= fun m => layersM gd.pos p top 3 0 m >>= fun o => pure (final pk o)) 174386 171386 Done := by
  refine Sim.steps (blk v62 (by decide) s hpc trivial) 11 (by decide) (by decide) (n := 174375) (K := 171375) ?_
  have ku : (v62.res.toState s).getReg .x3 = 0x1000#64 := k3
  set u := v62.res.toState s
  have fu : Fr pk u := hf.same rfl fun _ => rfl
  obtain ⟨t, k, c, hk, hc, hst, ⟨h1, h2, h3⟩, h4, h11⟩ := buildDp_spec11D codeAt_VF_build_dp0_only u rfl 1 (by decide) 19250 (by decide) z1 rfl rfl rfl rfl
  refine Sim.steps hst 19250 hk hc (n := 155125) (K := 152125) ?_
  replace h3 : MemEqOutside [(0x10000, 0x28000)] u t := h3
  have ft := fu.next (h2 .x2 (by decide)) h3 (by decide) (by decide)
  refine Sim.steps (blk v73 (by decide) t (rpc 44 h1 rfl (by decide)) trivial) 5 (by decide) (by decide) (n := 155120) (K := 152120) ?_
  have kv : (v73.res.toState t).getReg .x3 = 0x1000#64 := (h2 .x3 (by decide)).trans ku
  set v := v73.res.toState t
  have fv : Fr pk v := ft.same rfl fun _ => rfl
  have z2' : Zero v 0x28000 := zero_keep z2 (eqOn (t := t) (s := u) h3 (by decide))
  obtain ⟨w, k', c', hk', hc', hst', ⟨g1, g2, g3⟩, g4⟩ := buildDp_spec codeAt_VF_build_dp0_only v rfl 0 (by decide) z2' rfl h11 rfl rfl
  refine Sim.steps hst' 23100 hk' hc' (n := 132020) (K := 129020) ?_
  replace g3 : MemEqOutside [(0x28000, 0x40000)] v w := g3
  have e1 : MemEqOutside [(0x10000, 0x40000)] u w := fun a ha => by
    have := ha _ (List.mem_singleton.mpr rfl)
    exact (g3 a (by simp only [List.mem_singleton, forall_eq]; omega)).trans (h3 a (by simp only [List.mem_singleton, forall_eq]; omega))
  have d1 : DpInMem w 0x10000 43 400 := dp_keep (s := v) h4 (eqOn g3 (by decide)) (by decide) (by decide)
  refine bgs_run HT w (rpc 48 g1 rfl (by decide)) gd p top (fv.next (g2 .x2 (by decide)) g3 (by decide) (by decide)) hp (sig_keep (s := u) (sig_keep hsig fun _ _ => rfl) (eqOn e1 (by decide)))
    (dg_keep (s := u) (dg_keep hgd fun _ _ => rfl) (eqOn e1 (by decide))) hb (slots_keep (s := u) (slots_keep hsl fun _ _ => rfl) (eqOn e1 (by decide))) (top_keep (s := u) (top_keep hat fun _ _ => rfl) (eqOn e1 (by decide)))
    (fun l hl => ?_) ((g2 .x3 (by decide)).trans kv)
  rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl
  exacts [g4, d1, g4, fun k hk x hx => d1 k hk x (by change x ≤ 399 at hx; omega)]

end ShrincsGolfCandidate.S2769.Machine.VerifyTopP
