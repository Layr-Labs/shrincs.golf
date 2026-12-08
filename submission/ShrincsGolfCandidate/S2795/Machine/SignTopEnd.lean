import ShrincsGolfCandidate.S2795.Machine.SignTopInit
import ShrincsGolfCandidate.S2795.Machine.Pack
import ShrincsGolfCandidate.S2795.Machine.Rodec

/-! # Lane S0: the whole run of sign -/

namespace ShrincsGolfCandidate.S2795.Machine.SgTop

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

shrincs_block t181 := symRun {} (mC 181 2) (mP 181) 60
shrincs_block t184 := symRun {} (mC 184 1) (mP 184) 60
shrincs_block t185 := symRun {} (mC 185 2) (mP 185) 60

/-- The program stands at its last `ecall`. -/
def Done (t : MachineState) (o : Option Sig) : Prop :=
  fetch signImage t = some (.base .ECALL) ∧ t.getReg .x5 = 1#64 ∧ t.getReg .x10 = (if o.isSome then 0#64 else 1#64) ∧ ∀ sig, o = some sig → readBuffer t 80 S_BYTES = sig

/-- Output and exit. -/
theorem end_run (s : MachineState) (o : Option Sig) (h : match o with
      | none => s.pc = mP 181
      | some sig => Won s sig) : ∃ k cyc t, k ≤ 80003 ∧ Steps signImage s k cyc t ∧ cyc ≤ 80003 ∧ Done t o := by
  cases o with
  | none =>
    have s1 : Steps signImage s 2 2 (t181.res.toState s) := m_steps 181 2 t181 (by decide) s h trivial
    refine ⟨2, 2, _, by decide, s1, by decide, ?_, rfl, rfl, fun sig h => by cases h⟩
    rw [CodeAt.fetch_at codeAt_SG_sg_start 183 0x00000073#32 rfl _ rfl, decode_ecall]
  | some sig =>
    obtain ⟨p, h2, hro, ps, he, hm, rfl⟩ := h
    have s1 : Steps signImage s 1 1 (t184.res.toState s) := m_steps 184 1 t184 (by decide) s p trivial
    have q2 : ((t184.res.toState s).getReg .x2).toNat = RODATA_LO := by change (s.getReg .x2).toNat = _; rw [h2]; rfl
    have hR : RODATA_LO = 0xfffb20 := rfl
    have hro' : RodataAt (t184.res.toState s) := fun i hi => hro i hi
    have hm' : SigInMem (t184.res.toState s) ps := by
      exact ⟨hm.r0, hm.r1, hm.ctr, hm.carried, hm.chains, hm.nodes⟩
    obtain ⟨u, k, cyc, hk, hc, s2, ⟨p2, r2, m2⟩, hb⟩ := packSig_spec (t184.res.toState s) rfl ps he hro' hm' (by unfold StackOK MEMORY_BYTES; omega) (by omega)
    have p2' : u.pc = mP 185 := p2.trans (by change 4836#64 &&& ~~~1#64 = _; decide)
    have s3 : Steps signImage u 2 2 (t185.res.toState u) := m_steps 185 2 t185 (by decide) u p2' trivial
    refine ⟨_, _, _, ?_, (s1.trans s2).trans s3, ?_, ?_, rfl, rfl, fun sig h => ?_⟩
    · omega
    · omega
    · rw [CodeAt.fetch_at codeAt_SG_sg_start 187 0x00000073#32 rfl _ rfl, decode_ecall]
    · cases h; exact hb

abbrev MAIN_STEPS (L : Nat) : Nat := 4164 + 62000008 + 43500 + 24 + L + 80003
abbrev MAIN_CYC (L : Nat) : Nat := 4164 + 130 * 1000000 + 60000000 + 8 + 43500 + 153 + L + 80003

/-- The top tree has proper nodes. Stated for every layer, because Lean unfolds `Leaves` of a closed computation. -/
theorem tree_inv (l : Nat) (hl : l < 4) {s : MachineState} {seed : BitVec 128} {m : Nat} {P : MachineState → List (List Node) × List (List Node) → ExecCost → Prop}
    (h : SimRun signImage s (htTreeM seed l 0 none []) m P) : SimRun signImage s (htTreeM seed l 0 none []) m (fun t r c => P t r c ∧ TreeOk l r.1) :=
  run_inv h (lv_mono (htTree_in seed l 0 hl none [] fun _ h => absurd h.symm (Option.some_ne_none _)) fun _ h => h.1)

/-- The run from a state like the first one, with the loop as a hypothesis. -/
theorem body_run (seed prf : BitVec 128) (msg : Message) (s : MachineState) (L K : Nat) (f : List (List Node) → RVal → OracleComp HashSpec (Option Sig))
    (hloop : ∀ lv3, TreeOk 3 lv3 → ∀ r0 x, Head x seed msg lv3 r0 M_FTS 0 0 [] [] → SimRun signImage x (f lv3 r0) L (LoopPost K))
    (hpc : s.pc = mP 1) (h2 : s.getReg .x2 = BitVec.ofNat 64 RODATA_LO) (h13 : s.getReg .x13 = BitVec.ofNat 64 RODATA_LO)
    (hsd : SkSeedInMem s seed) (hpr : SkPrfInMem s prf) (hms : MsgInMem s msg) (hro : RodataAt s)
    (hz : ∀ a : Word, 80 ≤ a.toNat → a.toNat < 0xfff648 → s.getMem a = 0) :
    SimRun signImage s (htTreeM seed 3 0 none [] >>= fun p => hQuery (wirePrfMsg prf msg) >>= fun a => f p.1 (rOfAns a)) (62000008 + 43500 + 24 + L + 80003)
      (fun t o c => Done t o ∧ c.cycles ≤ 130 * 1000000 + 60000000 + 8 + 43500 + 153 + K + 80003) := by
  have hR : RODATA_LO = 0xfffb20 := rfl
  have s1 : Steps signImage s 7 7 (t0.res.toState s) := m_steps 1 7 t0 (by decide) s hpc trivial
  have e15 : (t0.res.toState s).getReg .x15 = BitVec.ofNat 64 (RODATA_LO + 128 * 3) := by
    show s.getReg .x13 + 384#64 = _; rw [h13]; rfl
  have q2 : (t0.res.toState s).getReg .x2 = BitVec.ofNat 64 RODATA_LO := h2
  have m1 : ∀ a, (t0.res.toState s).getMem a = s.getMem a := fun a => rfl
  have hT := htTree_spec treeAt_SG (t0.res.toState s) rfl seed 3 0 none none [] ADDR_L3_HEAP (BitVec.ofNat 64 (RODATA_LO + 128 * 3)) (by decide) (Or.inl rfl)
    (fun i hi => by rw [m1, bv_ofNat_add, ← hro (16 * 3 + i) (by omega)]; congr 2; ring) (by decide) (by rw [q2]; decide) (by decide) ⟨hsd.1, hsd.2⟩ (fun p h => by cases h)
    (fun p h => by cases h) (fun c => by rw [List.getD_nil]; decide) (by unfold StackOK; rw [q2]; decide) rfl rfl rfl rfl rfl e15
  have q1 : (t0.res.toState s).getReg .x1 = mP 8 := rfl
  generalize t0.res.toState s = v at *
  refine srun (m := 62000000 + (43500 + 24 + L + 80003)) s1 ?_ (by omega)
  refine sbind (tree_inv 3 (by decide) hT) (m₂ := 43500 + 24 + L + 80003) ?_ (by omega)
  rintro u ⟨lv3, chs⟩ c1 ⟨⟨⟨p1, r1, M1⟩, hlv, -, hc1⟩, ok⟩
  dsimp only at hlv ok ⊢
  have sp : (v.getReg .x2).toNat = 0xfffb20 := by rw [q2]; rfl
  simp only [MemEqOutside, stk, sp, if_true, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, show ADDR_L3_HEAP.toNat + 64 = 0x50040 from rfl,
    show ADDR_L3_HEAP.toNat + 64 * 2 ^ htHeight 3 = 0x58000 from rfl] at M1
  have k1 : ∀ a : Word, a.toNat < 80 ∨ 0x10000 ≤ a.toNat ∧ a.toNat < 0x40000 ∨ 0x60000 ≤ a.toNat ∧ a.toNat < 0x70000 ∨ RODATA_LO ≤ a.toNat → u.getMem a = s.getMem a :=
    fun a ha => (M1 a (by omega)).trans (m1 a)
  rw [q1] at p1
  obtain ⟨w, k, cyc, hk, hcyc, s2, p2, w5, w10, w11, w12, w2, hq, fx, mz⟩ := mid_run u (p1.trans (by decide)) (seed := seed) (prf := prf) (msg := msg)
    ⟨(k1 _ (by decide)).trans hsd.1, (k1 _ (by decide)).trans hsd.2⟩ ⟨(k1 _ (by decide)).trans hpr.1, (k1 _ (by decide)).trans hpr.2⟩
    (fun i hi => (k1 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hms i hi)) (fun i hi => (k1 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hro i hi)) hlv
    (fun a h1 h2 => (k1 a (by omega)).trans (hz a (by omega) (by omega)))
  refine srun (m := 24 + (L + 80003)) s2 ?_ (by omega)
  refine sbind (salt0_run w p2 w5 w10 w11 w12 (w2.trans ((r1 _ (by decide)).trans q2)) hq fx
    (fun a h1 h2 => (mz a h1 h2).trans ((k1 a (by omega)).trans (hz a (by omega) (by omega))))) (m₂ := L + 80003) ?_ (by omega)
  rintro x ans c2 ⟨hc2, hH⟩
  refine (hloop lv3 ok _ x hH).then_steps_var (M := 80003) ?_
  rintro y o c3 ⟨hc3, ho⟩ _
  obtain ⟨k', cyc', t, hk', s3, hc', hD⟩ := end_run y o ho
  refine ⟨k', cyc', t, hk', s3, hD, ?_⟩
  obtain ⟨h3, h4⟩ := hc1
  unfold ORACLE_QUERY_RISCV_CYCLES at h3
  simp only [ExecCost.add] at hc3 ⊢; omega

/-- **The whole run of sign**, up to its last `ecall`. -/
theorem main_run (sk : SecretKey) (msg : Message) : SimRun signImage (initialState submission .sign (sk, msg)) (signIdeal sk msg) (MAIN_STEPS (LOOP_STEPS M_FTS 0))
    (fun t o c => Done t o ∧ c.cycles ≤ MAIN_CYC (LOOP_CYC M_FTS 0)) := by
  obtain ⟨hpc, h2, hsd, hpr, hms, hleb, hz⟩ := sign_init sk msg
  set s := initialState submission .sign (sk, msg)
  have hL : RodInit.LEB_LO = 0xfffe00 := rfl
  -- the first instruction jumps to the table decoder, which returns to the second one
  obtain ⟨u, hsu, upc, u2, u13, uro, umem, -⟩ := Rodec.rd_jump Rodec.codeAt_SG_rodec s 7780#21 2089288#21
    (by rw [CodeAt.fetch_at codeAt_SG_sg_start 0 0x6650106f#32 rfl s (by rw [hpc]; rfl)]; rfl) (by rw [hpc]; decide)
    (fun t ht => by rw [CodeAt.fetch_at Rodec.codeAt_SG_rodecTail 0 0x948fe06f#32 rfl t (by rw [ht]; decide)]; rfl) h2 hleb
  have upc' : u.pc = mP 1 := by rw [upc]; decide
  have h := body_run (skSeedOf sk) (skPrfOf sk) msg u _ _ (fun lv3 r0 => signLoopM (skSeedOf sk) msg lv3 r0 M_FTS 0 0 [] [])
    (fun lv3 ok r0 x h => loop_run ok M_FTS 0 0 [] [] x (Nat.zero_add _) (by decide) h) upc' u2 u13
    ⟨(umem _ (by decide)).trans hsd.1, (umem _ (by decide)).trans hsd.2⟩ ⟨(umem _ (by decide)).trans hpr.1, (umem _ (by decide)).trans hpr.2⟩
    (fun i hi => (umem _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hms i hi)) uro
    (fun a h1 h2 => (umem a h2).trans (hz a h1 (by omega)))
  refine srun hsu (h.conseq le_rfl ?_) (by unfold MAIN_STEPS; omega)
  rintro t o c ⟨hd, hc⟩ _
  exact ⟨hd, by simp only [ExecCost.add, MAIN_CYC]; omega⟩

end ShrincsGolfCandidate.S2795.Machine.SgTop
