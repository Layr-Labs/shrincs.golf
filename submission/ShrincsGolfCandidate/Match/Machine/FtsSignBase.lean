import ShrincsGolfCandidate.Match.Machine.SgCW
import ShrincsGolfCandidate.Match.Machine.FtsOwnerSpec
import ShrincsGolfCandidate.Match.Machine.Dig
import ShrincsGolfCandidate.Match.Machine.OpenCold
import ShrincsGolfCandidate.S2795.RedCircuitFts

/-! # `bgs_sign`: frames, costs, the blocks before the owner loop

Guest cold-VM blocks of `CODE_bgs_sign` at `SG_PC_bgs_sign = 0x2eb0#64` calling native hot routines
`unrank_cw` (`idx 1361`), `mp_wrap` (`idx 3291`), `bbo` (`idx 1699`), `ms_search` (`idx 222`). -/

namespace ShrincsGolfCandidate.S2769.Machine.FtsSignP

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm
open ShrincsGolfCandidate.S2769.Machine.HybridSafe ShrincsGolfCandidate.S2769.Machine.SgNatWrap ShrincsGolfCandidate.S2769.Machine.Open3

set_option maxRecDepth 8000

/-! ### Frames & tight 25-step / 27-cycle `HybRun` combinators -/

theorem getMem_frame {rs : List (Nat × Nat)} {s t : MachineState} (h : MemEqOutside rs s t) {n : Nat} (hn : n < 2 ^ 64)
    (hd : ∀ r ∈ rs, n < r.1 ∨ r.2 ≤ n) : t.getMem (BitVec.ofNat 64 n) = s.getMem (BitVec.ofNat 64 n) :=
  h _ (by rw [bv_ofNat_toNat_of_lt hn]; exact hd)

theorem node_frame {rs : List (Nat × Nat)} {s t : MachineState} {nd : Node} (h : MemEqOutside rs s t) {n : Nat} (hn : n + 16 < 2 ^ 64)
    (hd : ∀ r ∈ rs, n + 16 < r.1 ∨ r.2 ≤ n) (hs : NodeAt s (BitVec.ofNat 64 n) nd) : NodeAt t (BitVec.ofNat 64 n) nd := by
  have e : ∀ k, BitVec.ofNat 64 n + BitVec.ofNat 64 k = BitVec.ofNat 64 (n + k) := fun k => bv_ofNat_add n k
  have q : ∀ k ≤ 16, t.getMem (BitVec.ofNat 64 (n + k)) = s.getMem (BitVec.ofNat 64 (n + k)) := fun k hk =>
    getMem_frame h (by omega) fun r hr => by have := hd r hr; omega
  refine ⟨(q 0 (by omega)).trans hs.1, ?_, ?_⟩
  · have := hs.2.1; rw [e 8] at this ⊢; exact (q 8 (by omega)).trans this
  · have := hs.2.2; rw [e 16] at this ⊢; exact (q 16 (by omega)).trans this

theorem frame_of_eq {s t : MachineState} (h : ∀ a, t.getMem a = s.getMem a) : MemEqOutside [] s t := fun a _ => h a

theorem frame_sub {r₁ r₂ : List (Nat × Nat)} {s t : MachineState} (h : MemEqOutside r₁ s t)
    (hs : ∀ n : Nat, (∀ r ∈ r₂, n < r.1 ∨ r.2 ≤ n) → ∀ r ∈ r₁, n < r.1 ∨ r.2 ≤ n) : MemEqOutside r₂ s t := fun a ha => h a (hs _ ha)

theorem cost_add {a b : ExecCost} {K₁ K₂ B₁ B₂ : Nat} (h₁ : Cost a K₁ B₁) (h₂ : Cost b K₂ B₂) : Cost (a.add b) (K₁ + K₂) (B₁ + B₂) := by
  simp only [Cost, ExecCost.add, Nat.mul_add] at *; omega
theorem cost_steps {k y K : Nat} (h : y ≤ K) : Cost ⟨k, y, 0, 0⟩ K 0 := by simp only [Cost]; omega
theorem cost_mono {c : ExecCost} {K₁ K₂ B₁ B₂ : Nat} (h : Cost c K₁ B₁) (hK : K₁ ≤ K₂) (hB : B₁ ≤ B₂) : Cost c K₂ B₂ := by
  simp only [Cost] at *; omega

theorem cold_emulate27 {g g' : MachineState} {k cyc : Nat} (hcs : ColdSteps g k cyc g') :
    ∀ {h : MachineState}, SgHostMatches h g →
      ∃ h' hk hc, hk ≤ 25 * k ∧ hc ≤ 27 * k ∧ Steps emuSignImage h hk hc h' ∧ SgHostMatches h' g' := by
  intro h hm
  obtain ⟨h', hk, hc, h1, h2, st, hm', _, _⟩ := hcs.emulate_at (Or.inl rfl) hm
  exact ⟨h', hk, hc, h1, h2, st, hm'⟩

theorem hyb_steps_then27 {g g' : MachineState} {k cyc m : Nat}
    {α : Type} {ideal : OracleComp HashSpec α} {P : MachineState → α → ExecCost → Prop}
    (hcs : ColdSteps g k cyc g') (hr : HybRun g' ideal m P) :
    HybRun g ideal (25 * k + m)
      (fun u a c => ∃ (c0 c' : ExecCost), c0.steps ≤ 25 * k ∧ c0.cycles ≤ 27 * k ∧ c0.blocks = 0 ∧ c0.calls = 0 ∧
        P u a c' ∧ c'.steps ≤ m ∧ c = c0.add c') :=
  fun h hm => by
    obtain ⟨h1, hk, hc, hkle, hcle, st, hm1⟩ := cold_emulate27 hcs hm
    exact (SimRun.steps_then st (hr h1 hm1)).conseq (by omega) fun h' a c ⟨c', ⟨g'', hm'', hp⟩, hst', hc_eq⟩ _ =>
      ⟨g'', hm'', ⟨hk, hc, 0, 0⟩, c', hkle, hcle, rfl, rfl, hp, hst', hc_eq⟩

theorem hyb_then_steps_var27 {g : MachineState} {α : Type} {ideal : OracleComp HashSpec α}
    {m M : Nat} {P Q : MachineState → α → ExecCost → Prop}
    (hr : HybRun g ideal m P)
    (hs : ∀ g1 a c, P g1 a c → c.steps ≤ m →
      ∃ k cyc g2, k ≤ M ∧ ColdSteps g1 k cyc g2 ∧
        ∀ hk hc, hk ≤ 25 * k → hc ≤ 27 * k → Q g2 a (c.add ⟨hk, hc, 0, 0⟩)) :
    HybRun g ideal (m + 25 * M) Q :=
  fun h hm =>
    (hr h hm).then_steps_var (M := 25 * M) fun h1 a c ⟨g1, hm1, hp⟩ hst => by
      obtain ⟨k, cyc, g2, hkM, hcs, hq⟩ := hs g1 a c hp hst
      obtain ⟨h2, hk, hc, hkle, hcle, st, hm2⟩ := cold_emulate27 hcs hm1
      exact ⟨hk, hc, h2, by omega, st, g2, hm2, hq hk hc hkle hcle⟩

/-! ### Constants of the rounds -/

/-- 1 in the round that also writes the guard slot. -/
def gSlot (r : Nat) : Nat := if r = 14 then 1 else 0
/-- Edge slots of the first `n` rounds. -/
def eEnd : Nat → Nat
  | 0 => 0
  | r + 1 => ftsEdgeOff r + roundL r
theorem eEnd_eq : ∀ r < 15, eEnd r = ftsEdgeOff r := by decide
theorem eEnd_le : ∀ r < 16, eEnd r ≤ 46 := by decide
theorem eEnd_succ (r : Nat) (h : r < 15) : eEnd (r + 1) = eEnd r + roundL r := by rw [eEnd_eq r h]; rfl

theorem uLog_mem (p : HTPos) : p.uLog = 4 ∨ p.uLog = 5 ∨ p.uLog = 6 := by have := BudU.sh_lt p; unfold HTPos.uLog; omega

/-- At most this many owners in round `r`. -/
def nCap (r : Nat) : Nat := if r = 0 then 64 else 512
theorem nOwners_cap (p : HTPos) (r : Nat) : nOwners p.U r ≤ nCap r ∧ 0 < nOwners p.U r := by
  unfold nOwners nCap HTPos.U
  rcases uLog_mem p with h | h | h <;> rw [h] <;> split_ifs <;> decide

theorem owner_lt (gd : GoodDigest) {r : Nat} (_hr : r < 15) : gd.owner r < nOwners gd.pos.U r := by
  have hU : gd.pos.U = 16 ∨ gd.pos.U = 32 ∨ gd.pos.U = 64 := by unfold HTPos.U; rcases uLog_mem gd.pos with h | h | h <;> rw [h] <;> decide
  obtain ⟨h0, h1, h2⟩ := CodeW.Mean.owner_lt hU gd.ch
  unfold GoodDigest.owner nOwners
  rcases r with _ | _ | r
  · simpa using h0
  · rw [if_neg (by omega), if_pos rfl]; exact lt_min h1 (h2 1)
  · rw [if_neg (by omega), if_neg (by omega)]; exact h2 _

/-! ### Cold Guest Blocks of `CODE_bgs_sign` at `SG_PC_bgs_sign = 0x2eb0#64` -/

theorem bsAt (i n : Nat) (h : i + n ≤ CODE_bgs_sign.length) :
    CodeAt signImage (SG_PC_bgs_sign + BitVec.ofNat 64 (4 * i)) ((CODE_bgs_sign.drop i).take n) :=
  CodeAt.sub codeAt_SG_bgs_sign i n h

shrincs_block bR  := symRun {} ((CODE_bgs_sign.drop 14).take 9) 0x2ee8#64 40
shrincs_block bN1 := symRun {} ((CODE_bgs_sign.drop 23).take 3) 0x2f0c#64 40
shrincs_block bN2 := symRun {} ((CODE_bgs_sign.drop 26).take 4) 0x2f18#64 40
shrincs_block bN3 := symRun {} ((CODE_bgs_sign.drop 30).take 2) 0x2f28#64 40
shrincs_block bN4 := symRun {} ((CODE_bgs_sign.drop 32).take 1) 0x2f30#64 40
shrincs_block bMP := symRun {} ((CODE_bgs_sign.drop 33).take 4) 0x2f34#64 40
shrincs_block bS4 := symRun {} ((CODE_bgs_sign.drop 37).take 1) 0x2f44#64 40

theorem valid8 {n : Nat} (h8 : n % 8 = 0) (h : n + 8 ≤ MEMORY_BYTES) : accessValid (BitVec.ofNat 64 n) 8 = true :=
  accessValid_of_align8 h8 h

theorem runR (s : MachineState) (hpc : s.pc = 0x2ee8#64) (r : Nat) (hr : r < 15) (h22 : s.getReg .x22 = BitVec.ofNat 64 r) :
    ∃ t, ColdSteps s 9 9 t ∧ t.pc = 0x2544#64 ∧ t.getReg .x1 = 0x2f0c#64 ∧ t.getReg .x10 = BitVec.ofNat 64 r ∧
      t.getReg .x11 = s.getMem (ADDR_BGS_RK + BitVec.ofNat 64 (8 * r)) ∧ t.getReg .x12 = ADDR_BGS_DIGS ∧
      t.getReg .x18 = s.getMem (ADDR_OWNERS + BitVec.ofNat 64 (8 * r)) ∧ t.getReg .x19 = s.getMem (ADDR_LEAVES + BitVec.ofNat 64 (8 * r)) ∧
      RegsPreserved [.x1, .x5, .x6, .x10, .x11, .x12, .x18, .x19] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have e : BitVec.ofNat 64 r <<< 3 = BitVec.ofNat 64 (8 * r) := by rw [bv_shl_ofNat_eq r 3 (by decide) (by omega)]; exact congrArg _ (Nat.mul_comm _ _)
  have hb : bR.res.obligsSafe s := by
    simp only [Result.obligsSafe, bR.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, h22]
    change safeAccessValid (BitVec.ofNat 64 r <<< 3 + _) 8 = true ∧ safeAccessValid (BitVec.ofNat 64 r <<< 3 + _) 8 = true ∧
      safeAccessValid (BitVec.ofNat 64 r <<< 3 + _) 8 = true
    rw [e, bv_ofNat_add, bv_ofNat_add, bv_ofNat_add]
    refine ⟨safe8 (by omega) (by omega) (Or.inl (by omega)), safe8 (by omega) (by omega) (Or.inl (by omega)),
      safe8 (by omega) (by omega) (Or.inl (by omega))⟩
  refine ⟨_, symRun_cold_sound bR (bsAt 14 9 (by decide)) s hpc hb, rfl, rfl, h22, ?_, rfl, ?_, ?_, SymState.regsPreserved rfl s _, fun a => rfl⟩ <;>
  · change s.getMem (s.getReg .x22 <<< 3 + _) = _
    rw [h22, e, BitVec.add_comm]; rfl

/-- The number of owners: `s5 = nOwners U r`, `s7 = 6`, landing at `0x2f34` (`bMP`). -/
theorem runN (s : MachineState) (hpc : s.pc = 0x2f0c#64) (p : HTPos) (r : Nat) (hr : r < 15) (h22 : s.getReg .x22 = BitVec.ofNat 64 r)
    (hu : s.getMem (ADDR_UINIT + 8#64) = BitVec.ofNat 64 p.uLog) :
    ∃ t k, k ≤ 10 ∧ ColdSteps s k k t ∧ t.pc = 0x2f34#64 ∧ t.getReg .x21 = BitVec.ofNat 64 (nOwners p.U r) ∧
      t.getReg .x23 = BitVec.ofNat 64 6 ∧ RegsPreserved [.x5, .x20, .x21, .x23] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have tr : ∀ {a b c : MachineState}, RegsPreserved [.x5, .x20, .x21, .x23] a b → RegsPreserved [.x5, .x20, .x21, .x23] b c →
    RegsPreserved [.x5, .x20, .x21, .x23] a c := fun h1 h2 => h1.trans h2 (fun _ h => h) (fun _ h => h)
  have s1 := symRun_cold_sound bN1 (bsAt 23 3 (by decide)) s hpc trivial
  have r1 : RegsPreserved [.x5, .x20, .x21, .x23] s (bN1.res.toState s) := SymState.regsPreserved rfl s _
  by_cases c : 1 < r
  · have p : (bN1.res.toState s).pc = 0x2f30#64 := by
      change (if (1#64).ult (s.getReg .x22) then 0x2f30#64 else 0x2f18#64) = _
      rw [h22, bv_ult_eq, bv_ofNat_toNat_of_lt (n := r) (by omega), if_pos (decide_eq_true (by exact c))]
    have h4 := symRun_cold_sound bN4 (bsAt 32 1 (by decide)) _ p trivial
    refine ⟨_, 4, by decide, s1.trans h4, rfl, ?_, rfl, tr r1 (SymState.regsPreserved rfl _ _), fun a => rfl⟩
    rw [nOwners, if_neg (by omega), if_neg (by omega)]; rfl
  have p1 : (bN1.res.toState s).pc = 0x2f18#64 := by
    change (if (1#64).ult (s.getReg .x22) then 0x2f30#64 else 0x2f18#64) = _
    rw [h22, bv_ult_eq, bv_ofNat_toNat_of_lt (n := r) (by omega), if_neg (by rw [decide_eq_true_eq]; exact c)]
  have m1 : ∀ a, (bN1.res.toState s).getMem a = s.getMem a := fun a => rfl
  have q1 : (bN1.res.toState s).getReg .x22 = BitVec.ofNat 64 r := h22
  have w1 : (bN1.res.toState s).getReg .x23 = 6#64 := rfl
  have w21 : (bN1.res.toState s).getReg .x21 = 1#64 := rfl
  generalize bN1.res.toState s = t1 at *
  have s2 := symRun_cold_sound bN2 (bsAt 26 4 (by decide)) t1 p1 trivial
  have r2 : RegsPreserved [.x5, .x20, .x21, .x23] t1 (bN2.res.toState t1) := SymState.regsPreserved rfl t1 _
  have m2 : ∀ a, (bN2.res.toState t1).getMem a = t1.getMem a := fun a => rfl
  have w2 : (bN2.res.toState t1).getReg .x23 = 6#64 := w1
  have v2 : (bN2.res.toState t1).getReg .x21 = BitVec.ofNat 64 p.U := by
    change t1.getReg .x21 <<< ((t1.getMem 0x1118#64).toNat % 64) = _
    rw [w21, m1, show s.getMem 0x1118#64 = _ from hu, HTPos.U]
    rcases uLog_mem p with h | h | h <;> rw [h] <;> rfl
  have p2 : (bN2.res.toState t1).pc = if r = 0 then 0x2f34#64 else 0x2f28#64 := by
    change (if t1.getReg .x22 == 0#64 then 0x2f34#64 else 0x2f28#64) = _
    rw [q1]; rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;> rfl
  have w5 : (bN2.res.toState t1).getReg .x5 = BitVec.ofNat 64 p.uLog := (m1 _).trans hu
  generalize bN2.res.toState t1 = t2 at *
  have s12 := s1.trans s2
  have r12 := tr r1 r2
  rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
  · exact ⟨t2, 7, by decide, s12, p2, v2, w2, r12, fun a => (m2 a).trans (m1 a)⟩
  have s3 := symRun_cold_sound bN3 (bsAt 30 2 (by decide)) t2 p2 trivial
  have r3 : RegsPreserved [.x5, .x20, .x21, .x23] t2 (bN3.res.toState t2) := SymState.regsPreserved rfl t2 _
  have m3 : ∀ a, (bN3.res.toState t2).getMem a = t2.getMem a := fun a => rfl
  have w3 : (bN3.res.toState t2).getReg .x23 = 6#64 := w2
  have v3 : (bN3.res.toState t2).getReg .x21 = BitVec.ofNat 64 p.U <<< 4 := by rw [← v2]; rfl
  have p3 : (bN3.res.toState t2).pc = if (BitVec.ofNat 64 p.uLog).ult 6#64 then 0x2f34#64 else 0x2f30#64 := by rw [← w5, ← w2]; rfl
  generalize bN3.res.toState t2 = t3 at *
  have s13 := s12.trans s3
  have r13 := tr r12 r3
  have m13 : ∀ a, t3.getMem a = s.getMem a := fun a => ((m3 a).trans (m2 a)).trans (m1 a)
  rcases uLog_mem p with u | u | u
  · rw [u] at p3
    exact ⟨t3, 9, by decide, s13, p3, v3.trans (by rw [HTPos.U, u]; rfl), w3, r13, m13⟩
  · rw [u] at p3
    exact ⟨t3, 9, by decide, s13, p3, v3.trans (by rw [HTPos.U, u]; rfl), w3, r13, m13⟩
  · rw [u] at p3
    exact ⟨_, 10, by decide, s13.trans (symRun_cold_sound bN4 (bsAt 32 1 (by decide)) t3 p3 trivial), rfl,
      by rw [HTPos.U, u]; rfl, w3, tr r13 (SymState.regsPreserved rfl t3 _), m13⟩

/-- Cold Guest VM execution of `CODE_SG_unrank_cw` at `SG_PC_unrank_cw = 0x2544`. -/
theorem hyb_unrank_cw (g : MachineState) (hpc : g.pc = 0x2544#64) (r k : Nat)
    (hr : r < 15) (hk : k < CodeW.plainN r) (hro : RodataAt g)
    (ha0 : g.getReg .x10 = BitVec.ofNat 64 r) (ha1 : g.getReg .x11 = BitVec.ofNat 64 k)
    (ha2 : g.getReg .x12 = ADDR_BGS_DIGS) :
    HybRun g (pure ()) (25 * 300) (fun u _ c =>
      Ret g u leafClob [(0x1240, 0x1260)] ∧ FDigs u r (CodeW.plainDigitsOf r k) ∧ Cost c 8100 0) := by
  obtain ⟨u, n, cyc, hn, _, hcs, hret, hdigs⟩ := SgCW.unrankCw_cold g hpc r k hr hk hro ha0 ha1 ha2
  exact (HybRun.of_cold_steps_val27 hcs ()).conseq (by omega) fun _ _ c ⟨rfl, rfl, _, hc, hbl, _⟩ _ =>
    ⟨hret, hdigs, ⟨by simp [hbl]; omega, by simp [hbl]⟩⟩

/-- From the head of a round (`0x2ee8`) through `unrank_cw`, `runN`, and `bMP` to `0x436c` (`mp_wrap`). -/
theorem roundPre (s : MachineState) (hpc : s.pc = 0x2ee8#64) (gd : GoodDigest) (r : Nat) (hr : r < 15) (h22 : s.getReg .x22 = BitVec.ofNat 64 r)
    (hro : RodataAt s) (hgd : DigestInMem s gd) :
    HybRun s (pure ()) 8075 (fun t _ c =>
      t.pc = 0x436c#64 ∧ t.getReg .x1 = 0x2f44#64 ∧
      t.getReg .x10 = s.getReg .x8 ∧ t.getReg .x11 = BitVec.ofNat 64 (nOwners gd.pos.U r) ∧ t.getReg .x12 = BitVec.ofNat 64 r ∧
      t.getReg .x18 = BitVec.ofNat 64 (gd.owner r) ∧ t.getReg .x19 = BitVec.ofNat 64 (gd.ch.leaf r) ∧
      t.getReg .x21 = BitVec.ofNat 64 (nOwners gd.pos.U r) ∧ t.getReg .x23 = BitVec.ofNat 64 6 ∧
      FDigs t r (gd.ch.digits r) ∧
      RegsPreserved (callerClob ++ [.x18, .x19, .x20, .x21, .x23]) s t ∧ MemEqOutside [(0x1240, 0x1260)] s t ∧
      Cost c 8721 0) := by
  obtain ⟨t1, s1, p1, a1, a10, a11, a12, a18, a19, r1, m1⟩ := runR s hpc r hr h22
  have hro1 : RodataAt t1 := fun i hi => (m1 _).trans (hro i hi)
  have hpl := CodeW.Dig.digits_plain hr (gd.ch.wd ⟨r, hr⟩).isLt
  have hcw := hyb_unrank_cw t1 p1 r (CodeW.Dig.plainNo r (gd.ch.wd ⟨r, hr⟩).val) hr hpl.1 hro1 a10 (a11.trans (hgd.words ⟨r, hr⟩)) a12
  have h12 := hyb_steps_then27 s1 hcw
  refine (hyb_then_steps_var27 (M := 14) h12 ?_).conseq (by omega) fun _ _ _ h _ => h
  rintro t2 _ c ⟨c0, c1, _, hc0, hbl0, _, ⟨⟨p2, r2, m2⟩, hf, hc1⟩, _, rfl⟩ _
  have e2 : t2.getMem (ADDR_UINIT + 8#64) = BitVec.ofNat 64 gd.pos.uLog :=
    (getMem_frame m2 (n := 0x1118) (by decide) (by decide)).trans ((m1 _).trans hgd.uLog)
  have t2_22 : t2.getReg .x22 = BitVec.ofNat 64 r := (r2 _ (by decide)).trans ((r1 _ (by decide)).trans h22)
  obtain ⟨t3, k3, hk3, s3, p3, a21, a23, r3, m3⟩ := runN t2 (by rw [p2, a1]; rfl) gd.pos r hr t2_22 e2
  have s4 := symRun_cold_sound bMP (bsAt 33 4 (by decide)) t3 p3 trivial
  have r4 : RegsPreserved callerClob t3 (bMP.res.toState t3) := SymState.regsPreserved rfl t3 _
  have m4 : ∀ a, (bMP.res.toState t3).getMem a = t3.getMem a := fun _ => rfl
  have r123 : RegsPreserved (callerClob ++ [.x18, .x19, .x20, .x21, .x23]) s t3 :=
    (r1.trans r2 (c := callerClob ++ [.x18, .x19, .x20, .x21, .x23]) (by decide) (by decide)).trans r3 (fun _ h => h) (by decide)
  refine ⟨k3 + 4, k3 + 4, bMP.res.toState t3, by omega, s3.trans s4, fun hk hc hkle hcle => ?_⟩
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change t3.getReg .x8 = s.getReg .x8; exact r123 .x8 (by decide)
  · change t3.getReg .x21 = _; exact a21
  · change t3.getReg .x22 = _; exact (r3 .x22 (by decide)).trans t2_22
  · rw [r4 _ (by decide), r3 _ (by decide), r2 _ (by decide), a18]; exact hgd.owners r hr
  · rw [r4 _ (by decide), r3 _ (by decide), r2 _ (by decide), a19]; exact hgd.leaves r hr
  · rw [r4 _ (by decide)]; exact a21
  · rw [r4 _ (by decide)]; exact a23
  · intro d hd; rw [m4, m3, CodeW.Choice.digits, dif_pos hr, hpl.2]; exact hf d hd
  · exact r123.trans r4 (fun _ h => h) (by decide)
  · intro a ha; rw [m4, m3, m2 a ha, m1]
  · exact cost_mono (cost_add (cost_add (K₁ := 243) (B₁ := 0) ⟨by simp [hbl0]; omega, by simp [hbl0]⟩ hc1) (cost_steps (K := 378) (by omega))) (by omega) (by omega)

end ShrincsGolfCandidate.S2769.Machine.FtsSignP
