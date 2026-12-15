import ShrincsGolfCandidate.Match.Machine.SgCW
import ShrincsGolfCandidate.Match.Machine.FtsOwnerSpec
import ShrincsGolfCandidate.Match.Machine.Dig
import ShrincsGolfCandidate.S2795.RedCircuitFts
import ShrincsGolfCandidate.Match.Machine.HybridSafe

/-! # `bgs_sign`: frames, costs, the blocks before the owner loop (Cold VM `ColdSteps`/`HybRun`)

The `FtsSign*.lean` files execute `ImgSign.CODE_bgs_sign` directly inside the Hybrid VM cold interpreter, calling native hot routines (`unrank_cw`, `mergePass`, `bgs_build_owner`, `ms_search`).  -/

namespace ShrincsGolfCandidate.S2769.Machine.FtsSignP

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.SgVm ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.HybridSafe

set_option maxRecDepth 8000

/-! ### Frames -/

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

theorem uLog_mem (p : HTPos) : p.uLog = 4 ∨ p.uLog = 5 ∨ p.uLog = 6 := by unfold HTPos.uLog HTPos.sh shallow; split_ifs <;> decide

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

/-! ### Hybrid run combinators & cold blocks -/

theorem hsrun {s t : MachineState} {k cyc m m' : Nat} {α : Type} {ideal : OracleComp HashSpec α}
    {Q : MachineState → α → ExecCost → Prop} (hs : ColdSteps s k cyc t)
    (hr : HybRun t ideal m (fun u a c => ∀ c0 : ExecCost, c0.steps ≤ 29 * k → c0.cycles ≤ 30 * k → c0.blocks = 0 → c0.calls = 0 → Q u a (c0.add c)))
    (hm : 29 * k + m ≤ m') : HybRun s ideal m' Q :=
  (HybRun.steps_then hs hr).conseq hm fun _ _ _ ⟨c0, c', h1, h2, h3, h4, hq, _, hc⟩ _ => hc ▸ hq c0 h1 h2 h3 h4

theorem hsbind {s : MachineState} {α β : Type} {p : OracleComp HashSpec α} {f : α → OracleComp HashSpec β} {m₁ m₂ m : Nat}
    {P : MachineState → α → ExecCost → Prop} {Q : MachineState → β → ExecCost → Prop} (h : HybRun s p m₁ P)
    (hf : ∀ t a c, P t a c → HybRun t (f a) m₂ (fun u b c' => Q u b (c.add c'))) (hm : m₁ + m₂ ≤ m) : HybRun s (p >>= f) m Q :=
  (HybRun.bind_flat h fun t a c hp _ => hf t a c hp).conseq hm fun _ _ _ hq _ => hq

theorem hsdone {s t : MachineState} {k cyc m : Nat} {α : Type} {v : α}
    {Q : MachineState → α → ExecCost → Prop} (hs : ColdSteps s k cyc t)
    (hq : ∀ c : ExecCost, c.steps ≤ 29 * k → c.cycles ≤ 30 * k → c.blocks = 0 → c.calls = 0 → Q t v c)
    (hm : 29 * k ≤ m) : HybRun s (pure v) m Q :=
  (HybRun.of_cold_steps_val hs v).conseq hm fun _ _ _ ⟨h1, h2, h3, h4, h5, h6⟩ _ => h1 ▸ h2 ▸ hq _ h3 h4 h5 h6

theorem bgs_cold_all (i : Nat) (hi : i < 101) (h38 : i ≠ 38) :
    ColdPC (0x2eb0#64 + BitVec.ofNat 64 (4 * i)) := by
  have hh (n : Nat) (hn : 1964 ≤ n) (hn' : n < 2065) : SgVm.sgHotTarget n = none := by
    unfold SgVm.sgHotTarget; split <;> first | rfl | omega
  have hc : coldSlot (1964 + i) = true := by
    simp only [coldSlot, Bool.or_eq_true, decide_eq_true_eq]; omega
  have hp : (0x2eb0#64 + BitVec.ofNat 64 (4 * i)).toNat = 0x2eb0 + 4 * i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; change (0x2eb0 + (4 * i) % 2 ^ 64) % 2 ^ 64 = _; omega
  have he : (0x2eb0 + 4 * i - 0x1000) / 4 = 1964 + i := by omega
  simp only [ColdPC, coldPCBool, hp, he, hh (1964 + i) (by omega) (by omega), hc,
    Option.isNone_none, Bool.and_eq_true, decide_eq_true_eq, and_true, true_and]
  omega

theorem bgs_steps_cold (i n : Nat) {r : Result}
    (h : symRun {} ((CODE_bgs_sign.drop i).take n) (0x2eb0#64 + BitVec.ofNat 64 (4 * i)) 40 = some r)
    (hin : i + n ≤ CODE_bgs_sign.length) (s : MachineState) (hpc : s.pc = 0x2eb0#64 + BitVec.ofNat 64 (4 * i))
    (ho : r.obligsSafe s)
    (hcs : symRunConstSafe {} ((CODE_bgs_sign.drop i).take n) (0x2eb0#64 + BitVec.ofNat 64 (4 * i)) 40 SymState.init = true := by decide)
    (hno38 : i + n ≤ 38 ∨ 39 ≤ i := by decide) :
    ColdSteps s r.steps r.cycles (r.toState s) :=
  symRun_psteps_sound h (CodeAt.sub codeAt_SG_bgs_sign i n hin)
    (by have hlen : ((CODE_bgs_sign.drop i).take n).length = n := by simp only [List.length_take, List.length_drop]; omega
        rw [hlen]; exact fun j hj => by
          have hc_len : CODE_bgs_sign.length = 101 := rfl
          rw [BitVec.add_assoc, bv_ofNat_add, show 4 * i + 4 * j = 4 * (i + j) by omega]
          exact bgs_cold_all (i + j) (by omega) (by omega))
    s hpc ho hcs

theorem valid8Safe {n : Nat} (h8 : n % 8 = 0) (h : n + 8 ≤ MEMORY_BYTES) (hsf : n < VM_LO ∨ VM_HI ≤ n) :
    safeAccessValid (BitVec.ofNat 64 n) 8 = true :=
  safeAccessValid_of_align8 h8 h hsf

/-- Abstract `HybRun` specification of `unrank_cw` at `SG_PC_unrank_cw = 0x2544#64`. -/
def UnrankSpecHyb : Prop :=
  ∀ (g : MachineState) (r k : Nat), g.pc = SG_PC_unrank_cw → r < 15 → k < CodeW.plainN r →
    RodataAt g → g.getReg .x10 = BitVec.ofNat 64 r → g.getReg .x11 = BitVec.ofNat 64 k →
    g.getReg .x12 = ADDR_BGS_DIGS →
    HybRun g (pure ()) (42 + 300 + 18) (fun u _ c =>
      c.cycles ≤ 360 ∧ c.blocks = 0 ∧ c.calls = 0 ∧
      Ret g u leafClob [(0x1240, 0x1260)] ∧ FDigs u r (CodeW.plainDigitsOf r k))

shrincs_block bR  := symRun {} ((CODE_bgs_sign.drop 14).take 11) 0x2ee8#64 40
shrincs_block bN1 := symRun {} ((CODE_bgs_sign.drop 25).take 4) 0x2f14#64 40
shrincs_block bN2 := symRun {} ((CODE_bgs_sign.drop 29).take 5) 0x2f24#64 40
shrincs_block bN3 := symRun {} ((CODE_bgs_sign.drop 34).take 3) 0x2f38#64 40
shrincs_block bN4 := symRun {} ((CODE_bgs_sign.drop 37).take 1) 0x2f44#64 40

theorem valid8 {n : Nat} (h8 : n % 8 = 0) (h : n + 8 ≤ MEMORY_BYTES) : accessValid (BitVec.ofNat 64 n) 8 = true :=
  accessValid_of_align8 h8 h

theorem runR (s : MachineState) (hpc : s.pc = 0x2ee8#64) (r : Nat) (hr : r < 15) (h22 : s.getReg .x22 = BitVec.ofNat 64 r) :
    ∃ t, ColdSteps s 11 11 t ∧ t.pc = SG_PC_unrank_cw ∧ t.getReg .x1 = 0x2f14#64 ∧ t.getReg .x10 = BitVec.ofNat 64 r ∧
      t.getReg .x11 = s.getMem (ADDR_BGS_RK + BitVec.ofNat 64 (8 * r)) ∧ t.getReg .x12 = ADDR_BGS_DIGS ∧
      t.getReg .x18 = s.getMem (ADDR_OWNERS + BitVec.ofNat 64 (8 * r)) ∧ t.getReg .x19 = s.getMem (ADDR_LEAVES + BitVec.ofNat 64 (8 * r)) ∧
      RegsPreserved [.x1, .x5, .x6, .x10, .x11, .x12, .x18, .x19] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have e : BitVec.ofNat 64 r <<< 3 = BitVec.ofNat 64 (8 * r) := by rw [bv_shl_ofNat_eq r 3 (by decide) (by omega)]; exact congrArg _ (Nat.mul_comm _ _)
  have hb : bR.res.obligsSafe s := by
    simp only [Result.obligsSafe, bR.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, h22]
    change safeAccessValid (BitVec.ofNat 64 r <<< 3 + _) 8 = true ∧ safeAccessValid (BitVec.ofNat 64 r <<< 3 + _) 8 = true ∧
      safeAccessValid (BitVec.ofNat 64 r <<< 3 + _) 8 = true
    rw [e, bv_ofNat_add, bv_ofNat_add, bv_ofNat_add]
    refine ⟨valid8Safe ?_ ?_ (Or.inl (by unfold VM_LO; omega)), valid8Safe ?_ ?_ (Or.inl (by unfold VM_LO; omega)),
      valid8Safe ?_ ?_ (Or.inl (by unfold VM_LO; omega))⟩ <;> (try unfold MEMORY_BYTES) <;> omega
  refine ⟨_, bgs_steps_cold 14 11 bR (by decide) s hpc hb, rfl, rfl, h22, ?_, rfl, ?_, ?_, SymState.regsPreserved rfl s _, fun a => rfl⟩ <;>
  · change s.getMem (s.getReg .x22 <<< 3 + _) = _
    rw [h22, e, BitVec.add_comm]; rfl

/-- The number of owners: `s5 = nOwners U r`, `s7 = log2` of the bytes per owner, lands at `0x2f48#64` (stub 2002). -/
theorem runN (s : MachineState) (hpc : s.pc = 0x2f14#64) (p : HTPos) (r : Nat) (hr : r < 15) (h22 : s.getReg .x22 = BitVec.ofNat 64 r)
    (hu : s.getMem (ADDR_UINIT + 8#64) = BitVec.ofNat 64 p.uLog) :
    ∃ t k, k ≤ 13 ∧ ColdSteps s k k t ∧ t.pc = 0x2f48#64 ∧ t.getReg .x21 = BitVec.ofNat 64 (nOwners p.U r) ∧
      t.getReg .x23 = BitVec.ofNat 64 6 ∧ RegsPreserved [.x5, .x20, .x21, .x23] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have tr : ∀ {a b c : MachineState}, RegsPreserved [.x5, .x20, .x21, .x23] a b → RegsPreserved [.x5, .x20, .x21, .x23] b c →
    RegsPreserved [.x5, .x20, .x21, .x23] a c := fun h1 h2 => h1.trans h2 (fun _ h => h) (fun _ h => h)
  have s1 := bgs_steps_cold 25 4 bN1 (by decide) s hpc trivial
  have r1 : RegsPreserved [.x5, .x20, .x21, .x23] s (bN1.res.toState s) := SymState.regsPreserved rfl s _
  by_cases c : 1 < r
  · have p : (bN1.res.toState s).pc = 0x2f48#64 := by
      change (if (1#64).ult (s.getReg .x22) then 0x2f48#64 else 0x2f24#64) = _
      rw [h22, bv_ult_eq, bv_ofNat_toNat_of_lt (n := r) (by omega), if_pos (decide_eq_true (by exact c))]
    refine ⟨_, 4, by decide, s1, p, ?_, rfl, r1, fun _ => rfl⟩
    rw [nOwners, if_neg (by omega), if_neg (by omega)]; rfl
  have p1 : (bN1.res.toState s).pc = 0x2f24#64 := by
    change (if (1#64).ult (s.getReg .x22) then 0x2f48#64 else 0x2f24#64) = _
    rw [h22, bv_ult_eq, bv_ofNat_toNat_of_lt (n := r) (by omega), if_neg (by rw [decide_eq_true_eq]; exact c)]
  have m1 : ∀ a, (bN1.res.toState s).getMem a = s.getMem a := fun a => rfl
  have q1 : (bN1.res.toState s).getReg .x22 = BitVec.ofNat 64 r := h22
  have w1 : (bN1.res.toState s).getReg .x23 = 6#64 := rfl
  generalize bN1.res.toState s = t1 at *
  have hb2 : bN2.res.obligsSafe t1 := by
    simp only [Result.obligsSafe, bN2.res, Oblig.allSafe]
  have s2 := bgs_steps_cold 29 5 bN2 (by decide) t1 p1 hb2
  have r2 : RegsPreserved [.x5, .x20, .x21, .x23] t1 (bN2.res.toState t1) := SymState.regsPreserved rfl t1 _
  have m2 : ∀ a, (bN2.res.toState t1).getMem a = t1.getMem a := fun a => rfl
  have w2 : (bN2.res.toState t1).getReg .x23 = 6#64 := w1
  have v2 : (bN2.res.toState t1).getReg .x21 = BitVec.ofNat 64 p.U := by
    change 1#64 <<< ((t1.getMem 0x1118#64).toNat % 64) = _
    rw [m1, show s.getMem 0x1118#64 = _ from hu, HTPos.U]
    rcases uLog_mem p with h | h | h <;> rw [h] <;> rfl
  have p2 : (bN2.res.toState t1).pc = if r = 0 then 0x2f48#64 else 0x2f38#64 := by
    change (if t1.getReg .x22 == 0#64 then 0x2f48#64 else 0x2f38#64) = _
    rw [q1]; rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;> rfl
  generalize bN2.res.toState t1 = t2 at *
  have s12 := s1.trans s2
  have r12 := tr r1 r2
  rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
  · refine ⟨t2, _, by decide, s12, p2, ?_, w2, r12, fun a => (m2 a).trans (m1 a)⟩
    rw [v2, nOwners, if_pos rfl]
  have s3 := bgs_steps_cold 34 3 bN3 (by decide) t2 p2 trivial
  have r3 : RegsPreserved [.x5, .x20, .x21, .x23] t2 (bN3.res.toState t2) := SymState.regsPreserved rfl t2 _
  have m3 : ∀ a, (bN3.res.toState t2).getMem a = t2.getMem a := fun a => rfl
  have w3 : (bN3.res.toState t2).getReg .x23 = 6#64 := w2
  have v3 : (bN3.res.toState t2).getReg .x21 = BitVec.ofNat 64 p.U <<< 4 := by rw [← v2]; rfl
  have p3 : (bN3.res.toState t2).pc = if ((BitVec.ofNat 64 p.U <<< 4) &&& 256#64) != 0#64 then 0x2f48#64 else 0x2f44#64 := by
    rw [← v2]; rfl
  generalize bN3.res.toState t2 = t3 at *
  have s13 := s12.trans s3
  have r13 := tr r12 r3
  have m13 : ∀ a, t3.getMem a = s.getMem a := fun a => ((m3 a).trans (m2 a)).trans (m1 a)
  rcases uLog_mem p with u | u | u
  · have hp3 : t3.pc = 0x2f48#64 := by rw [p3, HTPos.U, u]; decide
    refine ⟨t3, _, by decide, s13, hp3, ?_, w3, r13, m13⟩
    rw [v3, HTPos.U, u, nOwners]; decide
  · have hp3 : t3.pc = 0x2f44#64 := by rw [p3, HTPos.U, u]; decide
    have s4 := bgs_steps_cold 37 1 bN4 (by decide) t3 hp3 trivial
    refine ⟨_, _, by decide, s13.trans s4, rfl, ?_, w3, tr r13 (SymState.regsPreserved rfl t3 _), m13⟩
    rw [HTPos.U, u, nOwners]; rfl
  · have hp3 : t3.pc = 0x2f44#64 := by rw [p3, HTPos.U, u]; decide
    have s4 := bgs_steps_cold 37 1 bN4 (by decide) t3 hp3 trivial
    refine ⟨_, _, by decide, s13.trans s4, rfl, ?_, w3, tr r13 (SymState.regsPreserved rfl t3 _), m13⟩
    rw [HTPos.U, u, nOwners]; rfl

/-- From the head of a round (`0x2ee8#64`) to the `mergePass` call stub (`0x2f48#64`). -/
theorem roundPre (hU : UnrankSpecHyb) (s : MachineState) (hpc : s.pc = 0x2ee8#64) (gd : GoodDigest) (r : Nat) (hr : r < 15)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 r) (hro : RodataAt s) (hgd : DigestInMem s gd) :
    HybRun s (pure ()) 1056 (fun t _ c =>
      t.pc = 0x2f48#64 ∧ t.getReg .x18 = BitVec.ofNat 64 (gd.owner r) ∧
      t.getReg .x19 = BitVec.ofNat 64 (gd.ch.leaf r) ∧ t.getReg .x21 = BitVec.ofNat 64 (nOwners gd.pos.U r) ∧
      t.getReg .x23 = BitVec.ofNat 64 6 ∧ FDigs t r (gd.ch.digits r) ∧
      RegsPreserved (callerClob ++ [.x18, .x19, .x20, .x21, .x23]) s t ∧ MemEqOutside [(0x1240, 0x1260)] s t ∧
      c.cycles ≤ 1080 ∧ c.blocks = 0 ∧ c.calls = 0) := by
  obtain ⟨t1, s1, p1, a1, a10, a11, a12, a18, a19, r1, m1⟩ := runR s hpc r hr h22
  have hro1 : RodataAt t1 := fun i hi => (m1 _).trans (hro i hi)
  have hpl := CodeW.Dig.digits_plain hr (gd.ch.wd ⟨r, hr⟩).isLt
  have hcw := hU t1 r (CodeW.Dig.plainNo r (gd.ch.wd ⟨r, hr⟩).val) p1 hr hpl.1 hro1 a10 (a11.trans (hgd.words ⟨r, hr⟩)) a12
  refine hsrun s1 (hcw.then_steps_var (M := 13) fun t2 _ c2 ⟨hc2c, hc2b, hc2ca, ⟨p2, r2, m2⟩, hf⟩ _ => ?_) (by decide)
  have e2 : t2.getMem (ADDR_UINIT + 8#64) = BitVec.ofNat 64 gd.pos.uLog :=
    (getMem_frame m2 (n := 0x1118) (by decide) (by decide)).trans ((m1 _).trans hgd.uLog)
  obtain ⟨t3, k3, hk3, s3, p3, a21, a23, r3, m3⟩ := runN t2 (by rw [p2, a1]; rfl) gd.pos r hr
    ((r2 _ (by decide)).trans ((r1 _ (by decide)).trans h22)) e2
  refine ⟨k3, k3, t3, hk3, s3, fun hk hc hkle hcle c0 hc0s hc0c hc0b hc0ca => ?_⟩
  refine ⟨p3, ?_, ?_, a21, a23, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [r3 _ (by decide), r2 _ (by decide), a18]; exact hgd.owners r hr
  · rw [r3 _ (by decide), r2 _ (by decide), a19]; exact hgd.leaves r hr
  · intro d hd; rw [m3, CodeW.Choice.digits, dif_pos hr, hpl.2]; exact hf d hd
  · exact (r1.trans r2 (c := callerClob ++ [.x18, .x19, .x20, .x21, .x23]) (by decide) (by decide)).trans r3 (fun _ h => h) (by decide)
  · intro a ha; rw [m3, m2 a ha, m1]
  · simp only [ExecCost.add]; omega
  · simp only [ExecCost.add, hc2b, hc0b]
  · simp only [ExecCost.add, hc2ca, hc0ca]

end ShrincsGolfCandidate.S2769.Machine.FtsSignP
