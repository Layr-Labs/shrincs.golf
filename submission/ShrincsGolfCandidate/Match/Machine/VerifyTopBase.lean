import ShrincsGolfCandidate.Match.Machine.FtsVerTree
import ShrincsGolfCandidate.Match.Machine.Iface

section
-- From FtsVer.lean
/-! # Lane V1: `bgs_verify` -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds

set_option maxRecDepth 8000

theorem bgsVerify_spec (s : MachineState) (hpc : s.pc = VF_PC_bgs_verify) (hgp : s.getReg .x3 = 0x1000#64) (htp : s.getReg .x4 = 0x1000000#64) (gd : GoodDigest) (p : ParsedSig) (hro : RodataAt s) (hsig : SigInMem s p)
    (hgd : DigMem s gd) (hsl : SlotsInMem s gd.pos p) (hdig : ∀ j, p.hi j < 135) (hnon : p.non 4 < 256) (hsp : StackOK s 144) (hhi : (s.getReg .x2).toNat ≤ RO_R0) :
    SimRun verifyImage s (ftsVerifyM gd p) 28400 (fun t r c =>
      (t.pc = VF_PC_ht_verify ∧ t.getReg .x2 = BitVec.ofNat 64 ((s.getReg .x2).toNat - 144) ∧ RegsPreserved (.x2 :: allClob) s t ∧
        MemEqOutside [(0x1000, 0x1060), (0x1240, 0x1260), stk s 144] s t) ∧ NodeRegs t .x12 .x13 .x14 r.1 ∧ NodeRegs t .x15 .x16 .x17 r.2 ∧
      t.getReg .x22 = BitVec.ofNat 64 (0x30a0 + 32 * gd.pos.uLog) ∧ nodeHiBit r.1 = 0 ∧ nodeHiBit r.2 = 0 ∧ Cost c 28400 600) := by
  obtain ⟨h8, hlo, -⟩ := hsp
  have hsub : s.getReg .x2 + 18446744073709551472#64 = BitVec.ofNat 64 ((s.getReg .x2).toNat - 144) := S2795.Machine.VfCommonHelpers.bv_add_neg_imm (k := 144) (by omega)
  have hn : (BitVec.ofNat 64 ((s.getReg .x2).toNat - 144)).toNat = (s.getReg .x2).toNat - 144 := bv_ofNat_toNat_of_lt (by omega)
  let e : FtsVerP.Env gd p := ⟨s, BitVec.ofNat 64 ((s.getReg .x2).toNat - 144), s.getMem (BitVec.ofNat 64 ((s.getReg .x2).toNat - 144)), hgp, htp, hro, hsig, hgd, hsl, hdig, hnon, by rw [hn]; omega, by rw [hn]; omega,
    by rw [hn]; omega⟩
  refine SimRun.conseq (FtsVerP.whole (e := e) rfl hpc hsub rfl) (by decide) ?_
  rintro t r c ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, hc⟩ _
  refine ⟨⟨h1, h2, h3, h4.mono fun a ha rng hr => ?_⟩, h5, h6, h7, h8, h9, hc⟩
  have hs := ha (stk s 144) (by simp)
  simp only [FtsVerP.Env.rg, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact ha _ (by simp)
  · exact ha _ (by simp)
  · simp only [stk] at hs
    simp only [e, hn]; omega

end ShrincsGolfCandidate.S2769.Machine
end

/-!
# The verify program: tools

`Sim` is `SimRun` in the verify image with a bound `n` for steps and `K` for cycles besides the hash calls. `EqOn rs s t` says that `s` and `t` hold
the same words in the ranges `rs`.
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

/-! ### Simulation -/

def Sim (s : MachineState) {α : Type} (ideal : OracleComp HashSpec α) (n K : Nat) (Q : MachineState → α → Prop) : Prop :=
  SimRun verifyImage s ideal n (fun t r c => Q t r ∧ c.cycles ≤ ORACLE_QUERY_RISCV_CYCLES * c.blocks + K)

theorem Sim.mono {s : MachineState} {α : Type} {i : OracleComp HashSpec α} {n K n' K' : Nat} {Q : MachineState → α → Prop}
    (h : Sim s i n K Q) (hn : n ≤ n') (hK : K ≤ K') : Sim s i n' K' Q :=
  SimRun.conseq h hn fun _ _ _ ⟨hq, h1⟩ _ => ⟨hq, by omega⟩

theorem Sim.pure {s : MachineState} {α : Type} {a : α} {Q : MachineState → α → Prop} (h : Q s a) : Sim s (pure a) 0 0 Q :=
  (SimRun.of_steps_val a (Steps.refl s)).conseq le_rfl fun t b c ⟨ht, hb, hc⟩ _ => by subst ht hb hc; exact ⟨h, by simp⟩

theorem Sim.steps {s t : MachineState} {k cyc : Nat} {α : Type} {i : OracleComp HashSpec α} {n K : Nat} {Q : MachineState → α → Prop}
    (hs : Steps verifyImage s k cyc t) (b : Nat) (h1 : k ≤ b) (h2 : cyc ≤ b) (h : Sim t i n K Q) : Sim s i (b + n) (b + K) Q :=
  (SimRun.steps_then hs h).conseq (by omega) fun u a c ⟨c', ⟨hq, h3⟩, _, hc⟩ _ => by
    subst hc; exact ⟨hq, by simp only [ExecCost.add, Nat.zero_add]; omega⟩

theorem Sim.bind {s : MachineState} {α β : Type} {i : OracleComp HashSpec α} {j : α → OracleComp HashSpec β} {n K n' K' : Nat}
    {P : MachineState → α → Prop} {Q : MachineState → β → Prop}
    (h : Sim s i n K P) (h' : ∀ t a, P t a → Sim t (j a) n' K' Q) : Sim s (i >>= j) (n + n') (K + K') Q :=
  SimRun.bind_flat h fun t a c ⟨hp, h1⟩ _ => (h' t a hp).conseq le_rfl fun u b c' ⟨hq, h3⟩ _ =>
    ⟨hq, by simp only [ExecCost.add, Nat.mul_add] at *; omega⟩

/-! ### Memory ranges -/

def EqOn (rs : List (Nat × Nat)) (s t : MachineState) : Prop := ∀ a : Word, (∃ r ∈ rs, r.1 ≤ a.toNat ∧ a.toNat < r.2) → t.getMem a = s.getMem a

def disj (rs ws : List (Nat × Nat)) : Bool := rs.all fun r => ws.all fun w => decide (r.2 ≤ w.1) || decide (w.2 ≤ r.1)

theorem eqOn {rs ws : List (Nat × Nat)} {s t : MachineState} (h : MemEqOutside ws s t) (d : disj rs ws = true) : EqOn rs s t := by
  rintro a ⟨r, hr, h1, h2⟩
  refine h a fun w hw => ?_
  have := List.all_eq_true.mp (List.all_eq_true.mp d r hr) w hw
  simp only [Bool.or_eq_true, decide_eq_true_eq] at this
  omega

theorem EqOn.trans {rs : List (Nat × Nat)} {s t u : MachineState} (h : EqOn rs s t) (h' : EqOn rs t u) : EqOn rs s u :=
  fun a ha => (h' a ha).trans (h a ha)

/-- One word, with its address as a number. -/
theorem EqOn.at {rs : List (Nat × Nat)} {s t : MachineState} (h : EqOn rs s t) (a : Nat) (ha : a < 2 ^ 64) (hr : ∃ r ∈ rs, r.1 ≤ a ∧ a < r.2) :
    t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := h _ (by rwa [bv_ofNat_toNat_of_lt ha])

theorem EqOn.two {rs : List (Nat × Nat)} {s t : MachineState} (h : EqOn rs s t) (b k : Nat) (ha : b + k < 2 ^ 64) (hr : ∃ r ∈ rs, r.1 ≤ b + k ∧ b + k < r.2) :
    t.getMem (BitVec.ofNat 64 b + BitVec.ofNat 64 k) = s.getMem (BitVec.ofNat 64 b + BitVec.ofNat 64 k) := by
  rw [bv_ofNat_add]; exact h.at _ ha hr

theorem EqOn.three {rs : List (Nat × Nat)} {s t : MachineState} (h : EqOn rs s t) (b k j : Nat) (ha : b + k + j < 2 ^ 64)
    (hr : ∃ r ∈ rs, r.1 ≤ b + k + j ∧ b + k + j < r.2) :
    t.getMem (BitVec.ofNat 64 b + BitVec.ofNat 64 k + BitVec.ofNat 64 j) = s.getMem (BitVec.ofNat 64 b + BitVec.ofNat 64 k + BitVec.ofNat 64 j) := by
  rw [bv_ofNat_add]; exact h.two _ _ ha hr

def roR : List (Nat × Nat) := [(RO_R0, RODATA_LO + 1424)]
def ioR : List (Nat × Nat) := [(32, 80)]
/-- The signature as received. -/
def rawR : List (Nat × Nat) := [(80, 2856)]
def sigR : List (Nat × Nat) := [(0x1060, 0x10e0), (0x1a00, 0x30a0)]
def dgR : List (Nat × Nat) := [(0x10e0, 0x1120), (0x1400, 0x1578)]
def slR : List (Nat × Nat) := [(0x30a0, 0x3520)]
def houtR : List (Nat × Nat) := [(0x1040, 0x1060)]
def atR : List (Nat × Nat) := [(0x3520, 0x3540)]

theorem ro_keep {s t : MachineState} (h : RodataAt s) (e : EqOn roR s t) : RodataAt t := fun i hi =>
  (e.at (RODATA_LO + 8 * i) (by unfold RODATA_LO; omega) ⟨_, List.mem_singleton.mpr rfl, by simp only; unfold RO_R0 RODATA_LO; omega, by simp only; omega⟩).trans (h i hi)
theorem mt_keep {s t : MachineState} (h : CodeW.Dig.M.MidTabAt s) (e : EqOn roR s t) : CodeW.Dig.M.MidTabAt t where
  r0 i hi := (e.at (0xffe4f0 + 8 * i) (by omega) ⟨_, List.mem_singleton.mpr rfl, by simp only; unfold RO_R0; omega, by simp only; unfold RODATA_LO; omega⟩).trans (h.r0 i hi)
  r1 i hi := (e.at (0xffe5f0 + 8 * i) (by omega) ⟨_, List.mem_singleton.mpr rfl, by simp only; unfold RO_R0; omega, by simp only; unfold RODATA_LO; omega⟩).trans (h.r1 i hi)
  r14 i hi := (e.at (0xffe6f0 + 8 * i) (by omega) ⟨_, List.mem_singleton.mpr rfl, by simp only; unfold RO_R0; omega, by simp only; unfold RODATA_LO; omega⟩).trans (h.r14 i hi)
  mid i hi := (e.at (0xfff970 + 8 * i) (by omega) ⟨_, List.mem_singleton.mpr rfl, by simp only; unfold RO_R0; omega, by simp only; unfold RODATA_LO; omega⟩).trans (h.mid i hi)

theorem pk_keep {s t : MachineState} {pk : PublicKey} (h : PkInMem s pk) (e : EqOn ioR s t) : PkInMem t pk :=
  ⟨(e.at 32 (by decide) (by decide)).trans h.1, (e.at 40 (by decide) (by decide)).trans h.2⟩
theorem msg_keep {s t : MachineState} {m : Message} (h : MsgInMem s m) (e : EqOn ioR s t) : MsgInMem t m := fun i hi =>
  (e.at (48 + 8 * i) (by omega) ⟨_, List.mem_singleton.mpr rfl, by simp only; omega, by simp only; omega⟩).trans (h i hi)
theorem hout_keep {s t : MachineState} {a : BitVec 256} (h : HoutAt s a) (e : EqOn houtR s t) : HoutAt t a := fun i hi =>
  (e.two 0x1040 (8 * i) (by omega) ⟨_, List.mem_singleton.mpr rfl, by simp only; omega, by simp only; omega⟩).trans (h i hi)

theorem node_keep {rs : List (Nat × Nat)} {s t : MachineState} {a : Nat} {nd : Node} (h : NodeAt s (BitVec.ofNat 64 a) nd) (e : EqOn rs s t) (ha : a + 24 < 2 ^ 64)
    (hr : ∃ r ∈ rs, r.1 ≤ a ∧ a + 24 ≤ r.2) : NodeAt t (BitVec.ofNat 64 a) nd := by
  obtain ⟨r, hr, h1, h2⟩ := hr
  exact ⟨(e.at a (by omega) ⟨r, hr, h1, by omega⟩).trans h.1, (e.two a 8 (by omega) ⟨r, hr, by omega, by omega⟩).trans h.2.1,
    (e.two a 16 (by omega) ⟨r, hr, by omega, by omega⟩).trans h.2.2⟩

theorem sig_keep {s t : MachineState} {p : ParsedSig} (h : SigInMem s p) (e : EqOn sigR s t) : SigInMem t p := by
  have m1 : ((0x1060, 0x10e0) : Nat × Nat) ∈ sigR := by simp [sigR]
  have m2 : ((0x1a00, 0x30a0) : Nat × Nat) ∈ sigR := by simp [sigR]
  exact {
    r0 := (e.at 0x1060 (by decide) (by decide)).trans h.r0
    r1 := (e.two 0x1060 8 (by decide) (by decide)).trans h.r1
    ctr := fun l => (e.two 0x1070 (8 * l.val) (by omega) ⟨_, m1, by simp only; omega, by simp only; omega⟩).trans (h.ctr l)
    top := ⟨(e.at 0x1090 (by decide) (by decide)).trans h.top.1, (e.two 0x1090 8 (by decide) (by decide)).trans h.top.2⟩
    carried := fun c hc => ⟨(e.two 0x1090 (16 * (c + 1)) (by omega) ⟨_, m1, by simp only; omega, by simp only; omega⟩).trans (h.carried c hc).1,
      (e.three 0x1090 (16 * (c + 1)) 8 (by omega) ⟨_, m1, by simp only; omega, by simp only; omega⟩).trans (h.carried c hc).2⟩
    chains := fun i hi => node_keep (h.chains i hi) e (by unfold slotA; omega) ⟨_, m2, by simp only [slotA]; omega, by simp only [slotA]; omega⟩
    nonce := fun c hc => (e.two 0x1a00 (8 * (4 + c)) (by omega) ⟨_, m2, by simp only; omega, by simp only; omega⟩).trans (h.nonce c hc)
    hi := fun j => by
      have hj : j.val < 36 := j.isLt
      exact (e.two 0x1a00 (8 * (149 + j.val)) (by omega) ⟨_, m2, by simp only; omega, by simp only; omega⟩).trans (h.hi j) }

theorem slot_keep {rs : List (Nat × Nat)} {s t : MachineState} {a v b : Nat} (h : SlotAt s a v b) (e : EqOn rs s t) (ha : a + 32 < 2 ^ 64)
    (hr : ∃ r ∈ rs, r.1 ≤ a ∧ a + 32 ≤ r.2) : SlotAt t a v b := by
  obtain ⟨r, hr, h1, h2⟩ := hr
  exact ⟨(e.at a (by omega) ⟨r, hr, h1, by omega⟩).trans h.lo, (e.at (a + 8) (by omega) ⟨r, hr, by omega, by omega⟩).trans h.hi,
    (e.at (a + 24) (by omega) ⟨r, hr, by omega, by omega⟩).trans h.mask⟩
theorem slots_keep {s t : MachineState} {q : HTPos} {p : ParsedSig} (h : SlotsInMem s q p) (e : EqOn slR s t) : SlotsInMem t q p := fun j hj =>
  slot_keep (h j hj) e (by unfold mnodeA; omega) ⟨_, List.mem_singleton.mpr rfl, by simp only [mnodeA]; omega, by simp only [mnodeA]; omega⟩
theorem top_keep {s t : MachineState} {v : Nat} (h : TopSlot s v) (e : EqOn atR s t) : TopSlot t v := slot_keep h e (by decide) (by decide)

/-- The received signature, read again. -/
theorem raw_keep {s t : MachineState} (e : EqOn rawR s t) : readBuffer t 80 S_BYTES = readBuffer s 80 S_BYTES := by
  unfold readBuffer
  refine congrArg _ (Finset.sum_congr rfl fun i hi => ?_)
  have h := Finset.mem_range.mp hi
  obtain ⟨q, b, hb, hq⟩ : ∃ q b, b < 8 ∧ 80 + i = 8 * q + b := ⟨(80 + i) / 8, (80 + i) % 8, by omega, by omega⟩
  simp only [S_BYTES] at h
  rw [hq, FtsVerP.byteAt _ (8 * q) b (by omega) hb (by omega), FtsVerP.byteAt _ (8 * q) b (by omega) hb (by omega),
    e.at (8 * q) (by omega) ⟨_, List.mem_singleton.mpr rfl, by simp only; omega, by simp only; omega⟩]

theorem dg_keep {s t : MachineState} {gd : GoodDigest} (h : DigMem s gd) (e : EqOn dgR s t) : DigMem t gd := by
  have m1 : ((0x10e0, 0x1120) : Nat × Nat) ∈ dgR := by simp [dgR]
  have m3 : ((0x1400, 0x1578) : Nat × Nat) ∈ dgR := by simp [dgR]
  exact {
    pos := (e.at 0x10e0 (by decide) (by decide)).trans h.pos
    leaf := fun l hl => (e.two 0x10e0 (8 + 8 * l) (by omega) ⟨_, m1, by simp only; omega, by simp only; omega⟩).trans (h.leaf l hl)
    own0 := (e.at 0x1110 (by decide) (by decide)).trans h.own0
    uLog := (e.two 0x1110 8 (by decide) (by decide)).trans h.uLog
    leaves := fun l hl => (e.two 0x1400 (8 * l) (by omega) ⟨_, m3, by simp only; omega, by simp only; omega⟩).trans (h.leaves l hl)
    owners := fun l hl => (e.two 0x1480 (8 * l) (by omega) ⟨_, m3, by simp only; omega, by simp only; omega⟩).trans (h.owners l hl)
    words := fun l => (e.two 0x1500 (8 * l.val) (by omega) ⟨_, m3, by simp only; omega, by simp only; omega⟩).trans (h.words l) }

theorem dp_keep {s t : MachineState} {b w V : Nat} (h : DpInMem s b w V) (e : EqOn [(b, b + 0x18000)] s t) (hb : b < 2 ^ 32) (hV : V ≤ 900) :
    DpInMem t b w V := fun k hk x hx =>
  (e.at _ (by omega) ⟨_, List.mem_singleton.mpr rfl, by simp only; omega, by simp only; omega⟩).trans (h k hk x hx)

theorem zero_keep {s t : MachineState} {b n : Nat} (h : ∀ a : Word, b ≤ a.toNat → a.toNat < b + n → s.getMem a = 0) (e : EqOn [(b, b + n)] s t) :
    ∀ a : Word, b ≤ a.toNat → a.toNat < b + n → t.getMem a = 0 := fun a h1 h2 =>
  (e a ⟨_, List.mem_singleton.mpr rfl, h1, h2⟩).trans (h a h1 h2)

/-! ### Blocks of the program -/

def pvIdx (k : Nat) : Nat := k - (if 45 < k then 1 else 0) - (if 49 < k then 1 else 0)
abbrev PV (k : Nat) : Word :=
  let j := pvIdx k
  if j ≤ 14 then VF_PC_vf_start_0 + BitVec.ofNat 64 (4 * (j - 1))
  else if j ≤ 17 then VF_PC_vf_start_1 + BitVec.ofNat 64 (4 * (j - 15))
  else if j ≤ 41 then VF_PC_vf_start_2 + BitVec.ofNat 64 (4 * (j - 18))
  else if j ≤ 49 then VF_PC_vf_start_3 + BitVec.ofNat 64 (4 * (j - 42))
  else VF_PC_vf_start_4 + BitVec.ofNat 64 (4 * (j - 50))

abbrev pvPiece (k len : Nat) : Prop :=
  let j := pvIdx k
  (1 ≤ j ∧ j + len ≤ 14) ∨ (15 ≤ j ∧ j + len ≤ 17) ∨ (18 ≤ j ∧ j + len ≤ 41) ∨ (42 ≤ j ∧ j + len ≤ 49) ∨ (50 ≤ j ∧ j + len ≤ 58)

theorem mainCut (k len : Nat) (h : pvPiece k len) :
    CodeAt verifyImage (PV k) ((CODE_vf_start.drop (pvIdx k)).take len) := by
  have hlen : CODE_vf_start.length = 58 := rfl
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hpc : PV k = VF_PC_vf_start_0 + BitVec.ofNat 64 (4 * (pvIdx k - 1)) := by
      simp only [PV, if_pos (show pvIdx k ≤ 14 by omega)]
    rw [hpc]
    have cut := CodeAt.sub codeAt_VF_vf_start_0 (pvIdx k - 1) len (by rw [List.length_take, List.length_drop]; omega)
    have words : (((CODE_vf_start.drop 1).take 13).drop (pvIdx k - 1)).take len = (CODE_vf_start.drop (pvIdx k)).take len := by
      rw [List.drop_take, List.drop_drop, show 1 + (pvIdx k - 1) = pvIdx k by omega, List.take_take, Nat.min_eq_left (by omega)]
    rwa [words] at cut
  · have hpc : PV k = VF_PC_vf_start_1 + BitVec.ofNat 64 (4 * (pvIdx k - 15)) := by
      simp only [PV, if_neg (show ¬ pvIdx k ≤ 14 by omega), if_pos (show pvIdx k ≤ 17 by omega)]
    rw [hpc]
    have cut := CodeAt.sub codeAt_VF_vf_start_1 (pvIdx k - 15) len (by rw [List.length_take, List.length_drop]; omega)
    have words : (((CODE_vf_start.drop 15).take 2).drop (pvIdx k - 15)).take len = (CODE_vf_start.drop (pvIdx k)).take len := by
      rw [List.drop_take, List.drop_drop, show 15 + (pvIdx k - 15) = pvIdx k by omega, List.take_take, Nat.min_eq_left (by omega)]
    rwa [words] at cut
  · have hpc : PV k = VF_PC_vf_start_2 + BitVec.ofNat 64 (4 * (pvIdx k - 18)) := by
      simp only [PV, if_neg (show ¬ pvIdx k ≤ 14 by omega), if_neg (show ¬ pvIdx k ≤ 17 by omega), if_pos (show pvIdx k ≤ 41 by omega)]
    rw [hpc]
    have cut := CodeAt.sub codeAt_VF_vf_start_2 (pvIdx k - 18) len (by rw [List.length_take, List.length_drop]; omega)
    have words : (((CODE_vf_start.drop 18).take 23).drop (pvIdx k - 18)).take len = (CODE_vf_start.drop (pvIdx k)).take len := by
      rw [List.drop_take, List.drop_drop, show 18 + (pvIdx k - 18) = pvIdx k by omega, List.take_take, Nat.min_eq_left (by omega)]
    rwa [words] at cut
  · have hpc : PV k = VF_PC_vf_start_3 + BitVec.ofNat 64 (4 * (pvIdx k - 42)) := by
      simp only [PV, if_neg (show ¬ pvIdx k ≤ 14 by omega), if_neg (show ¬ pvIdx k ≤ 17 by omega), if_neg (show ¬ pvIdx k ≤ 41 by omega), if_pos (show pvIdx k ≤ 49 by omega)]
    rw [hpc]
    have cut := CodeAt.sub codeAt_VF_vf_start_3 (pvIdx k - 42) len (by rw [List.length_take, List.length_drop]; omega)
    have words : (((CODE_vf_start.drop 42).take 7).drop (pvIdx k - 42)).take len = (CODE_vf_start.drop (pvIdx k)).take len := by
      rw [List.drop_take, List.drop_drop, show 42 + (pvIdx k - 42) = pvIdx k by omega, List.take_take, Nat.min_eq_left (by omega)]
    rwa [words] at cut
  · have hpc : PV k = VF_PC_vf_start_4 + BitVec.ofNat 64 (4 * (pvIdx k - 50)) := by
      simp only [PV, if_neg (show ¬ pvIdx k ≤ 14 by omega), if_neg (show ¬ pvIdx k ≤ 17 by omega), if_neg (show ¬ pvIdx k ≤ 41 by omega), if_neg (show ¬ pvIdx k ≤ 49 by omega)]
    rw [hpc]
    have cut := CodeAt.sub codeAt_VF_vf_start_4 (pvIdx k - 50) len (by rw [List.length_drop]; omega)
    have words : ((CODE_vf_start.drop 50).drop (pvIdx k - 50)).take len = (CODE_vf_start.drop (pvIdx k)).take len := by
      rw [List.drop_drop, show 50 + (pvIdx k - 50) = pvIdx k by omega]
    rwa [words] at cut

theorem blk {cfg : Config} {k len fuel : Nat} {r : Result} (hrun : symRun cfg ((CODE_vf_start.drop (pvIdx k)).take len) (PV k) fuel = some r)
    (h : pvPiece k len) (s : MachineState) (hpc : s.pc = PV k) (ho : r.obligs s) : Steps verifyImage s r.steps r.cycles (r.toState s) :=
  symRun_sound hrun (mainCut k len h) s hpc ho

shrincs_block v1 := symRun { noAlias := true } ((CODE_vf_start.drop (pvIdx 1)).take 7) (PV 1) 40
shrincs_block vLoop := symRun { noAlias := true } ((CODE_vf_start.drop (pvIdx 8)).take 5) (PV 8) 40
shrincs_block v13 := symRun {} ((CODE_vf_start.drop (pvIdx 13)).take 1) (PV 13) 40
shrincs_block v26 := symRun {} ((CODE_vf_start.drop (pvIdx 15)).take 1) (PV 15) 40
shrincs_block v27 := symRun {} ((CODE_vf_start.drop (pvIdx 16)).take 1) (PV 16) 40
shrincs_block v29 := symRun {} ((CODE_vf_start.drop (pvIdx 18)).take 17) (PV 18) 40
shrincs_block v50 := symRun {} ((CODE_vf_start.drop (pvIdx 35)).take 6) (PV 35) 40
shrincs_block v62 := symRun {} ((CODE_vf_start.drop (pvIdx 42)).take 4) (PV 42) 40
shrincs_block v73 := symRun {} ((CODE_vf_start.drop (pvIdx 47)).take 3) (PV 47) 40
shrincs_block v86 := symRun {} ((CODE_vf_start.drop (pvIdx 52)).take 3) (PV 52) 40
shrincs_block v91 := symRun {} ((CODE_vf_start.drop (pvIdx 55)).take 4) (PV 55) 40

end ShrincsGolfCandidate.S2769.Machine.VerifyTopP
