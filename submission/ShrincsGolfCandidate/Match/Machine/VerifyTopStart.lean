import ShrincsGolfCandidate.Match.Machine.Rodec
import ShrincsGolfCandidate.Match.Machine.MtExpand
import ShrincsGolfCandidate.Match.Machine.Iface
import ShrincsGolfCandidate.Match.Machine.FtsVer
import ShrincsGolfCandidate.Match.Machine.Dig
import ShrincsGolfCandidate.Match.Machine.WotsDp
import ShrincsGolfCandidate.Match.Bind2Codec

section -- VfBoot
namespace ShrincsGolfCandidate.S2769.Machine.Rodec

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

private theorem rowRecipeAt : CodeAt verifyImage 0x1000#64 verifyCode :=
  ⟨by decide, by decide, by decide +kernel, List.prefix_rfl⟩

private def rowRecipeBootExitWords : List (BitVec 32) := [0x4f018113#32, 0x000011b7#32]
shrincs_block rowRecipeBootExit := symRun {} rowRecipeBootExitWords 0x10f8#64 2

private theorem rowRecipeMtAt : CodeAt verifyImage 0x1000#64 MtExpand.words := by
  have cut := CodeAt.sub rowRecipeAt 0 29 (by decide +kernel)
  have words : (verifyCode.drop 0).take 29 = MtExpand.words := by decide +kernel
  rwa [words] at cut

private theorem rowRecipeRodAt : CodeAt verifyImage 0x1074#64 Rodec.rodecCode := by
  have cut := CodeAt.sub rowRecipeAt 29 19 (by decide +kernel)
  have words : (verifyCode.drop 29).take 19 = Rodec.rodecCode := by decide +kernel
  rwa [words] at cut

private theorem rowRecipeLzAt : CodeAt verifyImage 0x10c0#64 NibbleTail.vfWords := by
  have cut := CodeAt.sub rowRecipeAt 48 14 (by decide +kernel)
  have words : (verifyCode.drop 48).take 14 = NibbleTail.vfWords := by decide +kernel
  rwa [words] at cut

private theorem rowRecipeBootExitAt : CodeAt verifyImage 0x10f8#64 rowRecipeBootExitWords := by
  have cut := CodeAt.sub rowRecipeAt 62 2 (by decide +kernel)
  have words : (verifyCode.drop 62).take 2 = rowRecipeBootExitWords := by decide +kernel
  rwa [words] at cut

/-- The relocated boot starts directly at 0x1000 and falls through to unpacking. -/
theorem vf_rodec (s : MachineState) (hpc : s.pc = 0x1000#64) (hsp : s.getReg .x2 = 0xfffdf0#64) (hin : BootAt s) :
    ∃ t, Steps verifyImage s 13230 13230 t ∧ t.pc = VF_PC_unpack_sig ∧
      t.getReg .x1 = s.getReg .x1 ∧ t.getReg .x2 = BitVec.ofNat 64 RO_R0 ∧
      t.getReg .x3 = 0x1000#64 ∧ t.getReg .x4 = 0x1000000#64 ∧ VfTabsAt t ∧
      (∀ a : Word, a.toNat < RO_R0 → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x2, .x3, .x4, .x5, .x6, .x7, .x10, .x17, .x28, .x29, .x30, .x31] s t := by
  obtain ⟨z, hz, zpc, zsp, z6, z4, z3, z29, hleb, zr0, zr1, zr14, zmt, zm, zr⟩ :=
    MtExpand.run rowRecipeMtAt s hpc hsp hin
  obtain ⟨s2, h2p, s2pc, s2sp, s2dst, mainWords, mainMem, mainRegs⟩ :=
    rd_run_psteps (P := fun _ => True) rowRecipeRodAt (fun _ _ => trivial) 0xfffe7e (by decide) (by decide) z (zpc.trans (by decide)) zsp z6 z4 z29
      (fun i hi => hleb i (by omega))
  have h2 := h2p.toSteps
  have htail_src : ∀ j < 119, s2.getByte (BitVec.ofNat 64 (0xffff80 + j)) = NibbleTail.lzData j := by
    intro j hj
    have hkeep : s2.getByte (BitVec.ofNat 64 (0xffff80 + j)) = z.getByte (BitVec.ofNat 64 (0xffff80 + j)) := by
      unfold MachineState.getByte
      rw [mainMem _ (.inr (by rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega))]
    rw [hkeep, show 0xffff80 + j = 0xfffe7e + (258 + j) by omega, hleb (258 + j) (by omega)]; rfl
  have hpre : ∀ m < 824, s2.getByte (BitVec.ofNat 64 (0xfffa70 + m)) = NibbleTail.roByte m := by
    intro m hm
    have hdw := mainWords (m / 8) (by omega)
    unfold MachineState.getByte NibbleTail.roByte
    have hal : alignToDword (BitVec.ofNat 64 (0xfffa70 + m)) = BitVec.ofNat 64 (0xfffa70 + 8 * (m / 8)) := by
      apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega
    have hbo : byteOffset (BitVec.ofNat 64 (0xfffa70 + m)) = m % 8 := by
      unfold byteOffset; rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt (by omega), show (7#64 : Word).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
    rw [hal, hbo, hdw]
  have hs2x4 : s2.getReg .x4 = 0x1000000#64 := (mainRegs .x4 (by decide)).trans z4
  obtain ⟨u, hrun_p, up, ur, uRo, um⟩ := NibbleTail.run_vf_psteps (P := fun _ => True) rowRecipeLzAt (fun _ _ => trivial) 0xffff80 (by decide) (by decide) s2
    (s2pc.trans (by decide)) s2sp s2dst hs2x4 htail_src hpre
  have hrun := hrun_p.toSteps
  have hx := symRun_sound rowRecipeBootExit rowRecipeBootExitAt u (up.trans (by decide)) trivial
  set t := rowRecipeBootExit.res.toState u
  have tr : RegsPreserved [.x2, .x3] u t := SymState.regsPreserved (by decide) u _
  have tm : ∀ a, t.getMem a = u.getMem a := fun a => rfl
  have tm0 : ∀ a : Word, a.toNat < 0xfffda8 → t.getMem a = s2.getMem a :=
    fun a ha => (tm a).trans (um a ha)
  let clobbered : List Reg := [.x2, .x3, .x4, .x5, .x6, .x7, .x10, .x17, .x28, .x29, .x30, .x31]
  have r2 : RegsPreserved clobbered s s2 := by
    exact zr.trans mainRegs (by decide) (by decide)
  have ru : RegsPreserved clobbered s u := r2.trans ur (fun _ h => h) (by decide)
  have clob : RegsPreserved clobbered s t := ru.trans tr (fun _ h => h) (by decide)
  refine ⟨t, Steps.of_eq (((hz.trans h2).trans hrun).trans hx) rfl rfl, rfl,
    ?_, ?_, rfl, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, clob⟩
  · exact clob .x1 (by decide)
  · have hu3 := (ur .x3 (by decide)).trans ((mainRegs .x3 (by decide)).trans z3)
    change u.getReg .x3 + 0x4f0#64 = BitVec.ofNat 64 RO_R0
    rw [hu3]; decide
  · rw [tr .x4 (by decide), ur .x4 (by decide), hs2x4]
  · intro k hk
    have he : (BitVec.ofNat 64 (0xffe4f0 + 8 * k)).toNat = 0xffe4f0 + 8 * k := bv_ofNat_toNat_of_lt (by omega)
    rw [tm0 _ (by omega), mainMem _ (.inl (by omega))]; exact zr0 k hk
  · intro k hk
    have he : (BitVec.ofNat 64 (0xffe5f0 + 8 * k)).toNat = 0xffe5f0 + 8 * k := bv_ofNat_toNat_of_lt (by omega)
    rw [tm0 _ (by omega), mainMem _ (.inl (by omega))]; exact zr1 k hk
  · intro k hk
    have he : (BitVec.ofNat 64 (0xffe6f0 + 8 * k)).toNat = 0xffe6f0 + 8 * k := bv_ofNat_toNat_of_lt (by omega)
    rw [tm0 _ (by omega), mainMem _ (.inl (by omega))]; exact zr14 k hk
  · intro k hk
    have he : (BitVec.ofNat 64 (0xfff970 + 8 * k)).toNat = 0xfff970 + 8 * k := bv_ofNat_toNat_of_lt (by omega)
    rw [tm0 _ (by omega), mainMem _ (.inl (by omega))]; exact zmt k hk
  · intro k hk; rw [tm]; exact uRo k hk
  · intro a ha
    unfold RO_R0 at ha
    exact (tm0 a (by omega)).trans ((mainMem a (.inl (by omega))).trans (zm a (.inl ha)))

end ShrincsGolfCandidate.S2769.Machine.Rodec
end -- VfBoot

section -- VerifyTopBase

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

def pvIdx (k : Nat) : Nat := k - (if 234 < k then 1 else 0) - (if 238 < k then 1 else 0)
abbrev PV (k : Nat) : Word := VF_PC_vf_start + BitVec.ofNat 64 (4 * pvIdx k)

theorem mainCut (k len : Nat) (first : 1 ≤ pvIdx k) (inside : pvIdx k + len ≤ 238) :
    CodeAt verifyImage (PV k) ((CODE_vf_start.drop (pvIdx k)).take len) := by
  have cut := CodeAt.sub codeAt_VF_vf_start (pvIdx k - 1) len (by
    rw [show (CODE_vf_start.drop 1).length = 237 by decide]; omega)
  have words : (((CODE_vf_start.drop 1).drop (pvIdx k - 1)).take len) = (CODE_vf_start.drop (pvIdx k)).take len := by
    rw [List.drop_drop, show 1 + (pvIdx k - 1) = pvIdx k by omega]
  have pc : VF_PC_vf_start + 4#64 + BitVec.ofNat 64 (4 * (pvIdx k - 1)) = PV k := by
    unfold PV
    rw [BitVec.add_assoc, show (4#64 : Word) = BitVec.ofNat 64 4 by rfl, bv_ofNat_add]
    congr 2
    omega
  rwa [words, pc] at cut

theorem blk {cfg : Config} {k len fuel : Nat} {r : Result} (hrun : symRun cfg ((CODE_vf_start.drop (pvIdx k)).take len) (PV k) fuel = some r)
    (h : pvIdx k + len ≤ 238) (s : MachineState) (hpc : s.pc = PV k) (ho : r.obligs s)
    (first : 1 ≤ pvIdx k := by decide) : Steps verifyImage s r.steps r.cycles (r.toState s) :=
  symRun_sound hrun (mainCut k len first h) s hpc ho

shrincs_block v1 := symRun { noAlias := true } ((CODE_vf_start.drop (pvIdx 1)).take 7) (PV 1) 40
shrincs_block vLoop := symRun { noAlias := true } ((CODE_vf_start.drop (pvIdx 8)).take 5) (PV 8) 40
shrincs_block v13 := symRun {} ((CODE_vf_start.drop (pvIdx 13)).take 1) (PV 13) 40
shrincs_block v25 := symRun {} ((CODE_vf_start.drop (pvIdx 14)).take 1) (PV 14) 40
shrincs_block v26 := symRun {} ((CODE_vf_start.drop (pvIdx 56)).take 1) (PV 56) 40
shrincs_block v27 := symRun {} ((CODE_vf_start.drop (pvIdx 57)).take 1) (PV 57) 40
shrincs_block v29 := symRun {} ((CODE_vf_start.drop (pvIdx 157)).take 17) (PV 157) 40
shrincs_block v50 := symRun {} ((CODE_vf_start.drop (pvIdx 174)).take 6) (PV 174) 40
shrincs_block v62 := symRun {} ((CODE_vf_start.drop (pvIdx 231)).take 4) (PV 231) 40
shrincs_block v73 := symRun {} ((CODE_vf_start.drop (pvIdx 236)).take 3) (PV 236) 40
theorem endCut (k len : Nat) (inside : k + len ≤ 8) :
    CodeAt verifyImage (VF_PC_vf_end + BitVec.ofNat 64 (4 * k)) ((CODE_vf_end.drop k).take len) :=
  CodeAt.sub codeAt_VF_vf_end k len (by rw [show CODE_vf_end.length = 8 by decide]; omega)

theorem blkEnd {cfg : Config} {k len fuel : Nat} {r : Result} (hrun : symRun cfg ((CODE_vf_end.drop k).take len) (VF_PC_vf_end + BitVec.ofNat 64 (4 * k)) fuel = some r)
    (h : k + len ≤ 8) (s : MachineState) (hpc : s.pc = VF_PC_vf_end + BitVec.ofNat 64 (4 * k)) (ho : r.obligs s) :
    Steps verifyImage s r.steps r.cycles (r.toState s) :=
  symRun_sound hrun (endCut k len h) s hpc ho

shrincs_block v86 := symRun {} (CODE_vf_end.take 3) (VF_PC_vf_end + BitVec.ofNat 64 (4 * 0)) 40
shrincs_block v91 := symRun {} ((CODE_vf_end.drop 3).take 4) (VF_PC_vf_end + BitVec.ofNat 64 (4 * 3)) 40

end ShrincsGolfCandidate.S2769.Machine.VerifyTopP

end -- VerifyTopBase

section -- VerifyTopRun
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

/-- The program stands at an exit call that answers `ok`, or a failed check has sent it below the code, where nothing can be fetched and the run fails. -/
def Done (t : MachineState) (ok : Bool) : Prop :=
  (fetch verifyImage t = some (.base .ECALL) ∧ t.getReg .x5 = 1#64 ∧ (t.getReg .x10 = 0#64 ↔ ok = true)) ∨
  (fetch verifyImage t = none ∧ ok = false)

theorem ecall_at (t : MachineState) (hpc : t.pc = VF_PC_vf_end + BitVec.ofNat 64 (4 * 7)) :
    fetch verifyImage t = some (.base .ECALL) := by
  exact (CodeAt.fetch_at (endCut 7 1 (by decide)) 0 _ rfl t (hpc.trans rfl)).trans decode_ecall

/-- A run ends at an exit call, or at a fetch outside the code, which fails at no cost. -/
theorem finish {s : MachineState} {α : Type} {ideal : OracleComp HashSpec α} {m fuel : Nat}
    {P : MachineState → α → ExecCost → Prop} {R : Execution → α → Nat → Nat → Prop}
    (hrun : SimRun verifyImage s ideal m P) (hfuel : m + 1 ≤ fuel)
    (hend : ∀ t a c, P t a c → c.steps ≤ m →
      (fetch verifyImage t = some (.base .ECALL) ∧ t.getReg .x5 = 1#64 ∧
        R { exit := if t.getReg .x10 = 0 then .success else .failure, state := t,
            cycles := c.cycles + 1, compressions := c.blocks } a c.blocks c.calls) ∨
      (fetch verifyImage t = none ∧
        R { exit := .failure, state := t, cycles := c.cycles, compressions := c.blocks } a c.blocks c.calls)) :
    ExecSim R (Riscv.execute verifyImage fuel s) ideal := by
  have hb : ideal >>= pure = ideal := bind_pure ideal
  rw [← hb]
  apply hrun fuel (by omega) pure R
  intro t a c hp hst
  have hfk : (fuel - c.steps - 1) + 1 = fuel - c.steps := by omega
  rcases hend t a c hp.1 hst with ⟨hf, ht0, hr⟩ | ⟨hf, hr⟩
  · rw [← hfk, execute_halt (fuel - c.steps - 1) hf ht0]
    apply ExecSim.pure
    simpa [Execution.charge, Nat.add_zero] using hr
  · have hx : Riscv.execute verifyImage ((fuel - c.steps - 1) + 1) t =
        pure { exit := .failure, state := t, cycles := 0, compressions := 0 } := by
      simp [Riscv.execute, hf]
    rw [← hfk, hx]
    apply ExecSim.pure
    simpa [Execution.charge] using hr

/-- Every failed check branches to `0xffc`, below the first instruction. -/
theorem fail_run (s : MachineState) (hpc : s.pc = 0xffc#64) : Sim s (pure false) 0 0 Done :=
  Sim.pure (.inr ⟨by unfold fetch; rw [hpc]; exact if_neg (by decide), rfl⟩)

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

theorem cmp_run (s : MachineState) (hpc : s.pc = VF_PC_vf_end) (hgp : s.getReg .x3 = 0x1000#64) (raw : PublicKey) (pk : PublicKey) (hh : KeyAt s raw) (hk : PkInMem s pk) :
    Sim s (pure (raw == pk)) 11 11 Done := by
  have e0 : s.getMem 4160#64 = raw.extractLsb' 0 64 := hh.1
  have e1 : s.getMem 4168#64 = raw.extractLsb' 64 64 := hh.2
  have p1 : (v86.res.toState s).pc = if (s.getMem 4160#64 != s.getMem 32#64) then 0xffc#64 else VF_PC_vf_end + BitVec.ofNat 64 (4 * 3) := by
    simp only [Result.toState_pc, v86.res, E.eval, CmpOp.eval, Addr.eval, hgp]; rfl
  rw [e0, hk.1] at p1
  rw [beq_two]
  refine Sim.steps (blkEnd (k := 0) (len := 3) v86 (by decide) s (hpc.trans (by decide)) (by
    simp only [Result.obligs, v86.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hgp]; decide)) 5 (by decide) (by decide) (n := 6) (K := 6) ?_
  by_cases h0 : raw.extractLsb' 0 64 = pk.extractLsb' 0 64
  · rw [if_neg (by simp [h0])] at p1
    have gp1 : (v86.res.toState s).getReg .x3 = 0x1000#64 := hgp
    have x10 : (v91.res.toState (v86.res.toState s)).getReg .x10 = s.getMem 4168#64 ^^^ s.getMem 40#64 := by
      simp only [Result.toState_getReg, v91.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, gp1]; rfl
    have hq : (v91.res.toState (v86.res.toState s)).getReg .x10 = 0#64 ↔ raw.extractLsb' 64 64 = pk.extractLsb' 64 64 := by
      rw [x10, e1, hk.2]; exact BitVec.xor_eq_zero_iff
    refine (Sim.steps (blkEnd (k := 3) (len := 4) v91 (by decide) _ p1 (by
      simp only [Result.obligs, v91.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, gp1]; decide)) 4 (by decide) (by decide)
      (Sim.pure (.inl ⟨ecall_at _ rfl, rfl, ?_⟩))).mono (by decide) (by decide)
    simpa [h0] using hq
  · rw [if_pos (by simp [h0])] at p1
    rw [decide_eq_false h0, Bool.false_and]
    exact (fail_run _ p1).mono (by decide) (by decide)

/-- Return address. -/
theorem rpc {t u : MachineState} (k : Nat) (h : t.pc = u.getReg .x1 &&& ~~~1#64) (hx : u.getReg .x1 = PV k) (d : PV k &&& ~~~1#64 = PV k) : t.pc = PV k := by
  rw [h, hx, d]

/-- What stays true all the way. -/
structure Fr (pk : PublicKey) (s : MachineState) : Prop where
  x2 : s.getReg .x2 = BitVec.ofNat 64 RO_R0
  x3 : s.getReg .x3 = 0x1000#64
  x4 : s.getReg .x4 = 0x1000000#64
  ro : RodataAt s
  pk : PkInMem s pk
  mt : CodeW.Dig.M.MidTabAt s

variable {pk : PublicKey}

theorem Fr.next {s t : MachineState} (h : Fr pk s) (h2 : t.getReg .x2 = s.getReg .x2) (h3 : t.getReg .x3 = s.getReg .x3) (h4 : t.getReg .x4 = s.getReg .x4)
    {ws : List (Nat × Nat)} (hm : MemEqOutside ws s t)
    (d : disj roR ws = true) (d' : disj ioR ws = true) : Fr pk t :=
  ⟨h2.trans h.x2, h3.trans h.x3, h4.trans h.x4, ro_keep h.ro (eqOn hm d), pk_keep h.pk (eqOn hm d'), mt_keep h.mt (eqOn hm d)⟩
theorem Fr.same {s t : MachineState} (h : Fr pk s) (h2 : t.getReg .x2 = s.getReg .x2) (h3 : t.getReg .x3 = s.getReg .x3) (h4 : t.getReg .x4 = s.getReg .x4)
    (hm : ∀ a, t.getMem a = s.getMem a) : Fr pk t :=
  h.next h2 h3 h4 (ws := []) (fun a _ => hm a) rfl rfl
theorem Fr.stk {s : MachineState} (h : Fr pk s) (n : Nat) : stk s n = (RO_R0 - n, RO_R0) := by
  unfold S2795.Machine.Specs.stk; rw [h.x2]; rfl
theorem Fr.ok {s : MachineState} (h : Fr pk s) {n : Nat} (hn : n ≤ 300) : StackOK s n := by
  unfold StackOK; rw [h.x2, bv_ofNat_toNat_of_lt (by decide)]
  refine ⟨by decide, ?_, by decide⟩
  unfold RO_R0; omega
theorem Fr.hi {s : MachineState} (h : Fr pk s) : (s.getReg .x2).toNat ≤ RO_R0 := by rw [h.x2]; decide

/-- Answer after the four layers. -/
def final (pk : PublicKey) (o : Option PublicKey) : Bool := match o with | none => false | some k => k == pk

/-- `ht_verify` and the comparison with the public key. `bgs_verify` falls directly into it with `sp = RO_R0 - 144` and `(L, R)` in `x12..x17`. -/
theorem ht_run (HT : HtSpec) (s : MachineState) (hpc : s.pc = VF_PC_ht_verify) (gd : GoodDigest) (p : ParsedSig) (top : Nat) (m : Node × Node)
    (hx2 : s.getReg .x2 = BitVec.ofNat 64 (RO_R0 - 144)) (hx3 : s.getReg .x3 = 0x1000#64) (hx4 : s.getReg .x4 = 0x1000000#64)
    (hro : RodataAt s) (hpk : PkInMem s pk)
    (hp : Encodable p) (hsig : SigInMem s p) (hgd : DigMem s gd) (hb : top * 2 ^ mBit 3 1 < MERKLE_RADIX) (hsl : SlotsInMem s gd.pos p) (hat : TopSlot s top) (hdp : ∀ l < 4, DpInMem s (dpA l) (htW l) (htV l))
    (hL : NodeRegs s .x12 .x13 .x14 m.1) (hR : NodeRegs s .x15 .x16 .x17 m.2)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 (0x30a0 + 32 * gd.pos.uLog)) (hhi1 : nodeHiBit m.1 = 0) (hhi2 : nodeHiBit m.2 = 0) :
    Sim s (layersM gd.pos p top 3 0 m >>= fun o => pure (final pk o)) 108629 105491 Done := by
  have hsp : StackOK s 208 := by unfold StackOK; rw [hx2]; decide
  have hhi : (s.getReg .x2).toNat + 144 ≤ RO_R0 := by rw [hx2]; decide
  have hstk : stk s 208 = (RO_R0 - 144 - 208, RO_R0 - 144) := by unfold S2795.Machine.Specs.stk; rw [hx2]; rfl
  have hspn : ((s.getReg .x2).toNat, (s.getReg .x2).toNat + 144) = (RO_R0 - 144, RO_R0) := by rw [hx2]; decide
  have h := HT s gd p top m hpc hx3 hx4 hp hb hro hsig hgd hsl hat hdp hsp hhi hL hR hx22 hhi1 hhi2
  refine Sim.mono (n := 108621) (K := 105483) ?_ (by decide) (by decide)
  refine Sim.bind (n := 108610) (K := 105472) (n' := 11) (K' := 11)
    (P := fun t r => match r with | none => t.pc = 0xffc#64 | some raw => t.pc = VF_PC_vf_end ∧ t.getReg .x3 = 0x1000#64 ∧ PkInMem t pk ∧ KeyAt t raw)
    (SimRun.conseq h le_rfl ?_) ?_
  · rintro t r c ⟨⟨hr, h3⟩, h4, h5⟩ _
    rw [hstk, hspn] at h3
    refine ⟨?_, h4.1⟩
    cases r with
    | none => exact Eq.trans h5 (by decide)
    | some raw => exact ⟨Eq.trans h5.1 (by decide), (hr .x3 (by decide)).trans hx3, pk_keep hpk (eqOn h3 (by decide)), h5.2⟩
  · rintro t r h3
    cases r with
    | none => exact (fail_run _ h3).mono (by decide) (by decide)
    | some raw => exact cmp_run _ h3.1 h3.2.1 raw pk h3.2.2.2 h3.2.2.1

/-- Memory where the counting tables go. -/
def Zero (s : MachineState) (b : Nat) : Prop := ∀ a : Word, b ≤ a.toNat → a.toNat < b + 0x18000 → s.getMem a = 0

/-- `bgs_verify`, with the two tables already built: it leaves them alone and falls into `ht_verify` with `sp = RO_R0 - 144` and `(L, R)` in `x12..x17`. -/
theorem bgs_run (HT : HtSpec) (s : MachineState) (hpc : s.pc = PV 240) (gd : GoodDigest) (p : ParsedSig) (top : Nat) (hf : Fr pk s)
    (hp : Encodable p) (hsig : SigInMem s p) (hgd : DigMem s gd) (hb : top * 2 ^ mBit 3 1 < MERKLE_RADIX) (hsl : SlotsInMem s gd.pos p) (hat : TopSlot s top)
    (hdp : ∀ l < 4, DpInMem s (dpA l) (htW l) (htV l)) :
    Sim s (ftsVerifyM gd p >>= fun m => layersM gd.pos p top 3 0 m >>= fun o => pure (final pk o)) 137030 133892 Done := by
  refine Sim.mono (n := 137029) (K := 133891) ?_ (by decide) (by decide)
  set u := s
  have hpc' : u.pc = VF_PC_bgs_verify := hpc.trans (by decide)
  have fu : Fr pk u := hf
  have su : SigInMem u p := hsig
  have du : DigMem u gd := hgd
  have lu : SlotsInMem u gd.pos p := hsl
  have au : TopSlot u top := hat
  have hdu : ∀ l < 4, DpInMem u (dpA l) (htW l) (htV l) := hdp
  have hn : p.non 4 < 256 := by
    rw [ParsedSig.non, dif_pos (by decide)]; exact lt_trans (hp.2.1 4) (by decide)
  have h := bgsVerify_spec u hpc' fu.x3 fu.x4 gd p fu.ro su du lu hp.2.2.2.2.2.2 hn (fu.ok (by decide)) fu.hi
  refine Sim.bind (n := 28400) (K := 28400) (n' := 108629) (K' := 105491)
    (P := fun t r => t.pc = VF_PC_ht_verify ∧ t.getReg .x2 = BitVec.ofNat 64 (RO_R0 - 144) ∧ t.getReg .x3 = u.getReg .x3 ∧ t.getReg .x4 = u.getReg .x4 ∧
      MemEqOutside [(0x1000, 0x1060), (0x1240, 0x1260), (RO_R0 - 144, RO_R0)] u t ∧
      NodeRegs t .x12 .x13 .x14 r.1 ∧ NodeRegs t .x15 .x16 .x17 r.2 ∧
      t.getReg .x22 = BitVec.ofNat 64 (0x30a0 + 32 * gd.pos.uLog) ∧ nodeHiBit r.1 = 0 ∧ nodeHiBit r.2 = 0)
    (SimRun.conseq h le_rfl ?_) ?_
  · rintro t r c ⟨⟨h1, hx2, h2, h3⟩, h4, h5, hx22, hhi1, hhi2, h6⟩ _
    rw [fu.stk] at h3
    rw [fu.x2] at hx2
    exact ⟨⟨h1, hx2.trans rfl, h2 .x3 (by decide), h2 .x4 (by decide), h3, h4, h5, hx22, hhi1, hhi2⟩, h6.1⟩
  · rintro t r ⟨h1, h2, h3g, h4g, h3, h4, h5, hx22, hhi1, hhi2⟩
    have d0 : DpInMem t 0x28000 54 444 := dp_keep (s := u) (hdu 0 (by decide)) (eqOn h3 (by decide)) (by decide) (by decide)
    have d1 : DpInMem t 0x10000 43 399 := dp_keep (s := u) (hdu 1 (by decide)) (eqOn h3 (by decide)) (by decide) (by decide)
    refine ht_run HT t h1 gd p top r h2 (h3g.trans fu.x3) (h4g.trans fu.x4) (ro_keep fu.ro (eqOn h3 (by decide))) (pk_keep fu.pk (eqOn h3 (by decide)))
      hp (sig_keep su (eqOn h3 (by decide))) (dg_keep du (eqOn h3 (by decide)))
      hb (slots_keep lu (eqOn h3 (by decide))) (top_keep au (eqOn h3 (by decide))) (fun l hl => ?_) h4 h5 hx22 hhi1 hhi2
    rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl
    exacts [d0, d1, d0, dpInMem_mono d1 (by decide)]

/-- The two tables, then `bgs_verify`. -/
theorem dp_run (HT : HtSpec) (s : MachineState) (hpc : s.pc = PV 231) (gd : GoodDigest) (p : ParsedSig) (top : Nat) (hf : Fr pk s)
    (hp : Encodable p) (hsig : SigInMem s p) (hgd : DigMem s gd) (hb : top * 2 ^ mBit 3 1 < MERKLE_RADIX) (hsl : SlotsInMem s gd.pos p) (hat : TopSlot s top)
    (z1 : Zero s 0x10000) (z2 : Zero s 0x28000) :
    Sim s (ftsVerifyM gd p >>= fun m => layersM gd.pos p top 3 0 m >>= fun o => pure (final pk o)) 193866 190728 Done := by
  refine Sim.steps (blk v62 (by decide) s hpc trivial) 11 (by decide) (by decide) (n := 193855) (K := 190717) ?_
  set u := v62.res.toState s
  have fu : Fr pk u := hf.same rfl rfl rfl fun _ => rfl
  obtain ⟨t, k, c, hk, hc, hst, ⟨h1, h2, h3⟩, h4, hx11⟩ := WDp.build_run codeAt_VF_build_dp0_only u rfl 1 (by decide) z1 rfl rfl rfl 25143 (by decide)
  refine Sim.steps hst 25143 hk hc (n := 168712) (K := 165574) ?_
  replace h3 : MemEqOutside [(0x10000, 0x28000)] u t := h3
  have ft := fu.next (h2 .x2 (by decide)) (h2 .x3 (by decide)) (h2 .x4 (by decide)) h3 (by decide) (by decide)
  refine Sim.steps (blk v73 (by decide) t (rpc 236 h1 rfl (by decide)) trivial) 5 (by decide) (by decide) (n := 168707) (K := 165569) ?_
  set v := v73.res.toState t
  have fv : Fr pk v := ft.same rfl rfl rfl fun _ => rfl
  have z2' : Zero v 0x28000 := zero_keep z2 (eqOn (t := t) (s := u) h3 (by decide))
  obtain ⟨w, k', c', hk', hc', hst', ⟨g1, g2, g3⟩, g4⟩ := buildDp_specD codeAt_VF_build_dp0_only v rfl 0 (by decide) 31677 (by decide) z2' rfl hx11 rfl
  refine Sim.steps hst' 31677 hk' hc' (n := 137030) (K := 133892) ?_
  replace g3 : MemEqOutside [(0x28000, 0x40000)] v w := g3
  have e1 : MemEqOutside [(0x10000, 0x40000)] u w := fun a ha => by
    have := ha _ (List.mem_singleton.mpr rfl)
    exact (g3 a (by simp only [List.mem_singleton, forall_eq]; omega)).trans (h3 a (by simp only [List.mem_singleton, forall_eq]; omega))
  have d1 : DpInMem w 0x10000 43 399 := dp_keep (s := v) h4 (eqOn g3 (by decide)) (by decide) (by decide)
  refine bgs_run HT w (rpc 240 g1 rfl (by decide)) gd p top (fv.next (g2 .x2 (by decide)) (g2 .x3 (by decide)) (g2 .x4 (by decide)) g3 (by decide) (by decide)) hp (sig_keep (s := u) (sig_keep hsig fun _ _ => rfl) (eqOn e1 (by decide)))
    (dg_keep (s := u) (dg_keep hgd fun _ _ => rfl) (eqOn e1 (by decide))) hb (slots_keep (s := u) (slots_keep hsl fun _ _ => rfl) (eqOn e1 (by decide))) (top_keep (s := u) (top_keep hat fun _ _ => rfl) (eqOn e1 (by decide)))
    (fun l hl => ?_)
  rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl
  exacts [g4, d1, g4, dpInMem_mono d1 (by decide)]

end ShrincsGolfCandidate.S2769.Machine.VerifyTopP

end -- VerifyTopRun

section -- VerifyTopStart
/-! # The verify program, from its start to the counting tables -/

namespace ShrincsGolfCandidate.S2769.Machine.VerifyTopP

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

variable {pk : PublicKey}

/-- Writes of a block at constant addresses. -/
theorem writes {st : SymState} {ws : List (Nat × Nat)} (s : MachineState) (pc : Word)
    (h : (st.mem.all fun kv => kv.1.base.isNone && ws.any fun w => decide (w.1 ≤ kv.1.off.toNat ∧ kv.1.off.toNat < w.2)) = true) :
    MemEqOutside ws s (st.toState s pc) := by
  refine SymState.memEqOutside s pc fun kv hkv a ha he => ?_
  have h1 := List.all_eq_true.mp h kv hkv
  obtain ⟨⟨b, off⟩, v⟩ := kv
  cases b with
  | some b => simp at h1
  | none =>
    simp only [Option.isNone_none, Bool.true_and, List.any_eq_true, decide_eq_true_eq] at h1
    obtain ⟨w, hw, h2⟩ := h1
    have := ha w hw
    rw [he] at this
    simp only [Addr.eval] at this
    omega

/-- Verification after the top sibling. A function of `o`: the kernel must not evaluate `authTopJoin`. -/
def afterJoin (pk : PublicKey) (p : ParsedSig) (gd : GoodDigest) (o : Option Nat) : OracleComp HashSpec Bool :=
  match o with
  | none => pure false
  | some top =>
    if !padOK gd.pos p then pure false
    else ftsVerifyM gd p >>= fun m => layersM gd.pos p top 3 0 m >>= fun o => pure (final pk o)
/-- Verification after a good digest. -/
def afterDigest (pk : PublicKey) (p : ParsedSig) (gd : GoodDigest) (carry : Nat) : OracleComp HashSpec Bool := afterJoin pk p gd (authTopJoin p.authTopRem carry)

/-- The received signature. -/
structure Raw (s : MachineState) (p : ParsedSig) : Prop where
  ex : ∃ sig, readBuffer s 80 S_BYTES = sig ∧ decodeSig sig = some p
theorem Raw.keep {s t : MachineState} {p : ParsedSig} (h : Raw s p) (e : EqOn rawR s t) : Raw t p := by
  obtain ⟨sig, h1, h2⟩ := h.ex
  exact ⟨sig, (raw_keep e).trans h1, h2⟩

set_option maxRecDepth 20000 in
/-- `check_hmsg` is inline in `vf_start` (words 14..55). -/
theorem codeAt_VF_check_hmsg : CodeAt verifyImage VF_PC_check_hmsg CodeW.Dig.M.CODE_check_hmsgI := by
  have h := ShrincsGolfCandidate.S2795.Machine.Base.CodeAt.sub codeAt_VF_vf_start 13 42 (by decide)
  rw [show ((CODE_vf_start.drop 1).drop 13).take 42 = CodeW.Dig.M.CODE_check_hmsgI by decide +kernel] at h
  exact h

set_option maxRecDepth 20000 in
/-- `decode_hmsg_fields` is inline in `vf_start` (words 17..115). -/
theorem codeAt_VF_decode_hmsg_fields : CodeAt verifyImage VF_PC_decode_hmsg_fields CodeW.Dig.M.CODE_decode_hmsg_fieldsI := by
  have h := ShrincsGolfCandidate.S2795.Machine.Base.CodeAt.sub codeAt_VF_vf_start 57 99 (by decide)
  rw [show ((CODE_vf_start.drop 1).drop 57).take 99 = CodeW.Dig.M.CODE_decode_hmsg_fieldsI by decide +kernel] at h
  exact h

/-- Storing the top sibling, then `path_slots`, whose `padOK` always holds. -/
theorem slots_run (HT : HtSpec) (PS : PathSpec) (s : MachineState) (hpc : s.pc = PV 174) (gd : GoodDigest) (p : ParsedSig) (top : Nat) (hf : Fr pk s) (hr : Raw s p)
    (hp : Encodable p) (hsig : SigInMem s p) (hgd : DigMem s gd) (hb : top * 2 ^ mBit 3 1 < MERKLE_RADIX) (z1 : Zero s 0x10000) (z2 : Zero s 0x28000)
    (t0 : s.getReg .x29 = BitVec.ofNat 64 (top * 2 ^ mBit 3 1)) (t1 : s.getReg .x30 = BitVec.ofNat 64 (top * 2 ^ mBit 3 1 / 2 ^ 64)) :
    Sim s (if !padOK gd.pos p then pure false else ftsVerifyM gd p >>= fun m => layersM gd.pos p top 3 0 m >>= fun o => pure (final pk o)) 195217 192079 Done := by
  refine Sim.steps (blk v50 (by decide) s hpc trivial) 10 (by decide) (by decide) (n := 195207) (K := 192069) ?_
  have hw : MemEqOutside [(0x3520, 0x3540)] s (v50.res.toState s) := writes s _ (by decide)
  set u := v50.res.toState s
  have fu : Fr pk u := hf.next rfl rfl rfl hw (by decide) (by decide)
  have su := sig_keep hsig (eqOn hw (by decide))
  have du := dg_keep hgd (eqOn hw (by decide))
  have au : TopSlot u top := ⟨t0, t1, rfl⟩
  have zu1 : Zero u 0x10000 := zero_keep z1 (eqOn hw (by decide))
  have zu2 : Zero u 0x28000 := zero_keep z2 (eqOn hw (by decide))
  obtain ⟨sig, r1, r2⟩ := (hr.keep (eqOn hw (by decide))).ex
  obtain ⟨t, k, c, hk, hc, hst, ⟨h1, h2, h3⟩, hpad, h4⟩ := PS u sig p gd rfl fu.x3 fu.x4 fu.ro r1 r2 su du
  refine Sim.steps hst 1340 hk hc (n := 193867) (K := 190729) ?_
  rw [if_neg (by simp [hpad])]
  exact (dp_run HT _ (h1.trans (by decide)) gd p top (fu.next (h2 .x2 (by decide)) (h2 .x3 (by decide)) (h2 .x4 (by decide)) h3 (by decide) (by decide)) hp
    (sig_keep su (eqOn h3 (by decide))) (dg_keep du (eqOn h3 (by decide))) hb h4 (top_keep au (eqOn h3 (by decide)))
    (zero_keep zu1 (eqOn h3 (by decide))) (zero_keep zu2 (eqOn h3 (by decide)))).mono (by decide) (by decide)

/-- A number below `2 ^ 109`, shifted by 19 bits in two words. -/
theorem shl19 {V : Nat} (hV : V < 2 ^ 109) : BitVec.ofNat 64 (V % 2 ^ 64) <<< 19 = BitVec.ofNat 64 (V * 2 ^ 19) ∧
    (BitVec.ofNat 64 (V / 2 ^ 64) <<< 19 ||| BitVec.ofNat 64 (V % 2 ^ 64) >>> 45) = BitVec.ofNat 64 (V * 2 ^ 19 / 2 ^ 64) := by
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
      show V / 2 ^ 64 % 2 ^ 64 * 2 ^ 19 % 2 ^ 64 = 2 ^ 19 * (V / 2 ^ 64) by omega, ← Nat.two_pow_add_eq_or_of_lt (by omega)]
    omega

/-- The joined number `r * T + c`, shifted, as the program computes it. -/
theorem join_math {r T c : Nat} (hT : T = 108098) (hr : r < AUTH_TOP_HI * 2 ^ 80) (hc : c < T) {a0 a1 wT w8 : Word} (h0 : a0 = BitVec.ofNat 64 (r % 2 ^ 64))
    (h1 : a1 = BitVec.ofNat 64 (r / 2 ^ 64)) (h2 : wT = BitVec.ofNat 64 T) (h3 : w8 = BitVec.ofNat 64 c) :
    r * T + c < 2 ^ 109 ∧ (a0 * wT + w8) <<< 19 = BitVec.ofNat 64 ((r * T + c) * 2 ^ 19) ∧
    ((rv64_mulhu a0 wT + a1 * wT + if (a0 * wT + w8).ult w8 = true then 1 else 0) <<< 19 ||| (a0 * wT + w8) >>> 45) = BitVec.ofNat 64 ((r * T + c) * 2 ^ 19 / 2 ^ 64) := by
  have hV : r * T + c < 2 ^ 109 := by subst hT; unfold AUTH_TOP_HI at hr; omega
  obtain ⟨m1, m2, -, -⟩ := u128_mul_add_merkle (rem := r) (T := T) (carry := c) (by omega) (by omega) (by omega)
  rw [← h0, ← h1, ← h2, ← h3] at m2
  rw [← h0, ← h2, ← h3] at m1
  obtain ⟨q1, q2⟩ := shl19 hV
  rw [← m1] at q1
  rw [← m1, ← m2] at q2
  exact ⟨hV, q1, q2⟩

theorem afterDigest_eq (pk : PublicKey) (p : ParsedSig) (gd : GoodDigest) (carry V : Nat) (hV : p.authTopRem * HMSG_T + carry = V) :
    afterDigest pk p gd carry = if V * 2 ^ mBit 3 1 < MERKLE_RADIX then
      (if !padOK gd.pos p then pure false else ftsVerifyM gd p >>= fun m => layersM gd.pos p V 3 0 m >>= fun o => pure (final pk o)) else pure false := by
  have e : authTopJoin p.authTopRem carry = if V * 2 ^ mBit 3 1 < MERKLE_RADIX then some V else none := by rw [← hV]; rfl
  unfold afterDigest
  rewrite [e]
  by_cases h : V * 2 ^ mBit 3 1 < MERKLE_RADIX
  · rewrite [if_pos h, if_pos h]; rfl
  · rewrite [if_neg h, if_neg h]; rfl

/-- The modulus in the data section. -/
theorem ro_T : roWords.getD 70 0 = BitVec.ofNat 64 HMSG_T := by decide +kernel

/-- The carried part of the top sibling. -/
theorem join_run (HT : HtSpec) (PS : PathSpec) (s : MachineState) (hpc : s.pc = PV 157) (gd : GoodDigest) (p : ParsedSig) (carry : Nat) (hc : carry < HMSG_T) (hf : Fr pk s)
    (hraw : Raw s p) (hp : Encodable p) (hsig : SigInMem s p) (hgd : DigMem s gd) (z1 : Zero s 0x10000) (z2 : Zero s 0x28000)
    (h8 : s.getReg .x8 = BitVec.ofNat 64 carry) : Sim s (afterDigest pk p gd carry) 195247 192109 Done := by
  have hgp := hf.x3; have htp := hf.x4
  refine Sim.steps (blk v29 (by decide) s hpc (by
    simp only [Result.obligs, v29.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hgp, htp]; decide)) 30 (by decide) (by decide) (n := 195217) (K := 192079) ?_
  have hr : p.authTopRem < AUTH_TOP_HI * 2 ^ 80 := hp.2.2.1
  have hT : s.getMem 16776352#64 = BitVec.ofNat 64 HMSG_T := (hf.ro 70 (by decide)).trans ro_T
  have c0 : s.getMem 4240#64 = BitVec.ofNat 64 (p.authTopRem % 2 ^ 64) := hsig.top.1.trans (by
    apply BitVec.eq_of_toNat_eq; simp)
  have c1 : s.getMem 4248#64 = BitVec.ofNat 64 (p.authTopRem / 2 ^ 64) := hsig.top.2
  obtain ⟨hV', q1, q2⟩ := join_math (T := HMSG_T) rfl hr hc c0 c1 hT h8
  generalize hV : p.authTopRem * HMSG_T + carry = V at hV' q1 q2
  have x29 : (v29.res.toState s).getReg .x29 = BitVec.ofNat 64 (V * 2 ^ mBit 3 1) := by
    simp only [Result.toState_getReg, v29.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hgp, htp]; exact q1
  have x30 : (v29.res.toState s).getReg .x30 = BitVec.ofNat 64 (V * 2 ^ mBit 3 1 / 2 ^ 64) := by
    simp only [Result.toState_getReg, v29.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hgp, htp]; exact q2
  have pc1 : (v29.res.toState s).pc = if (!((v29.res.toState s).getReg .x30 >>> 56).ult 135#64) then 0xffc#64 else PV 174 := by
    simp only [Result.toState_pc, Result.toState_getReg, v29.res, RegFile.get, E.eval, CmpOp.eval, BinOp.eval, Addr.eval, hgp, htp]; rfl
  have ft : Fr pk (v29.res.toState s) := hf.same rfl rfl rfl fun _ => rfl
  have wt : Raw (v29.res.toState s) p := hraw.keep fun _ _ => rfl
  have gt : SigInMem (v29.res.toState s) p := sig_keep hsig fun _ _ => rfl
  have dt : DigMem (v29.res.toState s) gd := dg_keep hgd fun _ _ => rfl
  have y1 : Zero (v29.res.toState s) 0x10000 := z1
  have y2 : Zero (v29.res.toState s) 0x28000 := z2
  clear q1 q2 hT c0 c1
  generalize v29.res.toState s = t at *
  have hcmp : (t.getReg .x30 >>> 56).ult 135#64 = decide (V * 2 ^ mBit 3 1 < MERKLE_RADIX) := by
    have e19 : 2 ^ mBit 3 1 = 2 ^ 19 := rfl
    rw [x30, e19, BitVec.ult, bv_shr_ofNat_toNat _ 56 (by omega), show (135#64 : Word).toNat = 135 from rfl, show MERKLE_RADIX = 135 * 2 ^ 120 from rfl]
    congr 1; rw [eq_iff_iff]; omega
  rw [afterDigest_eq pk p gd carry V hV]
  by_cases h : V * 2 ^ mBit 3 1 < MERKLE_RADIX
  · rw [hcmp, decide_eq_true h, if_neg (by decide)] at pc1
    rw [if_pos h]
    exact slots_run HT PS _ pc1 gd p V ft wt hp gt dt h y1 y2 x29 x30
  · rw [hcmp, decide_eq_false h, if_pos (by decide)] at pc1
    rw [if_neg h]
    exact (fail_run _ pc1).mono (by decide) (by decide)

/-- Verification after the decoded digest. -/
def afterDecode (pk : PublicKey) (p : ParsedSig) (d : Option (GoodDigest × Nat)) : OracleComp HashSpec Bool :=
  match d with
  | none => pure false
  | some (gd, carry) => afterDigest pk p gd carry
/-- Verification after the first hash call. -/
def afterHash (pk : PublicKey) (p : ParsedSig) (a : BitVec 256) : OracleComp HashSpec Bool := afterDecode pk p (decodeHMsg a)

theorem carry_lt {a : BitVec 256} {gd : GoodDigest} {carry : Nat} (h : decodeHMsg a = some (gd, carry)) : carry < HMSG_T := by
  unfold decodeHMsg at h
  split at h
  · have := congrArg Prod.snd (Option.some.inj h)
    simp only at this
    rw [← this]; exact Nat.mod_lt _ (by decide)
  · cases h

/-- `check_hmsg` and `decode_hmsg_fields`. -/
theorem dig_run (HT : HtSpec) (PS : PathSpec) (s : MachineState) (hpc : s.pc = PV 14) (p : ParsedSig) (a : BitVec 256) (hf : Fr pk s) (hh : HoutAt s a)
    (hraw : Raw s p) (hp : Encodable p) (hsig : SigInMem s p) (z1 : Zero s 0x10000) (z2 : Zero s 0x28000) : Sim s (afterHash pk p a) 195924 192786 Done := by
  obtain ⟨t, k, c, hk, hc, hst, ⟨h1, h2, h3⟩, h4⟩ := checkHmsg_specI codeAt_VF_check_hmsg s (hpc.trans (by decide)) hf.x3 hf.x4 a hf.ro hh
  refine (Sim.steps hst 73 (by omega) (by omega) (n := 195850) (K := 192712) ?_).mono (by decide) (by decide)
  replace h3 : ∀ b, t.getMem b = s.getMem b := fun b => h3 b (by simp)
  have pt : t.pc = PV 56 := h1.trans (by decide)
  have p1 : (v26.res.toState t).pc = if (t.getReg .x10 == 0#64) then 0xffc#64 else PV 57 := rfl
  refine Sim.steps (blk v26 (by decide) t pt trivial) 1 (by decide) (by decide) (n := 195849) (K := 192711) ?_
  unfold afterHash
  cases hd : decodeHMsg a with
  | none =>
    rw [hd] at h4
    rw [h4, if_pos (by decide)] at p1
    exact (fail_run _ p1).mono (by decide) (by decide)
  | some q =>
    obtain ⟨gd, carry⟩ := q
    rw [hd] at h4
    obtain ⟨r0, r1, r2, r3⟩ := h4
    rw [r0, if_neg (by decide)] at p1
    refine Sim.steps (blk v27 (by decide) _ p1 trivial) 2 (by decide) (by decide) (n := 195847) (K := 192709) ?_
    set u := v27.res.toState (v26.res.toState t)
    have hu : ∀ b, u.getMem b = s.getMem b := h3
    have fu : Fr pk u := hf.same (h2 .x2 (by decide)) (h2 .x3 (by decide)) (h2 .x4 (by decide)) hu
    obtain ⟨w, k', c', hk', hc', hst', ⟨g1, g2, g3⟩, g4⟩ := decodeHmsgFields_specI codeAt_VF_decode_hmsg_fields u rfl fu.x3 fu.x4 a gd carry
      (hout_keep hh fun b _ => hu b) fu.mt hd r2 r3
    refine Sim.steps hst' 600 (by omega) (by omega) (n := 195247) (K := 192109) ?_
    exact join_run HT PS w (g1.trans (by decide)) gd p carry (carry_lt hd) (fu.next (g2 .x2 (by decide)) (g2 .x3 (by decide)) (g2 .x4 (by decide)) g3 (by decide) (by decide))
      ((hraw.keep fun b _ => hu b).keep (eqOn g3 (by decide))) hp
      (sig_keep (sig_keep hsig fun b _ => hu b) (eqOn g3 (by decide))) (digMem_of g4) (zero_keep (zero_keep z1 fun b _ => hu b) (eqOn g3 (by decide)))
      (zero_keep (zero_keep z2 fun b _ => hu b) (eqOn g3 (by decide))) ((g2 .x8 (by decide)).trans r1)

private theorem msg_copy_step (s : MachineState) (k : Nat) (hk : k < 4)
    (hpc : s.pc = PV 8) (hgp : s.getReg .x3 = 0x1000#64) (h5 : s.getReg .x5 = BitVec.ofNat 64 (8 * k)) :
    ∃ t, Steps verifyImage s 5 5 t ∧ t.pc = (if k = 0 then PV 13 else PV 8) ∧
      t.getReg .x2 = s.getReg .x2 ∧ t.getReg .x3 = 0x1000#64 ∧ t.getReg .x4 = s.getReg .x4 ∧
      (k > 0 → t.getReg .x5 = BitVec.ofNat 64 (8 * (k - 1))) ∧
      (∀ a, t.getMem a = if a = BitVec.ofNat 64 (0x1018 + 8 * k) then s.getMem (BitVec.ofNat 64 (48 + 8 * k)) else s.getMem a) := by
  have hobl : vLoop.res.obligs s := by
    simp only [Result.obligs, vLoop.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hgp, h5]
    interval_cases k <;> decide
  have hst := blk vLoop (by decide) s hpc hobl
  refine ⟨vLoop.res.toState s, hst, ?_, rfl, hgp, rfl, ?_, ?_⟩
  · simp only [Result.toState_pc, vLoop.res, E.eval, BinOp.eval, CmpOp.eval, h5]
    interval_cases k <;> decide
  · intro hk0
    simp only [Result.toState_getReg, vLoop.res, RegFile.get, E.eval, BinOp.eval, h5]
    interval_cases k <;> first | omega | rfl
  · intro a
    simp only [Result.toState_getMem, vLoop.res, memEval, Addr.eval, E.eval, BinOp.eval, hgp, h5]
    interval_cases k <;> rfl

/-- The message hash (R4: 6-word copy loop, `0x1038` already 0). -/
theorem hash_run (HT : HtSpec) (PS : PathSpec) (s : MachineState) (hpc : s.pc = PV 1) (p : ParsedSig) (msg : Message) (hf : Fr pk s) (hmsg : MsgInMem s msg)
    (hraw : Raw s p) (hp : Encodable p) (hsig : SigInMem s p) (z1 : Zero s 0x10000) (z2 : Zero s 0x28000) (hz56 : s.getMem 0x1038#64 = 0#64) :
    Sim s (hQuery (wireHMsg (widen p.r) msg) >>= afterHash pk p) 195958 192819 Done := by
  have hgp := hf.x3
  have st1 := blk v1 (by decide) s hpc (by
    simp only [Result.obligs, v1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hgp]; decide)
  set s1 := v1.res.toState s with hs1
  have m1 : ∀ a, s1.getMem a = if a = 0x1010#64 then (p.r.extractLsb' 64 SALT_HI).setWidth 64
      else if a = 0x1008#64 then p.r.extractLsb' 0 64
      else if a = 0x1000#64 then BitVec.ofNat 64 TAG_H_MSG else s.getMem a := fun a => by
    simp only [hs1, Result.toState_getMem, v1.res, memEval, Addr.eval, E.eval, hgp]
    change (if a = 0x1010#64 then s.getMem (0x1060#64 + 8#64) else if a = 0x1008#64 then s.getMem 0x1060#64 else if a = 0x1000#64 then BitVec.ofNat 64 TAG_H_MSG else s.getMem a) = _
    rw [hsig.r0, hsig.r1]
  obtain ⟨s2, st2, p2, s2_2, s2_3, s2_4, s2_5, m2⟩ := msg_copy_step s1 3 (by decide) rfl hgp rfl
  obtain ⟨s3, st3, p3, s3_2, s3_3, s3_4, s3_5, m3⟩ := msg_copy_step s2 2 (by decide) p2 s2_3 (s2_5 (by decide))
  obtain ⟨s4, st4, p4, s4_2, s4_3, s4_4, s4_5, m4⟩ := msg_copy_step s3 1 (by decide) p3 s3_3 (s3_5 (by decide))
  obtain ⟨s5, st5, p5, s5_2, s5_3, s5_4, -, m5⟩ := msg_copy_step s4 0 (by decide) p4 s4_3 (s4_5 (by decide))
  have st6 := blk v13 (by decide) s5 p5 trivial
  set u := v13.res.toState s5 with hu
  have mu : ∀ a, u.getMem a = s5.getMem a := fun a => by simp [hu, Result.toState_getMem, v13.res, memEval]
  have stAll : Steps verifyImage s 28 28 u := ((((st1.trans st2).trans st3).trans st4).trans st5).trans st6
  refine Sim.steps stAll 28 le_rfl le_rfl (n := 195930) (K := 192791) ?_
  have hw : MemEqOutside [(0x1000, 0x1040)] s u := fun a ha => by
    have h' := ha (0x1000, 0x1040) (by simp)
    rw [mu, m5, if_neg (by rintro rfl; revert h'; decide), m4, if_neg (by rintro rfl; revert h'; decide),
      m3, if_neg (by rintro rfl; revert h'; decide), m2, if_neg (by rintro rfl; revert h'; decide),
      m1, if_neg (by rintro rfl; revert h'; decide), if_neg (by rintro rfl; revert h'; decide),
      if_neg (by rintro rfl; revert h'; decide)]
  have u2 : u.getReg .x2 = s.getReg .x2 := s5_2.trans (s4_2.trans (s3_2.trans s2_2))
  have u3 : u.getReg .x3 = 0x1000#64 := s5_3
  have u4 : u.getReg .x4 = s.getReg .x4 := s5_4.trans (s4_4.trans (s3_4.trans s2_4))
  have upc : u.pc = VF_PC_hash_merge_m + BitVec.ofNat 64 (4 * 12) := rfl
  have ura : u.getReg .x1 = PV 14 := rfl
  have hbuf : ∀ j < 8, u.getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * j)) =
      (fun j => match j with
        | 0 => BitVec.ofNat 64 TAG_H_MSG
        | 1 => p.r.extractLsb' 0 64
        | 2 => (p.r.extractLsb' 64 SALT_HI).setWidth 64
        | 3 => msg.extractLsb' 0 64
        | 4 => msg.extractLsb' 64 64
        | 5 => msg.extractLsb' 128 64
        | 6 => msg.extractLsb' 192 64
        | _ => 0#64) j := fun j hj => by
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [ADDR_HBUF, mu, m5, m4, m3, m2, m1]; rfl
    · simp only [ADDR_HBUF, mu, m5, m4, m3, m2, m1]; rfl
    · simp only [ADDR_HBUF, mu, m5, m4, m3, m2, m1]; rfl
    · simp only [ADDR_HBUF, mu, m5, m4, m3, m2, m1]; exact hmsg 0 (by decide)
    · simp only [ADDR_HBUF, mu, m5, m4, m3, m2, m1]; exact hmsg 1 (by decide)
    · simp only [ADDR_HBUF, mu, m5, m4, m3, m2, m1]; exact hmsg 2 (by decide)
    · simp only [ADDR_HBUF, mu, m5, m4, m3, m2, m1]; exact hmsg 3 (by decide)
    · simp only [ADDR_HBUF, mu, m5, m4, m3, m2, m1]; exact hz56
  have hh := hash64Go_specV codeAt_VF_hash_merge_m u upc u3 _ hbuf
  have hqeq : mkQuery 1 le_rfl (fun j => match j with
        | 0 => BitVec.ofNat 64 TAG_H_MSG
        | 1 => p.r.extractLsb' 0 64
        | 2 => (p.r.extractLsb' 64 SALT_HI).setWidth 64
        | 3 => msg.extractLsb' 0 64
        | 4 => msg.extractLsb' 64 64
        | 5 => msg.extractLsb' 128 64
        | 6 => msg.extractLsb' 192 64
        | _ => 0#64) = wireHMsg (widen p.r) msg := by
    unfold wireHMsg
    congr 1
    funext j
    rcases j with _ | _ | _ | _ | _ | _ | _ | j <;> simp only [widen_lo, widen_hi] <;> rfl
  rw [hqeq] at hh
  refine Sim.bind (n := 6) (K := 5) (n' := 195924) (K' := 192786)
    (P := fun t a => t.pc = PV 14 ∧ t.getReg .x2 = u.getReg .x2 ∧ t.getReg .x3 = u.getReg .x3 ∧ t.getReg .x4 = u.getReg .x4 ∧
      HoutAt t a ∧ MemEqOutside [(0x1040, 0x1060)] u t) (SimRun.conseq hh le_rfl ?_) ?_
  · rintro t a c ⟨h1, -, -, -, -, ha0, ha1, ha2, ha3, hr, hm, rfl⟩ _
    refine ⟨⟨by rw [h1, ura]; decide, hr .x2 (by decide), hr .x3 (by decide), hr .x4 (by decide), fun i hi => ?_, hm⟩, by dsimp only; omega⟩
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
    exacts [by simpa using ha0, ha1, ha2, ha3]
  · rintro t a ⟨tpc, t2, t3, t4, ha, hm'⟩
    have hm : MemEqOutside [(0x1000, 0x1060)] s t := fun b hb => by
      have hb' := hb _ (List.mem_singleton.mpr rfl)
      rw [hm' b (by simp only [List.mem_singleton, forall_eq]; omega)]
      exact hw b (by simp only [List.mem_singleton, forall_eq]; omega)
    exact dig_run HT PS t tpc p a (hf.next (t2.trans u2) (t3.trans (u3.trans hgp.symm)) (t4.trans u4) hm (by decide) (by decide)) ha (hraw.keep (eqOn hm (by decide))) hp (sig_keep hsig (eqOn hm (by decide)))
      (zero_keep z1 (eqOn hm (by decide))) (zero_keep z2 (eqOn hm (by decide)))

theorem parsed_eq (msg : Message) (p : ParsedSig) : verifyParsedM pk msg p = hQuery (wireHMsg (widen p.r) msg) >>= afterHash pk p := by
  unfold verifyParsedM
  refine bind_congr fun a => ?_
  unfold afterHash
  rcases decodeHMsg a with _ | ⟨gd, carry⟩
  · rfl
  · unfold afterDecode afterDigest
    generalize authTopJoin = J
    simp only
    cases J p.authTopRem carry <;> rfl

/-- The whole program. -/
theorem all_run (UN : UnpackSpec) (HT : HtSpec) (PS : PathSpec) (msg : Message) (sig : Sig) : Sim (initialState vfSub .verify (msg, pk, sig)) (verifyIdeal pk msg sig) 256432 253293 Done := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := verify_init msg pk sig
  set s := initialState vfSub .verify (msg, pk, sig)
  obtain ⟨u, hst0, hu1, -, hux2, hux3, hux4, ⟨hr0, hr1, hr14, hmt, hro⟩, hlo, -⟩ := Rodec.vf_rodec s h1 h2 h6
  refine Sim.steps hst0 13230 (by decide) (by decide) (n := 243202) (K := 240063) ?_
  have eqlo : ∀ rs : List (Nat × Nat), (rs.all fun r => decide (r.2 ≤ RO_R0)) = true → EqOn rs s u := fun rs hrs a ⟨r, hr, _, h2'⟩ =>
    hlo a (by have := of_decide_eq_true (List.all_eq_true.mp hrs r hr); omega)
  have fu : Fr pk u := ⟨hux2, hux3, hux4, hro, ⟨(hlo _ (by decide)).trans h3.1, (hlo _ (by decide)).trans h3.2⟩,
    ⟨fun i hi => (hr0 i hi).trans (r0_words i hi), fun i hi => (hr1 i hi).trans (r1_words i hi),
     fun i hi => (hr14 i hi).trans (r14_words i hi), fun i hi => (hmt i hi).trans (mt_words i hi)⟩⟩
  have h4' : MsgInMem u msg := msg_keep h4 (eqlo ioR (by decide))
  have h5' : readBuffer u 80 S_BYTES = sig := (raw_keep (eqlo rawR (by decide))).trans h5
  have h7' : ∀ a : Word, 2856 ≤ a.toNat → a.toNat < RO_R0 → u.getMem a = 0 := fun a h h' => (hlo a h').trans (h7 a h h')
  have hctr0 : ∀ l < 4, u.getMem (BitVec.ofNat 64 (0x1070 + 8 * l)) = 0#64 := fun l hl =>
    h7' _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold RO_R0; omega)
  obtain ⟨t, k, c, hk, hc, hst, g4⟩ := UN u sig hu1 fu.x3 fu.x4 fu.ro h5' hctr0 (fu.ok (by decide)) fu.hi
  refine Sim.steps hst 47243 hk hc (n := 195959) (K := 192820) ?_
  rw [verifyIdeal_eq]
  cases hd : decodeSig sig with
  | none =>
    rw [hd] at g4
    exact (fail_run _ (Eq.trans g4 (by decide))).mono (by decide) (by decide)
  | some p =>
    rw [hd] at g4
    obtain ⟨⟨g1, g2, g3⟩, g5⟩ := g4
    rw [fu.stk] at g3
    simp only
    rw [parsed_eq]
    have z : ∀ b, 2856 ≤ b → b + 0x18000 ≤ RO_R0 → Zero u b := fun b h h' a ha ha' => h7' a (by omega) (by omega)
    have hz56 : t.getMem 0x1038#64 = 0#64 :=
      (g3 0x1038#64 (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> decide)).trans
        (h7' 0x1038#64 (by decide) (by decide))
    exact (hash_run HT PS _ (g1.trans (by decide)) p msg (fu.next (g2 .x2 (by decide)) (g2 .x3 (by decide)) (g2 .x4 (by decide)) g3 (by decide) (by decide))
      (msg_keep (s := u) h4' (eqOn g3 (by decide))) ⟨sig, (raw_keep (s := u) (eqOn g3 (by decide))).trans h5', hd⟩ (Bind2.encode_decode hd).1 g5
      (zero_keep (s := u) (z 0x10000 (by decide) (by decide)) (eqOn g3 (by decide)))
      (zero_keep (s := u) (z 0x28000 (by decide) (by decide)) (eqOn g3 (by decide))) hz56).mono (by decide) (by decide)

end ShrincsGolfCandidate.S2769.Machine.VerifyTopP

end -- VerifyTopStart

