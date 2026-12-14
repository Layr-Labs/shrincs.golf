import ShrincsGolfCandidate.Match.Machine.DataBoot
import ShrincsGolfCandidate.Match.Machine.Iface
import ShrincsGolfCandidate.Match.Machine.FtsVer
import ShrincsGolfCandidate.Match.Machine.Dig
import ShrincsGolfCandidate.Match.Machine.WotsDp
import ShrincsGolfCandidate.Match.Bind2Codec

section -- VfInit
namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

theorem verify_fold (msg : Message) (pk : PublicKey) (sig : Sig) : initialState vfSub .verify (msg, pk, sig) =
    ((((RodInit.dataSt 0xfffdf0 bootData).writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg)).writeBytesAsWords (BitVec.ofNat 64 32) (bytes pk)).writeBytesAsWords
      (BitVec.ofNat 64 80) (bytes sig)).setReg .x2 0xfffdf0#64 := by
  have h : initialState vfSub .verify (msg, pk, sig) =
    ((((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase verifyImage)) bootData).writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg)).writeBytesAsWords (BitVec.ofNat 64 32) (bytes pk)).writeBytesAsWords
      (BitVec.ofNat 64 80) (bytes sig)).setReg .x2 (BitVec.ofNat 64 (dataBase verifyImage)) := rfl
  rw [h, dataBase_verify]

/-- The initial state of the verifier: boot stream at `0xfffdf0`, inputs in place, zeros below `RO_R0`. -/
theorem verify_init (msg : Message) (pk : PublicKey) (sig : Sig) : let s := initialState vfSub .verify (msg, pk, sig)
    s.pc = 0x1000#64 ∧ s.getReg .x2 = 0xfffdf0#64 ∧ PkInMem s pk ∧ MsgInMem s msg ∧ readBuffer s 80 S_BYTES = sig ∧
      BootAt s ∧
      ∀ a : Word, 2856 ≤ a.toNat → a.toNat < RO_R0 → s.getMem a = 0 := by
  rw [verify_fold]
  set d := RodInit.dataSt 0xfffdf0 bootData with hd
  set s1 := d.writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg) with h1
  set s2 := s1.writeBytesAsWords (BitVec.ofNat 64 32) (bytes pk) with h2
  set s3 := s2.writeBytesAsWords (BitVec.ofNat 64 80) (bytes sig) with h3
  have m : ∀ a, (s3.setReg .x2 0xfffdf0#64).getMem a = s3.getMem a := fun _ => rfl
  have m3 : ∀ a : Word, a.toNat < 80 ∨ 2836 ≤ a.toNat → s3.getMem a = s2.getMem a := fun a h =>
    RodInit.load_ne _ 80 2756 _ _ (RodInit.len_bytes sig) (by decide) h
  have m2 : ∀ a : Word, 48 ≤ a.toNat → s2.getMem a = s1.getMem a := fun a h => RodInit.load_ne _ 32 16 _ _ (RodInit.len_bytes pk) (by decide) (.inr h)
  have m1 : ∀ a : Word, 80 ≤ a.toNat → s1.getMem a = d.getMem a := fun a h => RodInit.load_ne _ 48 32 _ _ (RodInit.len_bytes msg) (by decide) (.inr h)
  refine ⟨by simp only [h3, h2, h1, hd, MachineState.pc_setReg, MachineState.pc_writeBytesAsWords]; rfl, MachineState.getReg_setReg_eq (by decide),
    ⟨(m _).trans ((m3 _ (.inl (by decide))).trans (RodInit.load_bytes s1 32 pk rfl (by decide) 0 (by decide))),
      (m _).trans ((m3 _ (.inl (by decide))).trans (RodInit.load_bytes s1 32 pk rfl (by decide) 1 (by decide)))⟩,
    fun i hi => ?_, (RodInit.load_readBuffer s2 80 sig rfl (by decide) :), boot_data_at.of_getMem_eq fun a h => ?_, fun a h h' => ?_⟩
  · have e : (BitVec.ofNat 64 (48 + 8 * i)).toNat = 48 + 8 * i := bv_ofNat_toNat_of_lt (by omega)
    rw [m, m3 _ (.inl (by omega)), m2 _ (by omega)]
    exact RodInit.load_bytes d 48 msg rfl (by decide) i (by omega)
  · rw [m, m3 _ (.inr (by omega)), m2 _ (by omega), m1 _ (by omega)]
  · unfold RO_R0 at h'
    rw [m, m3 _ (.inr (by omega)), m2 _ (by omega), m1 _ (by omega)]
    exact RodInit.data_zero 0xfffdf0 517 _ _ boot_len (by decide) (by omega)

end ShrincsGolfCandidate.S2769.Machine
end -- VfInit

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

private theorem rowRecipeBootAt : CodeAt verifyImage 0x1000#64 MtExpand.fullBootWords := by
  have cut := CodeAt.sub rowRecipeAt 0 62 (by decide +kernel)
  have words : (verifyCode.drop 0).take 62 = MtExpand.fullBootWords := by decide +kernel
  rwa [words] at cut

private theorem rowRecipeBootExitAt : CodeAt verifyImage 0x10f8#64 rowRecipeBootExitWords := by
  have cut := CodeAt.sub rowRecipeAt 62 2 (by decide +kernel)
  have words : (verifyCode.drop 62).take 2 = rowRecipeBootExitWords := by decide +kernel
  rwa [words] at cut

/-- The relocated boot starts directly at 0x1000 and falls through to unpacking (`13,222` cycles). -/
theorem vf_rodec (s : MachineState) (hpc : s.pc = 0x1000#64) (hsp : s.getReg .x2 = 0xfffdf0#64) (hin : BootAt s) :
    ∃ t, Steps verifyImage s 13222 13222 t ∧ t.pc = VF_PC_unpack_sig ∧
      t.getReg .x2 = BitVec.ofNat 64 RO_R0 ∧
      t.getReg .x3 = 0x1000#64 ∧ t.getReg .x4 = 0x1000000#64 ∧ VfTabsAt t ∧
      (∀ a : Word, a.toNat < RO_R0 → t.getMem a = s.getMem a) := by
  obtain ⟨u, hboot, upc, u3, u4, uTabs, umem, -⟩ := MtExpand.run_boot rowRecipeBootAt s hpc hsp hin
  have hx := symRun_sound rowRecipeBootExit rowRecipeBootExitAt u (upc.trans (by decide)) trivial
  set t := rowRecipeBootExit.res.toState u
  have tr : RegsPreserved [.x2, .x3] u t := SymState.regsPreserved (by decide) u _
  have tm : ∀ a, t.getMem a = u.getMem a := fun _ => rfl
  refine ⟨t, Steps.of_eq (hboot.trans hx) rfl rfl, rfl, ?_, rfl, (tr .x4 (by decide)).trans u4,
    uTabs.of_getMem_eq fun a _ => tm a, fun a ha => (tm a).trans (umem a (.inl ha))⟩
  change u.getReg .x3 + 0x4f0#64 = BitVec.ofNat 64 RO_R0
  rw [u3]; decide

end ShrincsGolfCandidate.S2769.Machine.Rodec
end -- VfBoot

section -- VerifyTopBase

/-!
# The verify program: tools (Wave 2 compact 217w `CODE_vf_start` + 6w `CODE_vf_end`)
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
theorem top_keep {s t : MachineState} {v : Nat} (h : TopSlotV s v) (e : EqOn atR s t) : TopSlotV t v :=
  ⟨(e.at 0x3520 (by decide) (by decide)).trans h.lo,
   (e.at 0x3528 (by decide) (by decide)).trans h.hi,
   (e.at 0x3538 (by decide) (by decide)).trans h.sent⟩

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

/-! ### Blocks of the program (direct indexing into 217w `CODE_vf_start` and 6w `CODE_vf_end`) -/

abbrev PV (k : Nat) : Word := VF_PC_vf_start + BitVec.ofNat 64 (4 * k)

theorem mainCut (k len : Nat) (first : 1 ≤ k) (inside : k + len ≤ 215) :
    CodeAt verifyImage (PV k) ((CODE_vf_start.drop k).take len) := by
  have cut := CodeAt.sub codeAt_VF_vf_start (k - 1) len (by
    rw [show (CODE_vf_start.drop 1).length = 214 by decide]; omega)
  have words : (((CODE_vf_start.drop 1).drop (k - 1)).take len) = (CODE_vf_start.drop k).take len := by
    rw [List.drop_drop, show 1 + (k - 1) = k by omega]
  have pc : VF_PC_vf_start + 4#64 + BitVec.ofNat 64 (4 * (k - 1)) = PV k := by
    unfold PV
    rw [BitVec.add_assoc, show (4#64 : Word) = BitVec.ofNat 64 4 by rfl, bv_ofNat_add]
    congr 2
    omega
  rwa [words, pc] at cut

theorem blk {cfg : Config} {k len fuel : Nat} {r : Result} (hrun : symRun cfg ((CODE_vf_start.drop k).take len) (PV k) fuel = some r)
    (h : k + len ≤ 215) (s : MachineState) (hpc : s.pc = PV k) (ho : r.obligs s)
    (first : 1 ≤ k := by decide) : Steps verifyImage s r.steps r.cycles (r.toState s) :=
  symRun_sound hrun (mainCut k len first h) s hpc ho

shrincs_block v1        := symRun { noAlias := true } ((CODE_vf_start.drop 1).take 7)   (PV 1)   40
shrincs_block vLoop     := symRun { noAlias := true } ((CODE_vf_start.drop 8).take 5)   (PV 8)   40
shrincs_block v13       := symRun {}                  ((CODE_vf_start.drop 13).take 1)  (PV 13)  40
shrincs_block vCkA      := symRun {}                  ((CODE_vf_start.drop 14).take 2)  (PV 14)  30
shrincs_block vCkB      := symRun {}                  ((CODE_vf_start.drop 16).take 4)  (PV 16)  30
shrincs_block vCkC      := symRun {}                  ((CODE_vf_start.drop 20).take 4)  (PV 20)  30
shrincs_block vCkD      := symRun {}                  ((CODE_vf_start.drop 24).take 9)  (PV 24)  30
shrincs_block vCkE      := symRun {}                  ((CODE_vf_start.drop 33).take 16) (PV 33)  30
shrincs_block vCkF      := symRun {}                  ((CODE_vf_start.drop 49).take 2)  (PV 49)  30
shrincs_block vCkG      := symRun {}                  ((CODE_vf_start.drop 51).take 1)  (PV 51)  30
shrincs_block vDhA      := symRun {}                  ((CODE_vf_start.drop 52).take 9) (PV 52)  40
shrincs_block vDhA2     := symRun {}                  ((CODE_vf_start.drop 61).take 2)  (PV 61)  20
shrincs_block vDhA3     := symRun {}                  ((CODE_vf_start.drop 63).take 1)  (PV 63)  20
shrincs_block vDhB      := symRun {}                  ((CODE_vf_start.drop 64).take 25) (PV 64)  60
shrincs_block vDhC      := symRun {}                  ((CODE_vf_start.drop 89).take 11) (PV 89)  40
shrincs_block vDlInit   := symRun {}                  ((CODE_vf_start.drop 100).take 2) (PV 100) 20
shrincs_block vDlBody   := symRun {}                  ((CODE_vf_start.drop 102).take 9) (PV 102) 40
shrincs_block vDlFix    := symRun {}                  ((CODE_vf_start.drop 111).take 2) (PV 111) 20
shrincs_block vDlBack   := symRun {}                  ((CODE_vf_start.drop 113).take 1) (PV 113) 20
shrincs_block vDfA0     := symRun {}                  ((CODE_vf_start.drop 114).take 6) (PV 114) 40
shrincs_block vR014A    := symRun {}                  ((CODE_vf_start.drop 120).take 3) (PV 120) 20
shrincs_block vR014B    := symRun {}                  ((CODE_vf_start.drop 124).take 4) (PV 124) 20
shrincs_block vDfB      := symRun {}                  ((CODE_vf_start.drop 128).take 5) (PV 128) 20
shrincs_block vDlK1     := symRun {}                  ((CODE_vf_start.drop 133).take 3) (PV 133) 20
shrincs_block vDlK2     := symRun {}                  ((CODE_vf_start.drop 137).take 3) (PV 137) 20
shrincs_block vDfC      := symRun {}                  ((CODE_vf_start.drop 140).take 3) (PV 140) 20
shrincs_block vJoinPre  := symRun {}                  ((CODE_vf_start.drop 143).take 4) (PV 143) 20
shrincs_block vJoinPost := symRun {}                  ((CODE_vf_start.drop 147).take 7) (PV 147) 20
shrincs_block v50       := symRun {}                  ((CODE_vf_start.drop 154).take 5) (PV 154) 20
shrincs_block v62       := symRun {}                  ((CODE_vf_start.drop 208).take 4) (PV 208) 20
shrincs_block v73       := symRun {}                  ((CODE_vf_start.drop 212).take 3) (PV 212) 20

theorem endCut (k len : Nat) (inside : k + len ≤ 6) :
    CodeAt verifyImage (VF_PC_vf_end + BitVec.ofNat 64 (4 * k)) ((CODE_vf_end.drop k).take len) :=
  CodeAt.sub codeAt_VF_vf_end k len (by rw [show CODE_vf_end.length = 6 by decide]; omega)

theorem blkEnd {cfg : Config} {k len fuel : Nat} {r : Result} (hrun : symRun cfg ((CODE_vf_end.drop k).take len) (VF_PC_vf_end + BitVec.ofNat 64 (4 * k)) fuel = some r)
    (h : k + len ≤ 6) (s : MachineState) (hpc : s.pc = VF_PC_vf_end + BitVec.ofNat 64 (4 * k)) (ho : r.obligs s) :
    Steps verifyImage s r.steps r.cycles (r.toState s) :=
  symRun_sound hrun (endCut k len h) s hpc ho

shrincs_block v86 := symRun {} (CODE_vf_end.take 2) (VF_PC_vf_end + BitVec.ofNat 64 (4 * 0)) 20
shrincs_block v91 := symRun {} ((CODE_vf_end.drop 2).take 3) (VF_PC_vf_end + BitVec.ofNat 64 (4 * 2)) 20

end ShrincsGolfCandidate.S2769.Machine.VerifyTopP

end -- VerifyTopBase

section -- VerifyTopRun
/-!
# The verify program, from its end to its start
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

theorem ecall_at (t : MachineState) (hpc : t.pc = VF_PC_vf_end + BitVec.ofNat 64 (4 * 5)) :
    fetch verifyImage t = some (.base .ECALL) :=
  (CodeAt.fetch_at (endCut 5 1 (by decide)) 0 _ rfl t (hpc.trans rfl)).trans decode_ecall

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

theorem cmp_run (s : MachineState) (hpc : s.pc = VF_PC_vf_end) (raw pk : PublicKey)
    (h13 : s.getReg .x13 = raw.extractLsb' 0 64) (h14 : s.getReg .x14 = raw.extractLsb' 64 64) (hk : PkInMem s pk) :
    Sim s (pure (raw == pk)) 5 5 Done := by
  have p1 : (v86.res.toState s).pc = if (s.getReg .x13 != s.getMem 32#64) then 0xffc#64 else VF_PC_vf_end + BitVec.ofNat 64 (4 * 2) := by
    simp only [Result.toState_pc, v86.res, E.eval, CmpOp.eval, Addr.eval]; rfl
  rw [h13, hk.1] at p1
  rw [beq_two]
  refine Sim.steps (blkEnd (k := 0) (len := 2) v86 (by decide) s (hpc.trans (by decide)) trivial) 2 (by decide) (by decide) (n := 3) (K := 3) ?_
  by_cases h0 : raw.extractLsb' 0 64 = pk.extractLsb' 0 64
  · rw [if_neg (by simp [h0])] at p1
    have r14 : (v86.res.toState s).getReg .x14 = raw.extractLsb' 64 64 := h14
    have m40 : (v86.res.toState s).getMem 40#64 = pk.extractLsb' 64 64 := hk.2
    have x10 : (v91.res.toState (v86.res.toState s)).getReg .x10 = (v86.res.toState s).getReg .x14 ^^^ (v86.res.toState s).getMem 40#64 := by
      simp only [Result.toState_getReg, v91.res, RegFile.get, E.eval, BinOp.eval]
    have hq : (v91.res.toState (v86.res.toState s)).getReg .x10 = 0#64 ↔ raw.extractLsb' 64 64 = pk.extractLsb' 64 64 := by
      rw [x10, r14, m40]; exact BitVec.xor_eq_zero_iff
    refine (Sim.steps (blkEnd (k := 2) (len := 3) v91 (by decide) _ p1 trivial) 3 (by decide) (by decide)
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
  z78 : s.getMem 0x1378#64 = 0#64

variable {pk : PublicKey}

theorem Fr.next {s t : MachineState} (h : Fr pk s) (h2 : t.getReg .x2 = s.getReg .x2) (h3 : t.getReg .x3 = s.getReg .x3) (h4 : t.getReg .x4 = s.getReg .x4)
    {ws : List (Nat × Nat)} (hm : MemEqOutside ws s t)
    (d : disj roR ws = true) (d' : disj ioR ws = true) (d'' : disj [(0x1378, 0x1380)] ws = true := by decide) : Fr pk t :=
  ⟨h2.trans h.x2, h3.trans h.x3, h4.trans h.x4, ro_keep h.ro (eqOn hm d), pk_keep h.pk (eqOn hm d'), mt_keep h.mt (eqOn hm d),
    (eqOn hm d'' 0x1378#64 ⟨(0x1378, 0x1380), by simp, by decide, by decide⟩).trans h.z78⟩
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

/-- `ht_verify` (stackless, cursor in `x27`) and the comparison with the public key (`x13`/`x14`). -/
theorem ht_run (HT : HtSpec) (s : MachineState) (hpc : s.pc = VF_PC_ht_verify) (gd : GoodDigest) (p : ParsedSig) (top : Nat) (m : Node × Node)
    (hx3 : s.getReg .x3 = 0x1000#64) (hx4 : s.getReg .x4 = 0x1000000#64)
    (hro : RodataAt s) (hpk : PkInMem s pk)
    (hp : Encodable p) (hsig : SigInMem s p) (hgd : DigMem s gd) (hb : top * (PK_R * 2 ^ mBit 3 1) < MERKLE_RADIX) (hsl : SlotsInMem s gd.pos p) (hat : TopSlotV s top) (hdp : ∀ l < 4, DpInMem s (dpA l) (htW l) (htV l)) (hz78 : s.getMem 0x1378#64 = 0#64)
    (hL : NodeRegs s .x12 .x13 .x14 m.1) (hR : NodeRegs s .x15 .x16 .x17 m.2)
    (hx27 : s.getReg .x27 = BitVec.ofNat 64 (0x30a0 + 32 * gd.pos.uLog)) (hhi1 : nodeHiBit m.1 = 0) (hhi2 : nodeHiBit m.2 = 0) :
    Sim s (layersM gd.pos p (pkUnpackSum pk) top 3 0 m >>= fun o => pure (final pk o)) 109005 105205 Done := by
  have h := HT s gd p top m hpc hx3 hx4 hp hb hro hsig hgd hsl hat hdp hz78 hL hR hx27 hhi1 hhi2
  rw [pkSumIn_eq hpk] at h
  refine Sim.bind (n := 109000) (K := 105200) (n' := 5) (K' := 5)
    (P := fun t r => match r with
      | none => t.pc = 0xffc#64
      | some raw => t.pc = VF_PC_vf_end ∧ PkInMem t pk ∧ t.getReg .x13 = raw.extractLsb' 0 64 ∧ t.getReg .x14 = raw.extractLsb' 64 64)
    (SimRun.conseq h le_rfl ?_) ?_
  · rintro t r c ⟨⟨-, h3⟩, h4, h5⟩ _
    refine ⟨?_, h4.1⟩
    cases r with
    | none => exact Eq.trans h5 (by decide)
    | some raw => exact ⟨Eq.trans h5.1 (by decide), pk_keep hpk (eqOn h3 (by decide)), h5.2.1, h5.2.2⟩
  · rintro t r h3
    cases r with
    | none => exact (fail_run _ h3).mono (by decide) (by decide)
    | some raw => exact cmp_run _ h3.1 raw pk h3.2.2.1 h3.2.2.2 h3.2.1

/-- Memory where the counting tables go. -/
def Zero (s : MachineState) (b : Nat) : Prop := ∀ a : Word, b ≤ a.toNat → a.toNat < b + 0x18000 → s.getMem a = 0

/-- `bgs_verify` (stackless, 29,600 cycles): leaves tables alone and falls into `ht_verify` with `(L, R)` in `x12..x17` and cursor in `x27`. -/
theorem bgs_run (HT : HtSpec) (s : MachineState) (hpc : s.pc = PV 215) (gd : GoodDigest) (p : ParsedSig) (top : Nat) (hf : Fr pk s)
    (hp : Encodable p) (hsig : SigInMem s p) (hgd : DigMem s gd) (hb : top * (PK_R * 2 ^ mBit 3 1) < MERKLE_RADIX) (hsl : SlotsInMem s gd.pos p) (hat : TopSlotV s top)
    (hdp : ∀ l < 4, DpInMem s (dpA l) (htW l) (htV l)) (h17 : s.getReg .x17 ≠ 0#64) :
    Sim s (ftsVerifyM gd p >>= fun m => layersM gd.pos p (pkUnpackSum pk) top 3 0 m >>= fun o => pure (final pk o)) 138605 134805 Done := by
  have hpc' : s.pc = VF_PC_bgs_verify := hpc.trans (by decide)
  have hn : p.non 4 < 512 := by
    rw [ParsedSig.non, dif_pos (by decide)]; exact lt_trans (hp.2.1 4) (by decide)
  have h := bgsVerify_spec s hpc' hf.x3 hf.x4 gd p hf.ro hsig hgd hsl hp.2.2.2.2.2.2 hn h17
  refine Sim.bind (n := 29600) (K := 29600) (n' := 109005) (K' := 105205)
    (P := fun t r => t.pc = VF_PC_ht_verify ∧ t.getReg .x3 = s.getReg .x3 ∧ t.getReg .x4 = s.getReg .x4 ∧
      MemEqOutside [(0x1000, 0x1060), (0x1240, 0x1260)] s t ∧
      NodeRegs t .x12 .x13 .x14 r.1 ∧ NodeRegs t .x15 .x16 .x17 r.2 ∧
      t.getReg .x27 = BitVec.ofNat 64 (0x30a0 + 32 * gd.pos.uLog) ∧ nodeHiBit r.1 = 0 ∧ nodeHiBit r.2 = 0)
    (SimRun.conseq h le_rfl ?_) ?_
  · rintro t r c ⟨⟨h1, h2, h3⟩, h4, h5, hx27, hhi1, hhi2, h6⟩ _
    exact ⟨⟨h1, h2 .x3 (by decide), h2 .x4 (by decide), h3, h4, h5, hx27, hhi1, hhi2⟩, h6.1⟩
  · rintro t r ⟨h1, h3g, h4g, h3, h4, h5, hx27, hhi1, hhi2⟩
    have d0 : DpInMem t 0x28000 54 441 := dp_keep (s := s) (hdp 0 (by decide)) (eqOn h3 (by decide)) (by decide) (by decide)
    have d1 : DpInMem t 0x10000 43 397 := dp_keep (s := s) (hdp 1 (by decide)) (eqOn h3 (by decide)) (by decide) (by decide)
    refine ht_run HT t h1 gd p top r (h3g.trans hf.x3) (h4g.trans hf.x4) (ro_keep hf.ro (eqOn h3 (by decide))) (pk_keep hf.pk (eqOn h3 (by decide)))
      hp (sig_keep hsig (eqOn h3 (by decide))) (dg_keep hgd (eqOn h3 (by decide)))
      hb (slots_keep hsl (eqOn h3 (by decide))) (top_keep hat (eqOn h3 (by decide))) (fun l hl => ?_)
      ((h3 0x1378#64 (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> decide)).trans hf.z78) h4 h5 hx27 hhi1 hhi2
    rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl
    exacts [d0, d1, d0, dpInMem_mono d1 (by decide)]

/-- The two tables, then `bgs_verify`. -/
theorem dp_run (HT : HtSpec) (s : MachineState) (hpc : s.pc = PV 208) (gd : GoodDigest) (p : ParsedSig) (top : Nat) (hf : Fr pk s)
    (hp : Encodable p) (hsig : SigInMem s p) (hgd : DigMem s gd) (hb : top * (PK_R * 2 ^ mBit 3 1) < MERKLE_RADIX) (hsl : SlotsInMem s gd.pos p) (hat : TopSlotV s top)
    (z1 : Zero s 0x10000) (z2 : Zero s 0x28000) :
    Sim s (ftsVerifyM gd p >>= fun m => layersM gd.pos p (pkUnpackSum pk) top 3 0 m >>= fun o => pure (final pk o)) 195432 191632 Done := by
  refine Sim.steps (blk v62 (by decide) s hpc trivial) 4 (by decide) (by decide) (n := 195428) (K := 191628) ?_
  set u := v62.res.toState s
  have fu : Fr pk u := hf.same rfl rfl rfl fun _ => rfl
  obtain ⟨t, k, c, hk, hc, hst, ⟨h1, h2, h3⟩, h4, hx11, -⟩ := WDp.build_runV codeAt_VF_build_dp0_only u rfl 1 (by decide) z1 rfl rfl rfl 25143 (by decide)
  refine Sim.steps hst 25143 hk hc (n := 170285) (K := 166485) ?_
  replace h3 : MemEqOutside [(0x10000, 0x28000)] u t := h3
  have ft := fu.next (h2 .x2 (by decide)) (h2 .x3 (by decide)) (h2 .x4 (by decide)) h3 (by decide) (by decide)
  refine Sim.steps (blk v73 (by decide) t (rpc 212 h1 rfl (by decide)) trivial) 3 (by decide) (by decide) (n := 170282) (K := 166482) ?_
  set v := v73.res.toState t
  have fv : Fr pk v := ft.same rfl rfl rfl fun _ => rfl
  have z2' : Zero v 0x28000 := zero_keep z2 (eqOn (t := t) (s := u) h3 (by decide))
  obtain ⟨w, k', c', hk', hc', hst', ⟨g1, g2, g3⟩, g4, -, g17⟩ := WDp.build_runV codeAt_VF_build_dp0_only v rfl 0 (by decide) z2' rfl hx11 rfl 31677 (by decide)
  refine Sim.steps hst' 31677 hk' hc' (n := 138605) (K := 134805) ?_
  replace g3 : MemEqOutside [(0x28000, 0x40000)] v w := g3
  have e1 : MemEqOutside [(0x10000, 0x40000)] u w := fun a ha => by
    have := ha _ (List.mem_singleton.mpr rfl)
    exact (g3 a (by simp only [List.mem_singleton, forall_eq]; omega)).trans (h3 a (by simp only [List.mem_singleton, forall_eq]; omega))
  have d1 : DpInMem w 0x10000 43 397 := dp_keep (s := v) h4 (eqOn g3 (by decide)) (by decide) (by decide)
  refine bgs_run HT w (rpc 215 g1 rfl (by decide)) gd p top (fv.next (g2 .x2 (by decide)) (g2 .x3 (by decide)) (g2 .x4 (by decide)) g3 (by decide) (by decide)) hp (sig_keep (s := u) (sig_keep hsig fun _ _ => rfl) (eqOn e1 (by decide)))
    (dg_keep (s := u) (dg_keep hgd fun _ _ => rfl) (eqOn e1 (by decide))) hb (slots_keep (s := u) (slots_keep hsl fun _ _ => rfl) (eqOn e1 (by decide))) (top_keep (s := u) (top_keep hat fun _ _ => rfl) (eqOn e1 (by decide)))
    (fun l hl => ?_) (by rw [g17]; decide)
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
set_option linter.unusedSimpArgs false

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
    else ftsVerifyM gd p >>= fun m => layersM gd.pos p (pkUnpackSum pk) top 3 0 m >>= fun o => pure (final pk o)
/-- Verification after a good digest. -/
def afterDigest (pk : PublicKey) (p : ParsedSig) (gd : GoodDigest) (carry : Nat) : OracleComp HashSpec Bool := afterJoin pk p gd (authTopJoin p.authTopRem carry)

/-- The received signature. -/
structure Raw (s : MachineState) (p : ParsedSig) : Prop where
  ex : ∃ sig, readBuffer s 80 S_BYTES = sig ∧ decodeSig sig = some p
theorem Raw.keep {s t : MachineState} {p : ParsedSig} (h : Raw s p) (e : EqOn rawR s t) : Raw t p := by
  obtain ⟨sig, h1, h2⟩ := h.ex
  exact ⟨sig, (raw_keep e).trans h1, h2⟩

/-- Storing the top sibling (`TopSlotV` with `mask = -1`, leaving `x5 = 0x3000`), then `path_slots`. -/
theorem slots_run (HT : HtSpec) (PS : PathSpec) (s : MachineState) (hpc : s.pc = PV 154) (gd : GoodDigest) (p : ParsedSig) (top : Nat) (hf : Fr pk s) (hr : Raw s p)
    (hp : Encodable p) (hsig : SigInMem s p) (hgd : DigMem s gd) (hb : top * (PK_R * 2 ^ mBit 3 1) < MERKLE_RADIX) (z1 : Zero s 0x10000) (z2 : Zero s 0x28000)
    (t0 : s.getReg .x15 = BitVec.ofNat 64 (top * 2 ^ mBit 3 1)) (t1 : s.getReg .x16 = BitVec.ofNat 64 (top * 2 ^ mBit 3 1 / 2 ^ 64)) :
    Sim s (if !padOK gd.pos p then pure false else ftsVerifyM gd p >>= fun m => layersM gd.pos p (pkUnpackSum pk) top 3 0 m >>= fun o => pure (final pk o)) 196777 192977 Done := by
  refine Sim.steps (blk v50 (by decide) s hpc trivial) 5 (by decide) (by decide) (n := 196772) (K := 192972) ?_
  have hw : MemEqOutside [(0x3520, 0x3540)] s (v50.res.toState s) := writes s _ (by decide)
  set u := v50.res.toState s
  have fu : Fr pk u := hf.next rfl rfl rfl hw (by decide) (by decide)
  have su := sig_keep hsig (eqOn hw (by decide))
  have du := dg_keep hgd (eqOn hw (by decide))
  have au : TopSlotV u top := ⟨t0, t1, rfl⟩
  have zu1 : Zero u 0x10000 := zero_keep z1 (eqOn hw (by decide))
  have zu2 : Zero u 0x28000 := zero_keep z2 (eqOn hw (by decide))
  obtain ⟨sig, r1, r2⟩ := (hr.keep (eqOn hw (by decide))).ex
  obtain ⟨t, k, c, hk, hc, hst, ⟨h1, h2, h3⟩, hpad, h4⟩ := PS u sig p gd rfl fu.x3 fu.x4 rfl fu.ro r1 r2 su du
  refine Sim.steps hst 1340 hk hc (n := 195432) (K := 191632) ?_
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

theorem afterDigest_eq (pk : PublicKey) (p : ParsedSig) (gd : GoodDigest) (carry V : Nat) (hV : p.authTopRem * HMSG_T + carry = V) :
    afterDigest pk p gd carry = if V * (PK_R * 2 ^ mBit 3 1) < MERKLE_RADIX then
      (if !padOK gd.pos p then pure false else ftsVerifyM gd p >>= fun m => layersM gd.pos p (pkUnpackSum pk) V 3 0 m >>= fun o => pure (final pk o)) else pure false := by
  have e : authTopJoin p.authTopRem carry = if V * (PK_R * 2 ^ mBit 3 1) < MERKLE_RADIX then some V else none := by rw [← hV]; rfl
  unfold afterDigest
  rewrite [e]
  by_cases h : V * (PK_R * 2 ^ mBit 3 1) < MERKLE_RADIX
  · rewrite [if_pos h, if_pos h]; rfl
  · rewrite [if_neg h, if_neg h]; rfl

/-- The modulus in the data section. -/
theorem ro_T : roWords.getD 70 0 = BitVec.ofNat 64 HMSG_T := by decide +kernel

/-- The carried part of the top sibling (via `vf_muladd128` + 7w shift & range check). -/
theorem join_run (HT : HtSpec) (PS : PathSpec) (s : MachineState) (hpc : s.pc = PV 143) (gd : GoodDigest) (p : ParsedSig) (carry : Nat) (hc : carry < HMSG_T) (hf : Fr pk s)
    (hraw : Raw s p) (hp : Encodable p) (hsig : SigInMem s p) (hgd : DigMem s gd) (z1 : Zero s 0x10000) (z2 : Zero s 0x28000)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 carry) : Sim s (afterDigest pk p gd carry) 196806 193006 Done := by
  have hgp := hf.x3; have htp := hf.x4
  have st1 := blk vJoinPre (by decide) s hpc (by
    simp only [Result.obligs, vJoinPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hgp, htp]; decide)
  set u := vJoinPre.res.toState s with hu
  have m1 : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have r1 : RegsPreserved [.x1, .x15, .x16, .x17] s u := SymState.regsPreserved rfl s _
  have hr : p.authTopRem < AUTH_TOP_HI * 2 ^ 80 := hp.2.2.1
  have hT : s.getMem 16776352#64 = BitVec.ofNat 64 HMSG_T := (hf.ro 70 (by decide)).trans ro_T
  have u15 : u.getReg .x15 = BitVec.ofNat 64 p.authTopRem := by
    simp only [hu, Result.toState_getReg, vJoinPre.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hgp]; exact hsig.top.1
  have u16 : u.getReg .x16 = BitVec.ofNat 64 (p.authTopRem / 2 ^ 64) := by
    simp only [hu, Result.toState_getReg, vJoinPre.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hgp]; exact hsig.top.2
  have u17 : u.getReg .x17 = BitVec.ofNat 64 HMSG_T := by
    simp only [hu, Result.toState_getReg, vJoinPre.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, htp]; exact hT
  have u10 : u.getReg .x10 = BitVec.ofNat 64 carry := (r1 .x10 (by decide)).trans h10
  have u1 : u.getReg .x1 = PV 147 := rfl
  have upc : u.pc = VF_PC_vf_muladd128 := rfl
  obtain ⟨v, st2, vpc, v15, v16, r2, m2⟩ :=
    ShrincsGolfCandidate.S2769.Machine.vfMuladd128_specV codeAt_VF_vf_muladd128 u upc
      p.authTopRem HMSG_T carry (by unfold AUTH_TOP_HI at hr; omega) (by decide) (by unfold HMSG_T at hc; omega) u15 u16 u17 u10
  have vpc' : v.pc = PV 147 := rpc 147 vpc u1 (by decide)
  have st3 := blk vJoinPost (by decide) v vpc' trivial
  set t := vJoinPost.res.toState v with ht
  have r3 : RegsPreserved [.x6, .x15, .x16, .x31] v t := SymState.regsPreserved rfl v _
  have m3 : ∀ a, t.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl v _ a).trans ((m2 a).trans (m1 a))
  have stAll : Steps verifyImage s 19 28 t := Steps.of_eq ((st1.trans st2).trans st3) rfl rfl
  refine Sim.steps stAll 29 (by decide) (by decide) (n := 196777) (K := 192977) ?_
  have hV' : p.authTopRem * HMSG_T + carry < 2 ^ 109 := by unfold HMSG_T AUTH_TOP_HI at *; omega
  generalize hV : p.authTopRem * HMSG_T + carry = V at hV' v15 v16
  obtain ⟨q1, q2⟩ := shl19 hV'
  have v15' : v.getReg .x15 = BitVec.ofNat 64 (V % 2 ^ 64) := v15.trans (BitVec.eq_of_toNat_eq (by simp))
  have t15 : t.getReg .x15 = BitVec.ofNat 64 (V * 2 ^ mBit 3 1) := by
    simp only [ht, Result.toState_getReg, vJoinPost.res, RegFile.get, E.eval, BinOp.eval, v15']; exact q1
  have t16 : t.getReg .x16 = BitVec.ofNat 64 (V * 2 ^ mBit 3 1 / 2 ^ 64) := by
    simp only [ht, Result.toState_getReg, vJoinPost.res, RegFile.get, E.eval, BinOp.eval, v15', v16]; exact q2
  have pc1 : t.pc = if (!(t.getReg .x16 >>> 56).ult 27#64) then 0xffc#64 else PV 154 := by
    simp only [ht, Result.toState_pc, Result.toState_getReg, vJoinPost.res, RegFile.get, E.eval, CmpOp.eval, BinOp.eval]; rfl
  have h2t : t.getReg .x2 = s.getReg .x2 := (r3 .x2 (by decide)).trans ((r2 .x2 (by decide)).trans (r1 .x2 (by decide)))
  have h3t : t.getReg .x3 = s.getReg .x3 := (r3 .x3 (by decide)).trans ((r2 .x3 (by decide)).trans (r1 .x3 (by decide)))
  have h4t : t.getReg .x4 = s.getReg .x4 := (r3 .x4 (by decide)).trans ((r2 .x4 (by decide)).trans (r1 .x4 (by decide)))
  have ft : Fr pk t := hf.same h2t h3t h4t m3
  have wt : Raw t p := hraw.keep fun a _ => m3 a
  have gt : SigInMem t p := sig_keep hsig fun a _ => m3 a
  have dt : DigMem t gd := dg_keep hgd fun a _ => m3 a
  have y1 : Zero t 0x10000 := fun a ha1 ha2 => (m3 a).trans (z1 a ha1 ha2)
  have y2 : Zero t 0x28000 := fun a ha1 ha2 => (m3 a).trans (z2 a ha1 ha2)
  have hcmp : (t.getReg .x16 >>> 56).ult 27#64 = decide (V * (PK_R * 2 ^ mBit 3 1) < MERKLE_RADIX) := by
    have e19 : 2 ^ mBit 3 1 = 2 ^ 19 := rfl
    rw [t16, e19, BitVec.ult, bv_shr_ofNat_toNat _ 56 (by omega), show (27#64 : Word).toNat = 27 from rfl, show MERKLE_RADIX = 135 * 2 ^ 120 from rfl]
    congr 1; rw [eq_iff_iff]; unfold PK_R; omega
  rw [afterDigest_eq pk p gd carry V hV]
  by_cases h : V * (PK_R * 2 ^ mBit 3 1) < MERKLE_RADIX
  · rw [hcmp, decide_eq_true h, if_neg (by decide)] at pc1
    rw [if_pos h]
    exact slots_run HT PS t pc1 gd p V ft wt hp gt dt h y1 y2 t15 t16
  · rw [hcmp, decide_eq_false h, if_pos (by decide)] at pc1
    rw [if_neg h]
    exact (fail_run _ pc1).mono (by decide) (by decide)

end ShrincsGolfCandidate.S2769.Machine.VerifyTopP
end -- VerifyTopStartA

section -- VfDigInline
namespace ShrincsGolfCandidate.S2769.Machine.VerifyTopP

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 (GoodDigest decodeHMsg roundL roundN)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.CodeW.Dig.M

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

private theorem vf_valid8 {a : Nat} (h8 : a % 8 = 0) (hb : a + 8 ≤ 0x1000000) :
    accessValid (BitVec.ofNat 64 a) 8 = true :=
  accessValid_of_nat _ 8 (by unfold MEMORY_BYTES; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)

/-! ### Inlined `check_hmsg` (`[14..53]`, 40w) and `decode_hmsg_fields` (`[54..144]`, 91w) -/

theorem vf_check_hmsg (s : MachineState) (hpc : s.pc = PV 14)
    (hgp : s.getReg .x3 = 0x1000#64) (htp : s.getReg .x4 = 0x1000000#64)
    (a : BitVec 256) (hro : RodataAt s) (hout : HoutAt s a) :
    ∃ t k cyc, k ≤ 45 ∧ cyc ≤ 73 ∧ Steps verifyImage s k cyc t ∧
      t.getReg .x2 = s.getReg .x2 ∧ t.getReg .x3 = 0x1000#64 ∧ t.getReg .x4 = 0x1000000#64 ∧
      (∀ m, t.getMem m = s.getMem m) ∧
      match decodeHMsg a with
      | none => t.pc = 0xffc#64
      | some (gd, carry) => t.pc = PV 52 ∧
          t.getReg .x10 = BitVec.ofNat 64 carry ∧
          t.getReg .x8 = BitVec.ofNat 64 (dgF1 a) ∧
          t.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val ∧
          t.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val ∧
          t.getReg .x16 = BitVec.ofNat 64 39 ∧
          t.getReg .x30 = BitVec.ofNat 64 (dw a 0) := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ := constAt_of hro
  obtain ⟨f1, f2, f3, fr⟩ := dg_fields a
  have l0 := dw_lt a 0; have l1 := dw_lt a 1; have l2 := dw_lt a 2; have l3 := dw_lt a 3
  have w0 := hout_dw hout 0 (by decide)
  have w1 := hout_dw hout 1 (by decide)
  have w2 := hout_dw hout 2 (by decide)
  have w3 := hout_dw hout 3 (by decide)
  have hbad : ∀ t k cyc, k ≤ 21 → cyc ≤ 35 → Steps verifyImage s k cyc t → t.pc = 0xffc#64 →
      t.getReg .x2 = s.getReg .x2 → t.getReg .x3 = 0x1000#64 → t.getReg .x4 = 0x1000000#64 →
      (∀ m, t.getMem m = s.getMem m) → ¬ dgOK a →
      ∃ t k cyc, k ≤ 45 ∧ cyc ≤ 73 ∧ Steps verifyImage s k cyc t ∧
        t.getReg .x2 = s.getReg .x2 ∧ t.getReg .x3 = 0x1000#64 ∧ t.getReg .x4 = 0x1000000#64 ∧
        (∀ m, t.getMem m = s.getMem m) ∧
        match decodeHMsg a with
        | none => t.pc = 0xffc#64
        | some (gd, carry) => t.pc = PV 52 ∧
            t.getReg .x10 = BitVec.ofNat 64 carry ∧
            t.getReg .x8 = BitVec.ofNat 64 (dgF1 a) ∧
            t.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val ∧
            t.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val ∧
            t.getReg .x16 = BitVec.ofNat 64 39 ∧
            t.getReg .x30 = BitVec.ofNat 64 (dw a 0) := by
    intro t k cyc hk hcyc st pt t2 t3 t4 tm hno
    refine ⟨t, k, cyc, by omega, by omega, st, t2, t3, t4, tm, ?_⟩
    rw [decodeHMsg_eq, CodeW.Dig.dec, if_neg fun h => hno ((ok_iff a).1 h)]
    exact pt
  -- 1: dgF1
  have s1 := blk vCkA (by decide) s hpc (by simp only [Result.obligs, vCkA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hgp, htp]; decide)
  set t1 := vCkA.res.toState s with ht1
  have r1 : RegsPreserved [.x8] s t1 := SymState.regsPreserved rfl s _
  have m1 : ∀ m, t1.getMem m = s.getMem m := SymState.memEq_of_nil rfl s _
  have e8 : t1.getReg .x8 = BitVec.ofNat 64 (dgF1 a) := by
    simp only [ht1, Result.toState_getReg, vCkA.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hgp, BitVec.reduceAdd]
    rw [show s.getMem 0x1048#64 = _ from w1, show (14#64 : Word).toNat % 64 = 14 from rfl, shr_nat 14 l1, f1]
  have p1 : t1.pc = PV 16 := rfl
  have t1_3 : t1.getReg .x3 = 0x1000#64 := (r1 .x3 (by decide)).trans hgp
  have t1_4 : t1.getReg .x4 = 0x1000000#64 := (r1 .x4 (by decide)).trans htp
  -- 2: dgF2
  have s2 := blk vCkB (by decide) t1 p1 (by simp only [Result.obligs, vCkB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, t1_3, t1_4]; decide)
  set t2 := vCkB.res.toState t1 with ht2
  have r2 : RegsPreserved [.x7, .x15] t1 t2 := SymState.regsPreserved rfl t1 _
  have m2 : ∀ m, t2.getMem m = s.getMem m := fun m => (SymState.memEq_of_nil rfl t1 _ m).trans (m1 m)
  have e15 : t2.getReg .x15 = BitVec.ofNat 64 (dgF2 a) := by
    simp only [ht2, Result.toState_getReg, vCkB.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, t1_3, m1, BitVec.reduceAdd]
    rw [show s.getMem 0x1050#64 = _ from w2, show (2#64 : Word).toNat % 64 = 2 from rfl, shr_nat 2 l2, f2]
  have p2 : t2.pc = if dgF2 a < HMSG_Q2 * HMSG_MID then PV 20 else 0xffc#64 := by
    have e7 : t2.getReg .x7 = BitVec.ofNat 64 (HMSG_Q2 * HMSG_MID) := by
      simp only [ht2, Result.toState_getReg, vCkB.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, t1_4, m1, BitVec.reduceAdd]; exact c1
    have hu : (t2.getReg .x15).ult (t2.getReg .x7) = decide (dgF2 a < HMSG_Q2 * HMSG_MID) := by
      rw [e15, e7]; exact S2769.Machine.Dig.bv_ult_nat (by rw [f2]; omega) (by decide)
    have hp2 : t2.pc = if (!(t2.getReg .x15).ult (t2.getReg .x7)) = true then 0xffc#64 else PV 20 := by
      simp only [ht2, Result.toState_pc, Result.toState_getReg, vCkB.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, t1_3, t1_4]; rfl
    rw [hp2, hu]; by_cases h' : dgF2 a < HMSG_Q2 * HMSG_MID <;> simp [h']
  have t2_2 : t2.getReg .x2 = s.getReg .x2 := (r2 .x2 (by decide)).trans (r1 .x2 (by decide))
  have t2_3 : t2.getReg .x3 = 0x1000#64 := (r2 .x3 (by decide)).trans t1_3
  have t2_4 : t2.getReg .x4 = 0x1000000#64 := (r2 .x4 (by decide)).trans t1_4
  by_cases h2 : dgF2 a < HMSG_Q2 * HMSG_MID
  swap
  · rw [if_neg h2] at p2
    exact hbad t2 _ _ (by decide) (by decide) (s1.trans s2) p2 t2_2 t2_3 t2_4 m2 fun h => h2 h.2.1
  rw [if_pos h2] at p2
  -- 3: dgF3
  have s3 := blk vCkC (by decide) t2 p2 (by simp only [Result.obligs, vCkC.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, t2_3, t2_4]; decide)
  set t3 := vCkC.res.toState t2 with ht3
  have r3 : RegsPreserved [.x7, .x16] t2 t3 := SymState.regsPreserved rfl t2 _
  have m3 : ∀ m, t3.getMem m = s.getMem m := fun m => (SymState.memEq_of_nil rfl t2 _ m).trans (m2 m)
  have e16 : t3.getReg .x16 = BitVec.ofNat 64 (dgF3 a) := by
    simp only [ht3, Result.toState_getReg, vCkC.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, t2_3, m2, BitVec.reduceAdd]
    rw [show s.getMem 0x1058#64 = _ from w3, show (1#64 : Word).toNat % 64 = 1 from rfl, shr_nat 1 l3, f3]
  have p3 : t3.pc = if dgF3 a < HMSG_Q3 * HMSG_MID then PV 24 else 0xffc#64 := by
    have e7 : t3.getReg .x7 = BitVec.ofNat 64 (HMSG_Q3 * HMSG_MID) := by
      simp only [ht3, Result.toState_getReg, vCkC.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, t2_4, m2, BitVec.reduceAdd]; exact c7
    have hu : (t3.getReg .x16).ult (t3.getReg .x7) = decide (dgF3 a < HMSG_Q3 * HMSG_MID) := by
      rw [e16, e7]; exact S2769.Machine.Dig.bv_ult_nat (by rw [f3]; omega) (by decide)
    have hp3 : t3.pc = if (!(t3.getReg .x16).ult (t3.getReg .x7)) = true then 0xffc#64 else PV 24 := by
      simp only [ht3, Result.toState_pc, Result.toState_getReg, vCkC.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, t2_3, t2_4]; rfl
    rw [hp3, hu]; by_cases h' : dgF3 a < HMSG_Q3 * HMSG_MID <;> simp [h']
  have t3_2 : t3.getReg .x2 = s.getReg .x2 := (r3 .x2 (by decide)).trans t2_2
  have t3_3 : t3.getReg .x3 = 0x1000#64 := (r3 .x3 (by decide)).trans t2_3
  have t3_4 : t3.getReg .x4 = 0x1000000#64 := (r3 .x4 (by decide)).trans t2_4
  by_cases h3 : dgF3 a < HMSG_Q3 * HMSG_MID
  swap
  · rw [if_neg h3] at p3
    exact hbad t3 _ _ (by decide) (by decide) ((s1.trans s2).trans s3) p3 t3_2 t3_3 t3_4 m3 fun h => h3 h.2.2.1
  rw [if_pos h3] at p3
  -- 4: dgGate
  have t3_8 : t3.getReg .x8 = BitVec.ofNat 64 (dgF1 a) := (r3 .x8 (by decide)).trans ((r2 .x8 (by decide)).trans e8)
  have hG : dgGate a < 2 ^ 64 := by
    have a0 : dgF1 a < 2 ^ 50 := by rw [f1]; omega
    have a1 : dgF1 a / HMSG_BASE < 2 ^ 30 := Nat.div_lt_of_lt_mul (lt_of_lt_of_le a0 (by decide))
    have a2 : dgF3 a / HMSG_MID < 2 ^ 63 := lt_of_le_of_lt (Nat.div_le_self _ _) (by rw [f3]; omega)
    have a3 : HMSG_Q3 < 2 ^ 30 := by decide
    have a4 := Nat.mul_le_mul a1.le a3.le
    change dgF1 a / HMSG_BASE * HMSG_Q3 + dgF3 a / HMSG_MID < 2 ^ 64; omega
  have s4 := blk vCkD (by decide) t3 p3 (by simp only [Result.obligs, vCkD.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, t3_4]; decide)
  set t4 := vCkD.res.toState t3 with ht4
  have r4 : RegsPreserved [.x7, .x28, .x29] t3 t4 := SymState.regsPreserved rfl t3 _
  have m4 : ∀ m, t4.getMem m = s.getMem m := fun m => (SymState.memEq_of_nil rfl t3 _ m).trans (m3 m)
  have e28 : t4.getReg .x28 = BitVec.ofNat 64 (dgGate a) := by
    simp only [ht4, Result.toState_getReg, vCkD.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, t3_4, BitVec.reduceAdd, m3, c2, c3, c4, t3_8, e16]
    rw [rv64_divu_ofNat _ HMSG_BASE (by rw [f1]; omega) (by decide) (by decide),
      rv64_divu_ofNat _ HMSG_MID (by rw [f3]; omega) (by decide) (by decide), bv_ofNat_mul, bv_ofNat_add]; rfl
  have p4 : t4.pc = if dgGate a < HMSG_K * HMSG_T then PV 33 else 0xffc#64 := by
    have e7 : t4.getReg .x7 = BitVec.ofNat 64 (HMSG_K * HMSG_T) := by
      simp only [ht4, Result.toState_getReg, vCkD.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, t3_4, BitVec.reduceAdd, m3]; exact c5
    have hu : (t4.getReg .x28).ult (t4.getReg .x7) = decide (dgGate a < HMSG_K * HMSG_T) := by
      rw [e28, e7]; exact S2769.Machine.Dig.bv_ult_nat hG (by decide)
    have hp4 : t4.pc = if (!(t4.getReg .x28).ult (t4.getReg .x7)) = true then 0xffc#64 else PV 33 := by
      simp only [ht4, Result.toState_pc, Result.toState_getReg, vCkD.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, t3_4]; rfl
    rw [hp4, hu]; by_cases h' : dgGate a < HMSG_K * HMSG_T <;> simp [h']
  have t4_2 : t4.getReg .x2 = s.getReg .x2 := (r4 .x2 (by decide)).trans t3_2
  have t4_3 : t4.getReg .x3 = 0x1000#64 := (r4 .x3 (by decide)).trans t3_3
  have t4_4 : t4.getReg .x4 = 0x1000000#64 := (r4 .x4 (by decide)).trans t3_4
  have s04 := ((s1.trans s2).trans s3).trans s4
  by_cases h4 : dgGate a < HMSG_K * HMSG_T
  swap
  · rw [if_neg h4] at p4
    exact hbad t4 _ _ (by decide) (by decide) s04 p4 t4_2 t4_3 t4_4 m4 fun h => h4 h.2.2.2
  rw [if_pos h4] at p4
  have h1 : dgF1 a < HMSG_Q1 * HMSG_BASE := by
    by_contra hc
    have q1 : HMSG_Q1 ≤ dgF1 a / HMSG_BASE := (Nat.le_div_iff_mul_le (by decide)).2 (Nat.le_of_not_lt hc)
    have q2 : HMSG_Q1 * HMSG_Q3 ≤ dgF1 a / HMSG_BASE * HMSG_Q3 := Nat.mul_le_mul_right _ q1
    have q3 : HMSG_K * HMSG_T ≤ HMSG_Q1 * HMSG_Q3 := by decide
    exact absurd (show dgF1 a / HMSG_BASE * HMSG_Q3 + dgF3 a / HMSG_MID < HMSG_K * HMSG_T from h4) (Nat.not_lt.2 (le_trans q3 (le_trans q2 (Nat.le_add_right _ _))))
  -- 5: carry, x30=dw 0, x13=lf2, dgV3
  have t4_8 : t4.getReg .x8 = BitVec.ofNat 64 (dgF1 a) := (r4 .x8 (by decide)).trans t3_8
  have s5 := blk vCkE (by decide) t4 p4 (by simp only [Result.obligs, vCkE.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, t4_3, t4_4]; decide)
  set t5 := vCkE.res.toState t4 with ht5
  have r5 : RegsPreserved [.x7, .x10, .x13, .x16, .x28, .x29, .x30] t4 t5 := SymState.regsPreserved rfl t4 _
  have t5_39 : t5.getReg .x16 = BitVec.ofNat 64 39 := by
    simp only [ht5, Result.toState_getReg, vCkE.res, RegFile.get, E.eval, BinOp.eval] <;> rfl
  have m5 : ∀ m, t5.getMem m = s.getMem m := fun m => (SymState.memEq_of_nil rfl t4 _ m).trans (m4 m)
  have t5_carry : t5.getReg .x10 = BitVec.ofNat 64 (dgGate a % HMSG_T) := by
    simp only [ht5, Result.toState_getReg, vCkE.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, t4_4, BitVec.reduceAdd, m4, c6, e28]
    exact rv64_remu_ofNat _ _ hG (by decide) (by decide)
  have e30 : t5.getReg .x30 = BitVec.ofNat 64 (dw a 0) := by
    simp only [ht5, Result.toState_getReg, vCkE.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, t4_3, BitVec.reduceAdd, m4]; exact w0
  have e13 : t5.getReg .x13 = BitVec.ofNat 64 (dgRaw a / 2 ^ 9 % 512) := by
    simp only [ht5, Result.toState_getReg, vCkE.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, t4_3, BitVec.reduceAdd, m4]
    rw [show s.getMem 0x1040#64 = _ from w0, show (9#64 : Word).toNat % 64 = 9 from rfl, shr_nat 9 l0]
    refine (and_nat 9 (by decide) (by omega)).trans (congrArg _ ?_); omega
  have hV : dgV3 a = dgF1 a / 39 % 135 * 2 ^ 4 + dw a 0 / 2 ^ 25 % 2 ^ 4 := by unfold dgV3; omega
  have hV3 := dgV3_lt a
  have f28 : t5.getReg .x28 = BitVec.ofNat 64 (dgV3 a) := by
    simp only [ht5, Result.toState_getReg, vCkE.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, t4_3, BitVec.reduceAdd, m4, t4_8]
    rw [show s.getMem 0x1040#64 = _ from w0, show (25#64 : Word).toNat % 64 = 25 from rfl, shr_nat 25 l0,
      rv64_divu_ofNat _ 39 (by rw [f1]; omega) (by decide) (by decide),
      rv64_remu_ofNat _ 135 (by rw [f1]; omega) (by decide) (by decide),
      show (4#64 : Word).toNat % 64 = 4 from rfl, shl_nat 4 (by decide) (by omega),
      show (15#64 : Word) = BitVec.ofNat 64 (2 ^ 4 - 1) from rfl, and_nat 4 (by decide) (by omega), bv_ofNat_add, hV]
  have p5 : t5.pc = if dgV3 a < 1560 then PV 51 else PV 49 := by
    have hu : (t5.getReg .x28).ult 1560#64 = decide (dgV3 a < 1560) := by
      rw [f28]; exact S2769.Machine.Dig.bv_ult_nat (by omega) (by decide)
    have hp5 : t5.pc = if (t5.getReg .x28).ult 1560#64 = true then PV 51 else PV 49 := by
      simp only [ht5, Result.toState_pc, Result.toState_getReg, vCkE.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, t4_3, t4_8]; rfl
    rw [hp5, hu]; by_cases h' : dgV3 a < 1560 <;> simp [h']
  -- 6: deep or shallow leaf3
  obtain ⟨t6, n6, hn6, s6, p6, r6, m6, B, e7, e28', hB0, hB, hval⟩ :
      ∃ t6 n6, n6 ≤ 2 ∧ Steps verifyImage t5 n6 n6 t6 ∧ t6.pc = PV 51 ∧ RegsPreserved [.x7, .x28] t5 t6 ∧
        (∀ m, t6.getMem m = t5.getMem m) ∧ ∃ B, t6.getReg .x7 = BitVec.ofNat 64 B ∧
          t6.getReg .x28 = BitVec.ofNat 64 (dgV3 a + if dgV3 a < 1560 then 0 else 312) ∧ 0 < B ∧ B < 7 ∧
          CodeW.Dig.pick 312 (dgV3 a) = (dgV3 a + if dgV3 a < 1560 then 0 else 312) / B := by
    have hpk : CodeW.Dig.pick 312 (dgV3 a) = if dgV3 a < 1560 then dgV3 a / 5 else 312 + (dgV3 a - 1560) / 6 := rfl
    rw [hpk]
    by_cases h : dgV3 a < 1560
    · rw [if_pos h] at p5; simp only [if_pos h, Nat.add_zero]
      exact ⟨t5, 0, by omega, Steps.refl _, p5, fun _ _ => rfl, fun _ => rfl, 5, rfl, f28, by decide, by decide, rfl⟩
    · rw [if_neg h] at p5; simp only [if_neg h]
      have sf := blk vCkF (by decide) t5 p5 trivial
      refine ⟨vCkF.res.toState t5, 2, le_rfl, sf, rfl, SymState.regsPreserved rfl t5 _, SymState.memEq_of_nil rfl t5 _,
        6, rfl, ?_, by decide, by decide, by omega⟩
      simp only [Result.toState_getReg, vCkF.res, RegFile.get, E.eval, BinOp.eval, f28, bv_ofNat_add]
  -- 7: divu x12
  have s7 := blk vCkG (by decide) t6 p6 trivial
  set t7 := vCkG.res.toState t6 with ht7
  have r7 : RegsPreserved [.x12] t6 t7 := SymState.regsPreserved rfl t6 _
  have m7 : ∀ m, t7.getMem m = s.getMem m := fun m => (SymState.memEq_of_nil rfl t6 _ m).trans ((m6 m).trans (m5 m))
  refine ⟨t7, _, _, ?_, ?_, ((s04.trans s5).trans s6).trans s7,
    (r7 .x2 (by decide)).trans ((r6 .x2 (by decide)).trans ((r5 .x2 (by decide)).trans t4_2)),
    (r7 .x3 (by decide)).trans ((r6 .x3 (by decide)).trans ((r5 .x3 (by decide)).trans t4_3)),
    (r7 .x4 (by decide)).trans ((r6 .x4 (by decide)).trans ((r5 .x4 (by decide)).trans t4_4)), m7, ?_⟩
  · simp only [vCkA.res, vCkB.res, vCkC.res, vCkD.res, vCkE.res, vCkG.res]; omega
  · simp only [vCkA.res, vCkB.res, vCkC.res, vCkD.res, vCkE.res, vCkG.res]; omega
  · rw [decodeHMsg_eq, CodeW.Dig.dec, if_pos ((ok_iff a).2 ⟨h1, h2, h3, h4⟩), gate_eq]
    refine ⟨rfl, ?_, (r7 .x8 (by decide)).trans ((r6 .x8 (by decide)).trans ((r5 .x8 (by decide)).trans t4_8)), ?_,
      (r7 .x13 (by decide)).trans ((r6 .x13 (by decide)).trans e13),
      (r7 .x16 (by decide)).trans ((r6 .x16 (by decide)).trans t5_39),
      (r7 .x30 (by decide)).trans ((r6 .x30 (by decide)).trans e30)⟩
    · exact (r7 .x10 (by decide)).trans ((r6 .x10 (by decide)).trans t5_carry)
    · simp only [ht7, Result.toState_getReg, vCkG.res, RegFile.get, E.eval, BinOp.eval, e7, e28']
      rw [rv64_divu_ofNat _ _ (by split_ifs <;> omega) hB0 (by omega), ← hval]; rfl

private theorem vf_leaf_turn (r T o : Nat) (hr : r < 14) (hT : T < 2 ^ 64) (ho : o < 512)
    (s : MachineState) (hpc : s.pc = PV 102)
    (h16 : s.getReg .x16 = BitVec.ofNat 64 (0x1400 + 8 * r))
    (h30 : s.getReg .x30 = BitVec.ofNat 64 (0x1400 + 8 * 2))
    (h17 : s.getReg .x17 = BitVec.ofNat 64 (0x1400 + 8 * 14))
    (h6 : s.getReg .x6 = BitVec.ofNat 64 T) (h28 : s.getReg .x28 = BitVec.ofNat 64 o)
    (h7 : s.getReg .x7 = if r < 2 then 4#64 else 3#64)
    (h31 : s.getReg .x31 = if r < 2 then 15#64 else 7#64) :
    ∃ t k, k ≤ 12 ∧ Steps verifyImage s k k t ∧ t.pc = PV (if r + 1 < 14 then 102 else 114) ∧
      RegsPreserved [.x6, .x7, .x16, .x28, .x29, .x31] s t ∧
      t.getReg .x16 = BitVec.ofNat 64 (0x1400 + 8 * (r + 1)) ∧
      t.getReg .x6 = BitVec.ofNat 64 (T / 2 ^ roundL r) ∧
      t.getReg .x28 = BitVec.ofNat 64 ((o * 2 ^ roundL r + T % 2 ^ roundL r) % 512) ∧
      t.getReg .x7 = (if r + 1 < 2 then 4#64 else 3#64) ∧
      t.getReg .x31 = (if r + 1 < 2 then 15#64 else 7#64) ∧
      t.getMem (BitVec.ofNat 64 (0x1400 + 8 * r)) = BitVec.ofNat 64 (T % 2 ^ roundL r) ∧
      t.getMem (BitVec.ofNat 64 (0x1480 + 8 * r)) = BitVec.ofNat 64 o ∧
      ∀ m, m ≠ BitVec.ofNat 64 (0x1400 + 8 * r) → m ≠ BitVec.ofNat 64 (0x1480 + 8 * r) → t.getMem m = s.getMem m := by
  have e128 : BitVec.ofNat 64 (0x1400 + 8 * r) + 128#64 = BitVec.ofNat 64 (0x1480 + 8 * r) := (bv_ofNat_add _ 128).trans (congrArg _ (by omega))
  have s1 := blk vDlBody (by decide) s hpc (by
    simp only [Result.obligs, vDlBody.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h16, e128, BitVec.add_zero]
    exact ⟨vf_valid8 (by omega) (by omega), vf_valid8 (by omega) (by omega)⟩)
  set t1 := vDlBody.res.toState s with ht1
  have e16 : s.getReg .x16 + 8#64 = BitVec.ofNat 64 (0x1400 + 8 * (r + 1)) := by rw [h16]; exact bv_ofNat_add _ 8
  have eT : s.getReg .x6 &&& s.getReg .x31 = BitVec.ofNat 64 (T % 2 ^ roundL r) := by
    rw [h6, h31]; by_cases h2 : r < 2
    · rw [if_pos h2, roundL, if_pos h2]; exact and_nat 4 (by decide) hT
    · rw [if_neg h2, roundL, if_neg h2, if_pos hr]; exact and_nat 3 (by decide) hT
  have hm1 : ∀ m, m ≠ BitVec.ofNat 64 (0x1400 + 8 * r) → m ≠ BitVec.ofNat 64 (0x1480 + 8 * r) → t1.getMem m = s.getMem m := fun m h1 h2 => by
    rw [ht1, Result.toState_getMem, memEval_eq_of_ne]
    intro kv hkv
    simp only [vDlBody.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;> simp only [Addr.eval, E.eval, h16, e128, BitVec.add_zero]
    · exact h2
    · exact h1
  have hreg1 : RegsPreserved [.x6, .x16, .x28, .x29] s t1 := SymState.regsPreserved rfl s _
  have ht1_16 : t1.getReg .x16 = BitVec.ofNat 64 (0x1400 + 8 * (r + 1)) := by
    simp only [ht1, Result.toState_getReg, vDlBody.res, RegFile.get, E.eval, BinOp.eval, e16]
  have ht1_6 : t1.getReg .x6 = BitVec.ofNat 64 (T / 2 ^ roundL r) := by
    simp only [ht1, Result.toState_getReg, vDlBody.res, RegFile.get, E.eval, BinOp.eval, h6, h7]
    by_cases h2 : r < 2
    · rw [if_pos h2, roundL, if_pos h2, show (4#64 : Word).toNat % 64 = 4 from rfl]; exact shr_nat 4 hT
    · rw [if_neg h2, roundL, if_neg h2, if_pos hr, show (3#64 : Word).toNat % 64 = 3 from rfl]; exact shr_nat 3 hT
  have ht1_28 : t1.getReg .x28 = BitVec.ofNat 64 ((o * 2 ^ roundL r + T % 2 ^ roundL r) % 512) := by
    simp only [ht1, Result.toState_getReg, vDlBody.res, RegFile.get, E.eval, BinOp.eval, eT, h28, h7]
    by_cases h2 : r < 2
    · rw [if_pos h2, roundL, if_pos h2, show 512 = 2 ^ 9 from rfl, ← and_nat 9 (by decide) (by omega),
          Nat.add_comm, ← or_nat 4 (by decide) (Nat.mod_lt _ (by decide)) (by omega), BitVec.or_comm]; rfl
    · rw [if_neg h2, roundL, if_neg h2, if_pos hr, show 512 = 2 ^ 9 from rfl, ← and_nat 9 (by decide) (by omega),
          Nat.add_comm, ← or_nat 3 (by decide) (Nat.mod_lt _ (by decide)) (by omega), BitVec.or_comm]; rfl
  have hm1_l : t1.getMem (BitVec.ofNat 64 (0x1400 + 8 * r)) = BitVec.ofNat 64 (T % 2 ^ roundL r) := by
    simp only [ht1, Result.toState_getMem, vDlBody.res, memEval, Addr.eval, E.eval, BinOp.eval, h16, e128, BitVec.add_zero]
    rw [if_neg (by intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega)]
    simp only [↓reduceIte]; exact eT
  have hm1_o : t1.getMem (BitVec.ofNat 64 (0x1480 + 8 * r)) = BitVec.ofNat 64 o := by
    simp only [ht1, Result.toState_getMem, vDlBody.res, memEval, Addr.eval, E.eval, h16, e128, ↓reduceIte, h28]
  have hmid : ∃ t2 k2, k2 ≤ 11 ∧ Steps verifyImage s k2 k2 t2 ∧ t2.pc = PV 113 ∧
      RegsPreserved [.x6, .x7, .x16, .x28, .x29, .x31] s t2 ∧
      t2.getReg .x16 = BitVec.ofNat 64 (0x1400 + 8 * (r + 1)) ∧
      t2.getReg .x6 = BitVec.ofNat 64 (T / 2 ^ roundL r) ∧
      t2.getReg .x28 = BitVec.ofNat 64 ((o * 2 ^ roundL r + T % 2 ^ roundL r) % 512) ∧
      t2.getReg .x7 = (if r + 1 < 2 then 4#64 else 3#64) ∧
      t2.getReg .x31 = (if r + 1 < 2 then 15#64 else 7#64) ∧
      (∀ m, t2.getMem m = t1.getMem m) := by
    by_cases h1 : r = 1
    · have hp1 : t1.pc = PV 111 := by
        simp only [ht1, Result.toState_pc, vDlBody.res, E.eval, BinOp.eval, CmpOp.eval, e16, h30, h1]; decide
      have s2 := blk vDlFix (by decide) t1 hp1 trivial
      set t2 := vDlFix.res.toState t1 with ht2
      have hreg2 : RegsPreserved [.x7, .x31] t1 t2 := SymState.regsPreserved rfl t1 _
      have ht1_7 : t1.getReg .x7 = 4#64 := (hreg1 .x7 (by decide)).trans (by rw [h7, if_pos (by omega)])
      have ht1_31 : t1.getReg .x31 = 15#64 := (hreg1 .x31 (by decide)).trans (by rw [h31, if_pos (by omega)])
      refine ⟨t2, 11, le_rfl, s1.trans s2, rfl, hreg1.trans hreg2 (by decide) (by decide),
        (hreg2 .x16 (by decide)).trans ht1_16, (hreg2 .x6 (by decide)).trans ht1_6, (hreg2 .x28 (by decide)).trans ht1_28,
        ?_, ?_, SymState.memEq_of_nil rfl t1 _⟩
      · rw [if_neg (by omega)]; simp [ht2, Result.toState_getReg, vDlFix.res, RegFile.get, E.eval, BinOp.eval, ht1_7]
      · rw [if_neg (by omega)]; simp [ht2, Result.toState_getReg, vDlFix.res, RegFile.get, E.eval, BinOp.eval, ht1_31]
    · have hne : BitVec.ofNat 64 (0x1400 + 8 * (r + 1)) ≠ BitVec.ofNat 64 (0x1400 + 8 * 2) := by
        intro h; have := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega
      have hp1 : t1.pc = PV 113 := by
        simp only [ht1, Result.toState_pc, vDlBody.res, E.eval, BinOp.eval, CmpOp.eval, e16, h30, bne_iff_ne, if_pos hne]; rfl
      have hiff : (r + 1 < 2) ↔ (r < 2) := by omega
      refine ⟨t1, 9, by omega, s1, hp1, hreg1.mono (by decide), ht1_16, ht1_6, ht1_28,
        (hreg1 .x7 (by decide)).trans (by rw [h7]; simp [hiff]),
        (hreg1 .x31 (by decide)).trans (by rw [h31]; simp [hiff]), fun _ => rfl⟩
  obtain ⟨t2, k2, hk2, st2, pt2, r2, t2_16, t2_6, t2_28, t2_7, t2_31, m2⟩ := hmid
  have s3 := blk vDlBack (by decide) t2 pt2 trivial
  set t3 := vDlBack.res.toState t2 with ht3
  have hreg3 : RegsPreserved [] t2 t3 := SymState.regsPreserved rfl t2 _
  have hm3 : ∀ m, t3.getMem m = t2.getMem m := SymState.memEq_of_nil rfl t2 _
  have t2_17 : t2.getReg .x17 = BitVec.ofNat 64 (0x1400 + 8 * 14) := (r2 .x17 (by decide)).trans h17
  refine ⟨t3, k2 + 1, by omega, st2.trans s3, ?_, r2.trans hreg3 (fun _ h => h) (by decide),
    (hreg3 .x16 (by simp)).trans t2_16, (hreg3 .x6 (by simp)).trans t2_6, (hreg3 .x28 (by simp)).trans t2_28,
    (hreg3 .x7 (by simp)).trans t2_7, (hreg3 .x31 (by simp)).trans t2_31,
    (hm3 _).trans ((m2 _).trans hm1_l), (hm3 _).trans ((m2 _).trans hm1_o),
    fun m h1 h2 => (hm3 m).trans ((m2 m).trans (hm1 m h1 h2))⟩
  simp only [ht3, Result.toState_pc, vDlBack.res, E.eval, CmpOp.eval, t2_16, t2_17,
    S2769.Machine.Dig.bv_ult_nat (by omega : 0x1400 + 8 * (r + 1) < 2 ^ 64) (by omega : 0x1400 + 8 * 14 < 2 ^ 64), decide_eq_true_eq]
  by_cases h : r + 1 < 14
  · rw [if_pos h, if_pos (by omega)]; rfl
  · rw [if_neg h, if_neg (by omega)]; rfl

private theorem vf_leaf_loop (X : Nat) (hX : X < 2 ^ 81) (O : Nat → Nat) (hO : ∀ r, O r < 512)
    (hOs : ∀ r < 14, O (r + 1) = (O r * 2 ^ roundL r + X / 2 ^ leafBit r % 2 ^ roundL r) % 512) :
    ∀ n r, r + n = 14 → ∀ s : MachineState, s.pc = PV (if r < 14 then 102 else 114) →
      CodeW.Dig.M.InlineV.LeafInv s X O r →
      ∃ t k, k ≤ 12 * n ∧ Steps verifyImage s k k t ∧ t.pc = PV 114 ∧
        RegsPreserved [.x6, .x7, .x16, .x28, .x29, .x31] s t ∧ CodeW.Dig.M.InlineV.LeafInv t X O 14 ∧
        MemEqOutside [(0x1400, 0x1500)] s t := by
  intro n
  induction n with
  | zero =>
    rintro r hr s hpc hI; obtain rfl : r = 14 := hr
    exact ⟨s, 0, by omega, Steps.refl _, hpc, fun _ _ => rfl, hI, fun _ _ => rfl⟩
  | succ n ih =>
    intro r hr s hpc hI
    have hr14 : r < 14 := by omega
    rw [if_pos hr14] at hpc
    have hB : 35 ≤ leafBit r := by unfold leafBit; split_ifs <;> omega
    have hT : X / 2 ^ leafBit r < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) hB) (by decide)) (by omega)
    have hbs : leafBit (r + 1) = leafBit r + roundL r := by unfold leafBit roundL; split_ifs <;> omega
    obtain ⟨t, k1, hk1, st, pt, rt, e16, e6, e28, e7, e31, w1, w2, mt⟩ :=
      vf_leaf_turn r _ (O r) hr14 hT (hO r) s hpc hI.x16 hI.x30 hI.x17 hI.x6 hI.x28 hI.x7 hI.x31
    have It : CodeW.Dig.M.InlineV.LeafInv t X O (r + 1) :=
      ⟨e16, by rw [e6, Nat.div_div_eq_div_mul, ← pow_add, hbs], by rw [e28, hOs r hr14],
       (rt _ (by decide)).trans hI.x17, (rt _ (by decide)).trans hI.x30, e7, e31,
       fun j hj => by
         by_cases h : j = r
         · rw [h, w1]
         · rw [mt _ (by intro he; have := congrArg BitVec.toNat he; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega)
             (by intro he; have := congrArg BitVec.toNat he; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega), hI.leaf j (by omega)],
       fun j hj => by
         by_cases h : j = r
         · rw [h, w2]
         · rw [mt _ (by intro he; have := congrArg BitVec.toNat he; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega)
             (by intro he; have := congrArg BitVec.toNat he; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega), hI.own j (by omega)]⟩
    have hm1 : MemEqOutside [(0x1400, 0x1500)] s t := fun m hm => by
      have h0 := hm _ (List.mem_singleton_self _); simp only at h0
      apply mt <;> (rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at h0; omega)
    obtain ⟨u, k2, hk2, su, pu, ru, Iu, mu⟩ := ih (r + 1) (by omega) t pt It
    exact ⟨u, k1 + k2, by omega, st.trans su, pu, rt.trans ru (fun _ h => h) (fun _ h => h), Iu, hm1.trans mu⟩

-- B is the row address minus 768. The end cursor is the unchanged stack base.
private theorem vf_r014_step (A B T : Nat) (hA8 : A % 8 = 0) (hA : 0x1470 ≤ A ∧ A ≤ 0x1480)
    (hB : B = 0xffe1f0 ∨ B = 0xffe2f0 ∨ B = 0xffe3f0) (hT : T < 2 ^ 64)
    (tab : List Nat)
    (hbyte : ∀ {s : MachineState}, MidTabAt s → ∀ k < 255, (s.getByte (BitVec.ofNat 64 (B + 768 + k))).zeroExtend 64 = BitVec.ofNat 64 (tab.getD k 0))
    (s : MachineState) (hpc : s.pc = PV 120) (hro : MidTabAt s)
    (h16 : s.getReg .x16 = BitVec.ofNat 64 A) (h29 : s.getReg .x29 = BitVec.ofNat 64 B)
    (hsp : s.getReg .x2 = 0xffe4f0#64) (h7 : s.getReg .x7 = 255#64) (h6 : s.getReg .x6 = BitVec.ofNat 64 T) :
    ∃ t, Steps verifyImage s 8 14 t ∧ t.pc = PV (if B + 256 < 0xffe4f0 then 120 else 128) ∧
      RegsPreserved [.x6, .x16, .x28, .x29] s t ∧
      t.getReg .x16 = BitVec.ofNat 64 (A + 8) ∧ t.getReg .x29 = BitVec.ofNat 64 (B + 256) ∧
      t.getReg .x6 = BitVec.ofNat 64 (T / 255) ∧
      t.getReg .x28 = BitVec.ofNat 64 (tab.getD (T % 255) 0) ∧
      t.getMem (BitVec.ofNat 64 (A + 144)) = BitVec.ofNat 64 (tab.getD (T % 255) 0) ∧
      ∀ m, m ≠ BitVec.ofNat 64 (A + 144) → t.getMem m = s.getMem m := by
  have hB_rng : 0xffe1f0 ≤ B ∧ B ≤ 0xffe3f0 := by rcases hB with rfl | rfl | rfl <;> omega
  have s1 := blk vR014A (by decide) s hpc trivial
  set t1 := vR014A.res.toState s with ht1
  have r1 : RegsPreserved [.x6, .x28] s t1 := SymState.regsPreserved rfl s _
  have m1 : ∀ m, t1.getMem m = s.getMem m := SymState.memEq_of_nil rfl s _
  have e6 : t1.getReg .x6 = BitVec.ofNat 64 (T / 255) := by
    simp only [ht1, Result.toState_getReg, vR014A.res, RegFile.get, E.eval, BinOp.eval, h6, h7]
    exact rv64_divu_ofNat T 255 hT (by decide) (by decide)
  have e28 : t1.getReg .x28 = BitVec.ofNat 64 (B + T % 255) := by
    simp only [ht1, Result.toState_getReg, vR014A.res, RegFile.get, E.eval, BinOp.eval, h6, h7, h29]
    rw [rv64_remu_ofNat T 255 hT (by decide) (by decide), bv_ofNat_add]; congr 1; omega
  have hA_lbu : t1.getReg .x28 + signExtend12 768#12 = BitVec.ofNat 64 (B + 768 + T % 255) := by
    rw [e28, show signExtend12 768#12 = BitVec.ofNat 64 768 from rfl, bv_ofNat_add,
      show B + T % 255 + 768 = B + 768 + T % 255 by omega]
  have s2 := Steps.of_lbu (rd := .x28) (rs1 := .x28) (off := 768#12)
    ((CodeAt.fetch_at (mainCut 123 1 (by decide) (by decide)) 0 _ rfl t1 rfl).trans rfl)
    (accessValid_of_nat _ _ (by unfold MEMORY_BYTES; rw [hA_lbu, bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [hA_lbu, bv_ofNat_toNat_of_lt (by omega)]; omega))
  set t2 := (t1.setReg .x28 ((t1.getByte (t1.getReg .x28 + signExtend12 768#12)).zeroExtend 64)).setPC (t1.pc + 4#64) with ht2
  have hro1 : MidTabAt t1 := hro.keep fun n _ _ => m1 _
  have f28 : t2.getReg .x28 = BitVec.ofNat 64 (tab.getD (T % 255) 0) := by
    rw [ht2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hA_lbu]
    exact hbyte hro1 (T % 255) (Nat.mod_lt _ (by decide))
  have r2 : RegsPreserved [.x28] t1 t2 := fun r hr => by
    rw [ht2, MachineState.getReg_setPC]
    exact MachineState.getReg_setReg_ne t1 .x28 r _ (fun h => hr (by simp [h]))
  have m2 : ∀ m, t2.getMem m = s.getMem m := fun m => by rw [ht2]; exact m1 m
  have p2 : t2.pc = PV 124 := rfl
  have g16 : t2.getReg .x16 = BitVec.ofNat 64 A := (r2 .x16 (by decide)).trans ((r1 .x16 (by decide)).trans h16)
  have g29 : t2.getReg .x29 = BitVec.ofNat 64 B := (r2 .x29 (by decide)).trans ((r1 .x29 (by decide)).trans h29)
  have gsp : t2.getReg .x2 = 0xffe4f0#64 := (r2 .x2 (by decide)).trans ((r1 .x2 (by decide)).trans hsp)
  have e144 : BitVec.ofNat 64 A + 144#64 = BitVec.ofNat 64 (A + 144) := bv_ofNat_add _ 144
  have s3 := blk vR014B (by decide) t2 p2 (by
    simp only [Result.obligs, vR014B.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, g16, e144]
    exact vf_valid8 (by omega) (by omega))
  set t3 := vR014B.res.toState t2 with ht3
  have r3 : RegsPreserved [.x16, .x29] t2 t3 := SymState.regsPreserved rfl t2 _
  have e16 : t3.getReg .x16 = BitVec.ofNat 64 (A + 8) := by
    simp only [ht3, Result.toState_getReg, vR014B.res, RegFile.get, E.eval, BinOp.eval, g16]; exact bv_ofNat_add _ 8
  have e29 : t3.getReg .x29 = BitVec.ofNat 64 (B + 256) := by
    simp only [ht3, Result.toState_getReg, vR014B.res, RegFile.get, E.eval, BinOp.eval, g29]; exact bv_ofNat_add _ 256
  refine ⟨t3, ((s1.trans s2).trans s3).of_eq rfl rfl, ?_,
    ((r1.mono (by decide)).trans r2 (fun _ h => h) (by decide)).trans r3 (fun _ h => h) (by decide),
    e16, e29, (r3 .x6 (by decide)).trans ((r2 .x6 (by decide)).trans e6), (r3 .x28 (by decide)).trans f28, ?_, ?_⟩
  · simp only [ht3, Result.toState_pc, vR014B.res, E.eval, BinOp.eval, CmpOp.eval, g29, gsp,
      show BitVec.ofNat 64 B + 256#64 = BitVec.ofNat 64 (B + 256) from bv_ofNat_add _ 256,
      show (0xffe4f0#64 : Word) = BitVec.ofNat 64 0xffe4f0 from rfl,
      S2769.Machine.Dig.bv_ult_nat (by omega : B + 256 < 2 ^ 64) (by decide : 0xffe4f0 < 2 ^ 64), decide_eq_true_eq]
    split_ifs <;> rfl
  · simp only [ht3, Result.toState_getMem, vR014B.res, memEval, Addr.eval, E.eval, g16, e144, ↓reduceIte, f28]
  · intro m hm
    rw [ht3, Result.toState_getMem, memEval_eq_of_ne, m2]
    intro kv hkv; simp only [vR014B.res, List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
    simpa only [Addr.eval, E.eval, g16, e144] using hm

private theorem vf_rk_turn (A Q T : Nat) (hA8 : A % 8 = 0) (hA : A < 0x2000) (hE : Q < 0x2000) (hT : T < 2 ^ 64)
    (s : MachineState) (hpc : s.pc = PV 133) (hro : MidTabAt s)
    (h16 : s.getReg .x16 = BitVec.ofNat 64 A) (h30 : s.getReg .x30 = BitVec.ofNat 64 Q)
    (h7 : s.getReg .x7 = 255#64) (htp : s.getReg .x4 = 0x1000000#64) (h6 : s.getReg .x6 = BitVec.ofNat 64 T) :
    ∃ t, Steps verifyImage s 7 13 t ∧ t.pc = PV (if A + 8 < Q then 133 else 140) ∧
      RegsPreserved [.x6, .x16, .x28] s t ∧ t.getReg .x16 = BitVec.ofNat 64 (A + 8) ∧
      t.getReg .x6 = BitVec.ofNat 64 (T / 255) ∧
      t.getMem (BitVec.ofNat 64 A) = BitVec.ofNat 64 (CodeW.Dig.midTab.getD (T % 255) 0) ∧
      ∀ m, m ≠ BitVec.ofNat 64 A → t.getMem m = s.getMem m := by
  have s1 := blk vDlK1 (by decide) s hpc trivial
  set t1 := vDlK1.res.toState s with ht1
  have r1 : RegsPreserved [.x6, .x28] s t1 := SymState.regsPreserved rfl s _
  have m1 : ∀ m, t1.getMem m = s.getMem m := SymState.memEq_of_nil rfl s _
  have e6 : t1.getReg .x6 = BitVec.ofNat 64 (T / 255) := by
    simp only [ht1, Result.toState_getReg, vDlK1.res, RegFile.get, E.eval, BinOp.eval, h6, h7]
    exact rv64_divu_ofNat T 255 hT (by decide) (by decide)
  have e28 : t1.getReg .x28 = BitVec.ofNat 64 (T % 255 + 0x1000000) := by
    simp only [ht1, Result.toState_getReg, vDlK1.res, RegFile.get, E.eval, BinOp.eval, h6, h7, htp]
    rw [rv64_remu_ofNat T 255 hT (by decide) (by decide), bv_ofNat_add]
  have hA_lbu : t1.getReg .x28 + signExtend12 0x970#12 = BitVec.ofNat 64 (0xfff970 + T % 255) := by
    rw [e28, show signExtend12 0x970#12 = BitVec.ofNat 64 (2 ^ 64 - 1680) from by decide, bv_ofNat_add]
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have s2 := Steps.of_lbu (rd := .x28) (rs1 := .x28) (off := 0x970#12)
    ((CodeAt.fetch_at (mainCut 136 1 (by decide) (by decide)) 0 _ rfl t1 rfl).trans rfl)
    (accessValid_of_nat _ _ (by unfold MEMORY_BYTES; rw [hA_lbu, bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [hA_lbu, bv_ofNat_toNat_of_lt (by omega)]; omega))
  set t2 := (t1.setReg .x28 ((t1.getByte (t1.getReg .x28 + signExtend12 0x970#12)).zeroExtend 64)).setPC (t1.pc + 4#64) with ht2
  have hro1 : MidTabAt t1 := hro.keep fun n _ _ => m1 _
  have f28 : t2.getReg .x28 = BitVec.ofNat 64 (CodeW.Dig.midTab.getD (T % 255) 0) := by
    rw [ht2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hA_lbu]
    exact mt_byte hro1 (Nat.mod_lt _ (by decide))
  have r2 : RegsPreserved [.x28] t1 t2 := fun r hr => by
    rw [ht2, MachineState.getReg_setPC]
    exact MachineState.getReg_setReg_ne t1 .x28 r _ (fun h => hr (by simp [h]))
  have m2 : ∀ m, t2.getMem m = s.getMem m := fun m => by rw [ht2]; exact m1 m
  have p2 : t2.pc = PV 137 := rfl
  have g16 : t2.getReg .x16 = BitVec.ofNat 64 A := (r2 .x16 (by decide)).trans ((r1 .x16 (by decide)).trans h16)
  have g30 : t2.getReg .x30 = BitVec.ofNat 64 Q := (r2 .x30 (by decide)).trans ((r1 .x30 (by decide)).trans h30)
  have s3 := blk vDlK2 (by decide) t2 p2 (by
    simp only [Result.obligs, vDlK2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, g16, BitVec.add_zero]
    exact vf_valid8 hA8 (by omega))
  set t3 := vDlK2.res.toState t2 with ht3
  have r3 : RegsPreserved [.x16] t2 t3 := SymState.regsPreserved rfl t2 _
  have e16 : t3.getReg .x16 = BitVec.ofNat 64 (A + 8) := by
    simp only [ht3, Result.toState_getReg, vDlK2.res, RegFile.get, E.eval, BinOp.eval, g16]; exact bv_ofNat_add _ 8
  refine ⟨t3, ((s1.trans s2).trans s3).of_eq rfl rfl, ?_,
    ((r1.mono (by decide)).trans r2 (fun _ h => h) (by decide)).trans r3 (fun _ h => h) (by decide),
    e16, (r3 .x6 (by decide)).trans ((r2 .x6 (by decide)).trans e6), ?_, ?_⟩
  · simp only [ht3, Result.toState_pc, vDlK2.res, E.eval, BinOp.eval, CmpOp.eval, g16, g30,
      show BitVec.ofNat 64 A + 8#64 = BitVec.ofNat 64 (A + 8) from bv_ofNat_add _ 8,
      S2769.Machine.Dig.bv_ult_nat (by omega : A + 8 < 2 ^ 64) (by omega : Q < 2 ^ 64), decide_eq_true_eq]
    split_ifs <;> rfl
  · simp only [ht3, Result.toState_getMem, vDlK2.res, memEval, Addr.eval, E.eval, g16, BitVec.add_zero, ↓reduceIte, f28]
  · intro m hm
    rw [ht3, Result.toState_getMem, memEval_eq_of_ne, m2]
    intro kv hkv; simp only [vDlK2.res, List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
    simpa only [Addr.eval, E.eval, g16, BitVec.add_zero] using hm

private theorem vf_rk_loop (Q : Nat) (hE : Q < 0x2000) :
    ∀ n A T, A + 8 * (n + 1) = Q → A % 8 = 0 → T < 2 ^ 64 → ∀ s : MachineState, s.pc = PV 133 → MidTabAt s →
      s.getReg .x16 = BitVec.ofNat 64 A → s.getReg .x30 = BitVec.ofNat 64 Q →
      s.getReg .x7 = 255#64 → s.getReg .x4 = 0x1000000#64 → s.getReg .x6 = BitVec.ofNat 64 T →
      ∃ t, Steps verifyImage s (7 * (n + 1)) (13 * (n + 1)) t ∧ t.pc = PV 140 ∧
        RegsPreserved [.x6, .x16, .x28] s t ∧ t.getReg .x16 = BitVec.ofNat 64 Q ∧
        (∀ j ≤ n, t.getMem (BitVec.ofNat 64 (A + 8 * j)) = BitVec.ofNat 64 (CodeW.Dig.midTab.getD (T / 255 ^ j % 255) 0)) ∧
        MemEqOutside [(A, Q)] s t := by
  intro n
  induction n with
  | zero =>
    intro A T hA h8 hT s hpc hro h16 h30 h7 htp h6
    obtain ⟨t, st, pt, rt, e16, -, w, mt⟩ := vf_rk_turn A Q T h8 (by omega) hE hT s hpc hro h16 h30 h7 htp h6
    rw [if_neg (by omega)] at pt
    refine ⟨t, st, pt, rt, by rw [e16, ← hA], fun j hj => ?_, fun m hm => mt m ?_⟩
    · obtain rfl : j = 0 := by omega
      rw [Nat.mul_zero, Nat.add_zero, w, pow_zero, Nat.div_one]
    · rintro rfl; have h0 := hm _ (List.mem_singleton_self _)
      rw [bv_ofNat_toNat_of_lt (by omega)] at h0; simp only at h0; omega
  | succ n ih =>
    intro A T hA h8 hT s hpc hro h16 h30 h7 htp h6
    obtain ⟨t, st, pt, rt, e16, e6, w, mt⟩ := vf_rk_turn A Q T h8 (by omega) hE hT s hpc hro h16 h30 h7 htp h6
    rw [if_pos (by omega)] at pt
    have hro1 : MidTabAt t := hro.keep fun m hm1 hm2 => mt _ (by
      intro he; have := congrArg BitVec.toNat he; rw [bv_ofNat_toNat_of_lt hm2, bv_ofNat_toNat_of_lt (by omega)] at this; omega)
    obtain ⟨u, su, pu, ru, f16, wu, mu⟩ := ih (A + 8) (T / 255) (by omega) (by omega) (lt_of_le_of_lt (Nat.div_le_self _ _) hT) t pt hro1
      e16 ((rt _ (by decide)).trans h30) ((rt _ (by decide)).trans h7) ((rt _ (by decide)).trans htp) e6
    refine ⟨u, (st.trans su).of_eq (by ring) (by ring), pu, rt.trans ru (fun _ h => h) (fun _ h => h), f16, fun j hj => ?_, fun m hm => ?_⟩
    · cases j with
      | zero =>
        rw [mu, Nat.mul_zero, Nat.add_zero, w, pow_zero, Nat.div_one]
        intro r hr; rw [List.mem_singleton.1 hr, bv_ofNat_toNat_of_lt (by omega)]; left; simp only; omega
      | succ j =>
        have h := wu j (by omega)
        rw [Nat.div_div_eq_div_mul, ← pow_succ', show A + 8 + 8 * j = A + 8 * (j + 1) by omega] at h; exact h
    · have h0 := hm _ (List.mem_singleton_self _); simp only at h0
      rw [mu, mt]
      · rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at h0; omega
      · intro r hr; rw [List.mem_singleton.1 hr]; simp only; omega

theorem vf_decode_fields (s : MachineState) (hpc : s.pc = PV 52)
    (hsp : s.getReg .x2 = 0xffe4f0#64)
    (hgp : s.getReg .x3 = 0x1000#64) (htp : s.getReg .x4 = 0x1000000#64)
    (a : BitVec 256) (gd : GoodDigest) (carry : Nat) (hout : HoutAt s a)
    (hmt : MidTabAt s) (hgd : decodeHMsg a = some (gd, carry))
    (h8 : s.getReg .x8 = BitVec.ofNat 64 (dgF1 a))
    (h12 : s.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val)
    (h13 : s.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val)
    (h39 : s.getReg .x16 = BitVec.ofNat 64 39)
    (h30 : s.getReg .x30 = BitVec.ofNat 64 (dw a 0)) :
    ∃ t k cyc, k ≤ 460 ∧ cyc ≤ 460 ∧ Steps verifyImage s k cyc t ∧
      t.pc = PV 143 ∧
      t.getReg .x2 = s.getReg .x2 ∧ t.getReg .x3 = 0x1000#64 ∧
      t.getReg .x4 = 0x1000000#64 ∧ t.getReg .x10 = s.getReg .x10 ∧
      MemEqOutside digestRange s t ∧ DigMem t gd := by
  have hgd60 : CodeW.Dig.dec CodeW.Dig.ok60 a = some (goodEquiv60 gd, carry) := decodeHMsg_some.1 hgd
  have hgeq : goodEquiv60 gd = ⟨CodeW.Dig.M.dgPos a, CodeW.Dig.M.dgChoice a⟩ := by
    rw [CodeW.Dig.dec] at hgd60; split_ifs at hgd60
    exact (Prod.mk.inj (Option.some.inj hgd60)).1.symm
  have h12' : s.getReg .x12 = BitVec.ofNat 64 (CodeW.Dig.M.dgPos a).lf3.val := by rw [h12]; exact congrArg (fun g => BitVec.ofNat 64 g.pos.lf3.val) hgeq
  have h13' : s.getReg .x13 = BitVec.ofNat 64 (CodeW.Dig.M.dgPos a).lf2.val := by rw [h13]; exact congrArg (fun g => BitVec.ofNat 64 g.pos.lf2.val) hgeq
  obtain ⟨f1, f2, f3, fr⟩ := dg_fields a
  have l0 := dw_lt a 0; have l1 := dw_lt a 1; have l2 := dw_lt a 2; have l3 := dw_lt a 3
  have w1 := hout_dw hout 1 (by decide)
  have w2 := hout_dw hout 2 (by decide)
  have w3 := hout_dw hout 3 (by decide)
  have hL := pos_lt (CodeW.Dig.M.dgPos a)
  have hX : dgRaw a < 2 ^ 81 := by omega
  have hu : 4 ≤ (CodeW.Dig.M.dgPos a).uLog ∧ (CodeW.Dig.M.dgPos a).uLog ≤ 6 := by simp only [CodeW.Dig.Pos.uLog, CodeW.Dig.Pos.sh, CodeW.Dig.shallow]; split_ifs <;> omega
  have hU : (CodeW.Dig.M.dgPos a).U ≤ 512 ∧ 0 < (CodeW.Dig.M.dgPos a).U := ⟨le_trans (Nat.pow_le_pow_right (by decide) hu.2) (by decide), by unfold CodeW.Dig.Pos.U; positivity⟩
  have hO := owner_lt (CodeW.Dig.M.dgPos a).U hU.1 hU.2 (CodeW.Dig.M.dgChoice a)
  have hO0 : CodeW.owner (CodeW.Dig.M.dgPos a).U (CodeW.Dig.M.dgChoice a) 0 = dw a 0 / 2 ^ 29 % 2 ^ (CodeW.Dig.M.dgPos a).uLog := by
    have e : dgRaw a / 2 ^ 29 = dw a 0 / 2 ^ 29 + 64 * (dgRaw a / 2 ^ 64 * 2 ^ 29) := by omega
    change dgRaw a / 2 ^ 29 % 64 % 2 ^ (CodeW.Dig.M.dgPos a).uLog = _
    rw [e, Nat.add_mul_mod_self_left]
    exact Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hu.2)
  have hOs : ∀ r < 14, CodeW.owner (CodeW.Dig.M.dgPos a).U (CodeW.Dig.M.dgChoice a) (r + 1) = (CodeW.owner (CodeW.Dig.M.dgPos a).U (CodeW.Dig.M.dgChoice a) r * 2 ^ roundL r + dgRaw a / 2 ^ leafBit r % 2 ^ roundL r) % 512 := fun r hr => by
    rw [CodeW.owner, dif_pos (by omega), ← leaf_val a (by omega : r < 15), CodeW.Choice.leaf, dif_pos (by omega)]; rfl
  -- Part 1: lf1 ([54..65])
  have sA1 := blk vDhA (by decide) s hpc (by simp only [Result.obligs, vDhA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hgp]; decide)
  set a1 := vDhA.res.toState s with ha1
  have rA1 : RegsPreserved [.x7, .x15, .x28, .x29] s a1 := SymState.regsPreserved rfl s _
  have mA1 : ∀ m, a1.getMem m = s.getMem m := SymState.memEq_of_nil rfl s _
  have hV1 := dgV1_lt a
  have hV1e : dgV1 a = dgF1 a % 39 * 2 ^ 7 + dw a 0 / 2 ^ 18 % 2 ^ 7 := by unfold dgV1; omega
  have a1_15 : a1.getReg .x15 = BitVec.ofNat 64 (dw a 1) := by
    simp only [ha1, Result.toState_getReg, vDhA.res, RegFile.get, E.eval, Addr.eval, hgp]; exact w1
  have a1_28 : a1.getReg .x28 = BitVec.ofNat 64 (dgV1 a) := by
    simp only [ha1, Result.toState_getReg, vDhA.res, RegFile.get, E.eval, BinOp.eval, h8, h39, h30]
    rw [rv64_remu_ofNat _ 39 (by rw [f1]; omega) (by decide) (by decide),
      show (7#64 : Word).toNat % 64 = 7 from rfl, shl_nat 7 (by decide) (by omega),
      show (18#64 : Word).toNat % 64 = 18 from rfl, shr_nat 18 l0,
      show (127#64 : Word) = BitVec.ofNat 64 (2 ^ 7 - 1) from rfl, and_nat 7 (by decide) (by omega), bv_ofNat_add, hV1e]
  have pA1 : a1.pc = if dgV1 a < 4800 then PV 63 else PV 61 := by
    have e29 : a1.getReg .x29 = 4800#64 := by
      simp only [ha1, Result.toState_getReg, vDhA.res, RegFile.get, E.eval, BinOp.eval, hgp]; decide
    have hu1 : (a1.getReg .x28).ult (a1.getReg .x29) = decide (dgV1 a < 4800) := by
      rw [a1_28, e29]; exact S2769.Machine.Dig.bv_ult_nat (by omega) (by decide)
    have hp1 : a1.pc = if (a1.getReg .x28).ult (a1.getReg .x29) = true then PV 63 else PV 61 := by
      simp only [ha1, Result.toState_pc, Result.toState_getReg, vDhA.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hgp]; rfl
    rw [hp1, hu1]; by_cases h' : dgV1 a < 4800 <;> simp [h']
  obtain ⟨a2, nA2, hnA2, sA2, pA2, rA2, mA2, B1, a2_7, a2_28, hB1_0, hB1, hval1, hsh1⟩ :
      ∃ a2 nA2, nA2 ≤ 2 ∧ Steps verifyImage a1 nA2 nA2 a2 ∧ a2.pc = PV 63 ∧ RegsPreserved [.x7, .x28] a1 a2 ∧
        (∀ m, a2.getMem m = a1.getMem m) ∧ ∃ B1, a2.getReg .x7 = BitVec.ofNat 64 B1 ∧
          a2.getReg .x28 = BitVec.ofNat 64 (dgV1 a + if dgV1 a < 4800 then 0 else 960) ∧ 0 < B1 ∧ B1 < 7 ∧
          CodeW.Dig.pick 960 (dgV1 a) = (dgV1 a + if dgV1 a < 4800 then 0 else 960) / B1 ∧
          B1 = 5 + CodeW.Dig.shallow 960 (CodeW.Dig.pick 960 (dgV1 a)) := by
    have hpk : CodeW.Dig.pick 960 (dgV1 a) = if dgV1 a < 4800 then dgV1 a / 5 else 960 + (dgV1 a - 4800) / 6 := rfl
    rw [hpk]
    by_cases h : dgV1 a < 4800
    · rw [if_pos h] at pA1; simp only [if_pos h, Nat.add_zero]
      exact ⟨a1, 0, by omega, Steps.refl _, pA1, fun _ _ => rfl, fun _ => rfl, 5, rfl, a1_28, by decide, by decide, rfl, by unfold CodeW.Dig.shallow; split_ifs <;> omega⟩
    · rw [if_neg h] at pA1; simp only [if_neg h]
      have sf := blk vDhA2 (by decide) a1 pA1 trivial
      refine ⟨vDhA2.res.toState a1, 2, le_rfl, sf, rfl, SymState.regsPreserved rfl a1 _, SymState.memEq_of_nil rfl a1 _,
        6, rfl, ?_, by decide, by decide, by omega, by unfold CodeW.Dig.shallow; split_ifs <;> omega⟩
      simp only [Result.toState_getReg, vDhA2.res, RegFile.get, E.eval, BinOp.eval, a1_28, bv_ofNat_add]
  have sA3 := blk vDhA3 (by decide) a2 pA2 trivial
  set t1 := vDhA3.res.toState a2 with ht1
  have rA3 : RegsPreserved [.x16] a2 t1 := SymState.regsPreserved rfl a2 _
  have r01 : RegsPreserved [.x7, .x15, .x16, .x28, .x29] s t1 :=
    ((rA1.mono (by decide)).trans rA2 (fun _ h => h) (by decide)).trans rA3 (fun _ h => h) (by decide)
  have m01 : ∀ m, t1.getMem m = s.getMem m := fun m => (SymState.memEq_of_nil rfl a2 _ m).trans ((mA2 m).trans (mA1 m))
  have t1_16 : t1.getReg .x16 = BitVec.ofNat 64 (CodeW.Dig.M.dgPos a).lf1.val := by
    simp only [ht1, Result.toState_getReg, vDhA3.res, RegFile.get, E.eval, BinOp.eval, a2_7, a2_28]
    rw [rv64_divu_ofNat _ _ (by split_ifs <;> omega) hB1_0 (by omega), ← hval1]; rfl
  have t1_7 : t1.getReg .x7 = BitVec.ofNat 64 (5 + CodeW.Dig.shallow 960 (CodeW.Dig.M.dgPos a).lf1.val) := by
    rw [rA3 .x7 (by decide), a2_7, hsh1]; rfl
  have t1_3 : t1.getReg .x3 = 0x1000#64 := (r01 .x3 (by decide)).trans hgp
  have t1_15 : t1.getReg .x15 = BitVec.ofNat 64 (dw a 1) := (rA3 .x15 (by decide)).trans ((rA2 .x15 (by decide)).trans a1_15)
  have t1_30 : t1.getReg .x30 = BitVec.ofNat 64 (dw a 0) := (r01 .x30 (by decide)).trans h30
  have t1_12 : t1.getReg .x12 = BitVec.ofNat 64 (CodeW.Dig.M.dgPos a).lf3.val := (r01 .x12 (by decide)).trans h12'
  have t1_13 : t1.getReg .x13 = BitVec.ofNat 64 (CodeW.Dig.M.dgPos a).lf2.val := (r01 .x13 (by decide)).trans h13'
  have sT1 := (sA1.trans sA2).trans sA3
  -- Part 2: HeadAt store + raw bits ([66..101])
  have sB := blk vDhB (by decide) t1 rfl (by simp only [Result.obligs, vDhB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, t1_3]; decide)
  set t2a := vDhB.res.toState t1 with ht2a
  have rB : RegsPreserved [.x6, .x7, .x28, .x29] t1 t2a := SymState.regsPreserved rfl t1 _
  have eU := CodeW.Dig.M.InlineV.uLog_val _ _ hL.2.1 hL.2.2.2
  rw [← t1_7, ← t1_12] at eU
  have e511 : t1.getReg .x30 &&& 511#64 = BitVec.ofNat 64 (CodeW.Dig.M.dgPos a).lf0.val := by
    rw [t1_30]; refine (and_nat 9 (by decide) l0).trans (congrArg _ ?_); change _ = dgRaw a % 512; omega
  have t2a_7 : t2a.getReg .x7 = BitVec.ofNat 64 (CodeW.Dig.M.dgPos a).uLog := eU
  have t2a_28 : t2a.getReg .x28 = BitVec.ofNat 64 (dw a 0 / 2 ^ 29 % 2 ^ (CodeW.Dig.M.dgPos a).uLog) := by
    rw [← CodeW.Dig.M.InlineV.own0_val _ _ l0 hu.1 hu.2, ← t1_30, ← t2a_7]; rfl
  have t2a_6 : t2a.getReg .x6 = BitVec.ofNat 64 (dw a 0 / 2 ^ 35 + dw a 1 % 2 ^ 14 * 2 ^ 29) := by
    rw [← or_nat 29 (by decide) (by omega) (by omega), ← shr_nat 35 l0, ← and_nat 14 (by decide) l1, ← t1_30, ← t1_15, ← hi_bits]; rfl
  have rdB : ∀ (off : Nat) {v : E}, readMem {} ⟨some (.reg .x3), BitVec.ofNat 64 (224 + off)⟩ vDhB.res.st.mem = some (v, []) →
      t2a.getMem (BitVec.ofNat 64 (0x10e0 + off)) = v.eval t1 := fun off v h => by
    rw [ht2a, Result.toState, ← ShrincsGolfCandidate.S2795.Machine.FieldRun.read_reg _ t1 _ .x3 _ h, t1_3, show (0x1000#64 : Word) = BitVec.ofNat 64 0x1000 from rfl, bv_ofNat_add]; congr 2; omega
  have H2a : CodeW.Dig.M.InlineV.HeadAt t2a (CodeW.Dig.M.dgPos a) (dw a 0 / 2 ^ 29 % 2 ^ (CodeW.Dig.M.dgPos a).uLog) := by
    refine ⟨(rdB 0 rfl).trans ?_, fun l hl => ?_, (rdB 48 rfl).trans t2a_28, (rdB 56 rfl).trans t2a_7⟩
    · have e := pos_val _ _ _ _ hL.1 hL.2.1 hL.2.2.1 hL.2.2.2
      rw [← e511, ← t1_16, ← t1_13, ← t1_12] at e; rw [CodeW.Dig.Pos.nat, ← e]
      simp only [E.eval, BinOp.eval, BitVec.reduceToNat, Nat.reduceMod]
    · interval_cases l
      · rw [show 0x10e8 + 8 * 0 = 0x10e0 + 8 from rfl, rdB 8 rfl, (CodeW.Dig.M.InlineV.leafAt_eq _).1]; exact e511
      · rw [show 0x10e8 + 8 * 1 = 0x10e0 + 16 from rfl, rdB 16 rfl, (CodeW.Dig.M.InlineV.leafAt_eq _).2.1]; exact t1_16
      · rw [show 0x10e8 + 8 * 2 = 0x10e0 + 24 from rfl, rdB 24 rfl, (CodeW.Dig.M.InlineV.leafAt_eq _).2.2.1]; exact t1_13
      · rw [show 0x10e8 + 8 * 3 = 0x10e0 + 32 from rfl, rdB 32 rfl, (CodeW.Dig.M.InlineV.leafAt_eq _).2.2.2]; exact t1_12
  have mB : MemEqOutside [(0x10e0, 0x1120)] t1 t2a := by
    refine SymState.memEqOutside t1 _ fun kv hkv m hm => ?_
    have h1 := hm _ (List.mem_cons_self ..); simp only at h1
    simp only [vDhB.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (intro he; rw [he] at h1; simp only [Addr.eval, E.eval, t1_3] at h1; revert h1; decide)
  have t2a_3 : t2a.getReg .x3 = 0x1000#64 := (rB .x3 (by decide)).trans t1_3
  have sC := blk vDhC (by decide) t2a rfl (by simp only [Result.obligs, vDhC.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, t2a_3]; decide)
  set t2 := vDhC.res.toState t2a with ht2
  have rC : RegsPreserved [.x6, .x14, .x15, .x16, .x17, .x29, .x30] t2a t2 := SymState.regsPreserved rfl t2a _
  have mC : ∀ m, t2.getMem m = t2a.getMem m := SymState.memEq_of_nil rfl t2a _
  have w2a : t2a.getMem 0x1050#64 = BitVec.ofNat 64 (dw a 2) := (mB _ (by decide)).trans ((m01 _).trans w2)
  have w3a : t2a.getMem 0x1058#64 = BitVec.ofNat 64 (dw a 3) := (mB _ (by decide)).trans ((m01 _).trans w3)
  have t2_6 : t2.getReg .x6 = BitVec.ofNat 64 (dgRaw a / 2 ^ 35) := by
    have e : t2.getReg .x6 = t2a.getReg .x6 ||| (t2a.getMem (t2a.getReg .x3 + 80#64) &&& 3#64) <<< 43 ||| (t2a.getMem (t2a.getReg .x3 + 88#64) &&& 1#64) <<< 45 := rfl
    rw [e, t2a_3, show t2a.getMem (0x1000#64 + 88#64) = _ from w3a, show t2a.getMem (0x1000#64 + 80#64) = _ from w2a, t2a_6,
      show (3#64 : Word) = BitVec.ofNat 64 (2 ^ 2 - 1) from rfl, and_nat 2 (by decide) l2, or_nat 43 (by decide) (by omega) (by omega),
      show (1#64 : Word) = BitVec.ofNat 64 (2 ^ 1 - 1) from rfl, and_nat 1 (by decide) l3, or_nat 45 (by decide) (by omega) (by omega)]
    congr 1; omega
  have t2_14 : t2.getReg .x14 = BitVec.ofNat 64 (dw a 2) := by
    simp only [ht2, Result.toState_getReg, vDhC.res, RegFile.get, E.eval, Addr.eval, t2a_3]; exact w2a
  have t2_15 : t2.getReg .x15 = BitVec.ofNat 64 (dw a 3) := by
    simp only [ht2, Result.toState_getReg, vDhC.res, RegFile.get, E.eval, Addr.eval, t2a_3]; exact w3a
  have t2_16 : t2.getReg .x16 = 0x1400#64 := by simp [ht2, Result.toState_getReg, vDhC.res, RegFile.get, E.eval, BinOp.eval, t2a_3]
  have t2_17 : t2.getReg .x17 = 0x1470#64 := by simp [ht2, Result.toState_getReg, vDhC.res, RegFile.get, E.eval, BinOp.eval, t2a_3]
  have t2_30 : t2.getReg .x30 = 0x1410#64 := by simp [ht2, Result.toState_getReg, vDhC.res, RegFile.get, E.eval, BinOp.eval, t2a_3]
  have t2_28 : t2.getReg .x28 = BitVec.ofNat 64 (CodeW.owner (CodeW.Dig.M.dgPos a).U (CodeW.Dig.M.dgChoice a) 0) :=
    ((rC .x28 (by decide)).trans t2a_28).trans (by rw [hO0])
  have H2 : CodeW.Dig.M.InlineV.HeadAt t2 (CodeW.Dig.M.dgPos a) (dw a 0 / 2 ^ 29 % 2 ^ (CodeW.Dig.M.dgPos a).uLog) :=
    ⟨(mC _).trans H2a.pos, fun l hl => (mC _).trans (H2a.leaf l hl), (mC _).trans H2a.own0, (mC _).trans H2a.uLog⟩
  have m02 : MemEqOutside [(0x10e0, 0x1120)] s t2 := fun m hm => (mC m).trans ((mB m hm).trans (m01 m))
  have r12 : RegsPreserved [.x6, .x7, .x14, .x15, .x16, .x17, .x28, .x29, .x30] t1 t2 :=
    (rB.mono (by decide)).trans rC (fun _ h => h) (by decide)
  -- Part 3: unified leaf/owner loop ([102..115])
  have sLi := blk vDlInit (by decide) t2 rfl trivial
  set t2i := vDlInit.res.toState t2 with ht2i
  have rLi : RegsPreserved [.x7, .x31] t2 t2i := SymState.regsPreserved rfl t2 _
  have mLi : ∀ m, t2i.getMem m = t2.getMem m := SymState.memEq_of_nil rfl t2 _
  obtain ⟨t3, k3, hk3, sL, p3, rL, I3, mL⟩ := vf_leaf_loop (dgRaw a) hX _ hO hOs 14 0 rfl t2i rfl
    ⟨(rLi .x16 (by decide)).trans t2_16, (rLi .x6 (by decide)).trans t2_6, (rLi .x28 (by decide)).trans t2_28,
     (rLi .x17 (by decide)).trans t2_17, (rLi .x30 (by decide)).trans t2_30, rfl, rfl,
     fun j hj => absurd hj (by omega), fun j hj => absurd hj (by omega)⟩
  have r23 : RegsPreserved [.x6, .x7, .x16, .x28, .x29, .x31] t2 t3 := rLi.trans rL (by decide) (fun _ h => h)
  have m23 : MemEqOutside [(0x1400, 0x1500)] t2 t3 := fun m hm => (mL m hm).trans (mLi m)
  have t3_sp : t3.getReg .x2 = 0xffe4f0#64 := (r23 .x2 (by decide)).trans ((r12 .x2 (by decide)).trans ((r01 .x2 (by decide)).trans hsp))
  have t3_3 : t3.getReg .x3 = 0x1000#64 := (r23 .x3 (by decide)).trans ((r12 .x3 (by decide)).trans t1_3)
  have t3_8 : t3.getReg .x8 = BitVec.ofNat 64 (dgF1 a) := (r23 .x8 (by decide)).trans ((r12 .x8 (by decide)).trans ((r01 .x8 (by decide)).trans h8))
  -- Part 4: round-14 leaf/owner + 3-iter r0/r1/r14 loop ([116..129])
  have sA0 := blk vDfA0 (by decide) t3 p3 (by simp only [Result.obligs, vDfA0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, I3.x16]; decide)
  set t4a := vDfA0.res.toState t3 with ht4a
  have rA0 : RegsPreserved [.x6, .x7, .x29, .x30] t3 t4a := SymState.regsPreserved rfl t3 _
  have mA0 : MemEqOutside [(0x1470, 0x1478), (0x14f0, 0x14f8)] t3 t4a := by
    refine SymState.memEqOutside t3 _ fun kv hkv m hm => ?_
    have h1 := hm _ (List.mem_cons_self ..); have h2 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only [vDfA0.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;> (intro he; rw [he] at h1 h2; simp only [Addr.eval, E.eval, I3.x16] at h1 h2; revert h1 h2; decide)
  have w14a : t4a.getMem 0x1470#64 = t3.getReg .x6 := by
    simp only [ht4a, Result.toState_getMem, vDfA0.res, memEval, Addr.eval, E.eval, I3.x16]; rfl
  have o14a : t4a.getMem 0x14f0#64 = t3.getReg .x28 := by
    simp only [ht4a, Result.toState_getMem, vDfA0.res, memEval, Addr.eval, E.eval, I3.x16]; rfl
  have t4a_6 : t4a.getReg .x6 = BitVec.ofNat 64 (dgF1 a / 5265) := by
    simp only [ht4a, Result.toState_getReg, vDfA0.res, RegFile.get, E.eval, BinOp.eval, t3_3, t3_8,
      show (0x1000#64 + 1169#64 : Word) = 5265#64 from rfl]
    exact rv64_divu_ofNat _ 5265 (by rw [f1]; omega) (by decide) (by decide)
  have t4a_16 : t4a.getReg .x16 = 0x1470#64 := (rA0 .x16 (by decide)).trans I3.x16
  have hro4a : MidTabAt t4a := hmt.keep fun n hn1 hn2 => by
    rw [mA0, m23, m02] <;> intro r hr <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr <;> rw [bv_ofNat_toNat_of_lt hn2]
    · rw [hr]; simp only; omega
    · rw [hr]; simp only; omega
    · rcases hr with rfl | rfl <;> simp only <;> omega
  -- 3 iterations: r0, r1, r14
  have t4a_sp : t4a.getReg .x2 = 0xffe4f0#64 := (rA0 .x2 (by decide)).trans t3_sp
  have t4a_29 : t4a.getReg .x29 = 0xffe1f0#64 := by
    simp only [ht4a, Result.toState_getReg, vDfA0.res, RegFile.get, E.eval, BinOp.eval, t3_sp] <;> rfl
  obtain ⟨t4b, s4b, p4b, r4b, t4b_16, t4b_29, t4b_6, -, k0b, m4b⟩ :=
    vf_r014_step 0x1470 0xffe1f0 (dgF1 a / 5265) (by decide) (by decide) (.inl rfl) (by rw [f1]; omega) CodeW.Dig.r0Tab
      (fun h k hk => r0_byte h hk) t4a rfl hro4a t4a_16 t4a_29 t4a_sp rfl t4a_6
  have hro4b : MidTabAt t4b := hro4a.keep fun n hn1 hn2 => m4b _ (by
    intro he; have := congrArg BitVec.toNat he; rw [bv_ofNat_toNat_of_lt hn2, bv_ofNat_toNat_of_lt (by decide)] at this; omega)
  obtain ⟨t4c, s4c, p4c, r4c, t4c_16, t4c_29, t4c_6, -, k1c, m4c⟩ :=
    vf_r014_step 0x1478 0xffe2f0 (dgF1 a / 5265 / 255) (by decide) (by decide) (.inr (.inl rfl)) (by rw [f1]; omega) CodeW.Dig.r1Tab
      (fun h k hk => r1_byte h hk) t4b p4b hro4b t4b_16 t4b_29 ((r4b .x2 (by decide)).trans t4a_sp) ((r4b .x7 (by decide)).trans rfl) t4b_6
  have hro4c : MidTabAt t4c := hro4b.keep fun n hn1 hn2 => m4c _ (by
    intro he; have := congrArg BitVec.toNat he; rw [bv_ofNat_toNat_of_lt hn2, bv_ofNat_toNat_of_lt (by decide)] at this; omega)
  obtain ⟨t4, s4d, p4d, r4d, t4_16, -, -, t4_28, -, m4d⟩ :=
    vf_r014_step 0x1480 0xffe3f0 (dgF1 a / 5265 / 255 / 255) (by decide) (by decide) (.inr (.inr rfl)) (by rw [f1]; omega) CodeW.Dig.r14Tab
      (fun h k hk => r14_byte h hk) t4c p4c hro4c t4c_16 t4c_29 ((r4c .x2 (by decide)).trans ((r4b .x2 (by decide)).trans t4a_sp))
      ((r4c .x7 (by decide)).trans ((r4b .x7 (by decide)).trans rfl)) t4c_6
  have r34 : RegsPreserved [.x6, .x7, .x16, .x28, .x29, .x30] t3 t4 :=
    (((rA0.mono (by decide)).trans r4b (fun _ h => h) (by decide)).trans r4c (fun _ h => h) (by decide)).trans r4d (fun _ h => h) (by decide)
  have m4ad : ∀ m, m ≠ 0x1500#64 → m ≠ 0x1508#64 → m ≠ 0x1510#64 → t4.getMem m = t4a.getMem m := fun m h0 h1 h2 =>
    (m4d m h2).trans ((m4c m h1).trans (m4b m h0))
  -- Part 5: store r14 at 0x1570 + r2..r13 loop ([130..144])
  have t4_14 : t4.getReg .x14 = BitVec.ofNat 64 (dw a 2) := (r34 .x14 (by decide)).trans ((r23 .x14 (by decide)).trans t2_14)
  have t4_15 : t4.getReg .x15 = BitVec.ofNat 64 (dw a 3) := (r34 .x15 (by decide)).trans ((r23 .x15 (by decide)).trans t2_15)
  have t4_7 : t4.getReg .x7 = 255#64 := (r4d .x7 (by decide)).trans ((r4c .x7 (by decide)).trans ((r4b .x7 (by decide)).trans rfl))
  have t4_4 : t4.getReg .x4 = 0x1000000#64 := (r34 .x4 (by decide)).trans ((r23 .x4 (by decide)).trans ((r12 .x4 (by decide)).trans ((r01 .x4 (by decide)).trans htp)))
  have sDfB := blk vDfB (by decide) t4 p4d (by simp only [Result.obligs, vDfB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, t4_16]; decide)
  set t5a := vDfB.res.toState t4 with ht5a
  have r5a : RegsPreserved [.x6, .x16, .x30, .x31] t4 t5a := SymState.regsPreserved rfl t4 _
  have m5a : ∀ m, m ≠ 0x1570#64 → t5a.getMem m = t4.getMem m := fun m hm => by
    rw [ht5a, Result.toState_getMem, memEval_eq_of_ne]
    intro kv hkv; simp only [vDfB.res, List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
    simpa only [Addr.eval, E.eval, t4_16, show (BitVec.ofNat 64 (0x1480 + 8) + 232#64 : Word) = 0x1570#64 from rfl] using hm
  have k14a : t5a.getMem 0x1570#64 = BitVec.ofNat 64 (CodeW.Dig.r14Tab.getD (dgF1 a / 5265 / 255 / 255 % 255) 0) := by
    simp only [ht5a, Result.toState_getMem, vDfB.res, memEval, Addr.eval, E.eval, t4_16,
      show (BitVec.ofNat 64 (0x1480 + 8) + 232#64 : Word) = 0x1570#64 from rfl, ↓reduceIte, t4_28]
  have t5a_6 : t5a.getReg .x6 = BitVec.ofNat 64 (dgF2 a) := by
    simp only [ht5a, Result.toState_getReg, vDfB.res, RegFile.get, E.eval, BinOp.eval, t4_14]
    rw [show (2#64 : Word).toNat % 64 = 2 from rfl, shr_nat 2 l2, f2]
  have t5a_16 : t5a.getReg .x16 = 0x1510#64 := by simp [ht5a, Result.toState_getReg, vDfB.res, RegFile.get, E.eval, BinOp.eval, t4_16]
  have t5a_30 : t5a.getReg .x30 = 0x1540#64 := by simp [ht5a, Result.toState_getReg, vDfB.res, RegFile.get, E.eval, BinOp.eval, t4_16]
  have t5a_31 : t5a.getReg .x31 = 0x1570#64 := by simp [ht5a, Result.toState_getReg, vDfB.res, RegFile.get, E.eval, BinOp.eval, t4_16]
  have hro5a : MidTabAt t5a := hro4c.keep fun n hn1 hn2 => (m5a _ (by
    intro he; have := congrArg BitVec.toNat he; rw [bv_ofNat_toNat_of_lt hn2] at this; simp only [BitVec.reduceToNat] at this; omega)).trans
    (m4d _ (by intro he; have := congrArg BitVec.toNat he; rw [bv_ofNat_toNat_of_lt hn2, bv_ofNat_toNat_of_lt (by decide)] at this; omega))
  obtain ⟨t5b, s5b, p5b, r5b, t5b_16, w5b, m5b⟩ :=
    vf_rk_loop 0x1540 (by decide) 5 0x1510 (dgF2 a) rfl rfl (by rw [f2]; omega) t5a rfl hro5a t5a_16 t5a_30 ((r5a .x7 (by decide)).trans t4_7) ((r5a .x4 (by decide)).trans t4_4) t5a_6
  have s5c := blk vDfC (by decide) t5b p5b trivial
  set t5c := vDfC.res.toState t5b with ht5c
  have r5c : RegsPreserved [.x6, .x30] t5b t5c := SymState.regsPreserved rfl t5b _
  have m5c : ∀ m, t5c.getMem m = t5b.getMem m := SymState.memEq_of_nil rfl t5b _
  have t5c_6 : t5c.getReg .x6 = BitVec.ofNat 64 (dgF3 a) := by
    simp only [ht5c, Result.toState_getReg, vDfC.res, RegFile.get, E.eval, BinOp.eval,
      (r5b .x15 (by decide)).trans ((r5a .x15 (by decide)).trans t4_15)]
    rw [show (1#64 : Word).toNat % 64 = 1 from rfl, shr_nat 1 l3, f3]
  have t5c_30 : t5c.getReg .x30 = 0x1570#64 := by
    simp only [ht5c, Result.toState_getReg, vDfC.res, RegFile.get, E.eval, BinOp.eval, (r5b .x30 (by decide)).trans t5a_30]; decide
  have p5c : t5c.pc = PV 133 := by
    simp only [ht5c, Result.toState_pc, vDfC.res, E.eval, CmpOp.eval, t5b_16, (r5b .x31 (by decide)).trans t5a_31]; decide
  have hro5c : MidTabAt t5c := hro5a.keep fun n hn1 hn2 => (m5c _).trans (m5b _ fun r hr => by rw [List.mem_singleton.1 hr, bv_ofNat_toNat_of_lt hn2]; right; simp only; omega)
  obtain ⟨t5d, s5d, p5d, r5d, t5d_16, w5d, m5d⟩ :=
    vf_rk_loop 0x1570 (by decide) 5 0x1540 (dgF3 a) rfl rfl (by rw [f3]; omega) t5c p5c hro5c
      ((r5c .x16 (by decide)).trans t5b_16) t5c_30 ((r5c .x7 (by decide)).trans ((r5b .x7 (by decide)).trans ((r5a .x7 (by decide)).trans t4_7)))
      ((r5c .x4 (by decide)).trans ((r5b .x4 (by decide)).trans ((r5a .x4 (by decide)).trans t4_4))) t5c_6
  have s5e := blk vDfC (by decide) t5d p5d trivial
  set t5 := vDfC.res.toState t5d with ht5
  have r5e : RegsPreserved [.x6, .x30] t5d t5 := SymState.regsPreserved rfl t5d _
  have m5e : ∀ m, t5.getMem m = t5d.getMem m := SymState.memEq_of_nil rfl t5d _
  have p5e : t5.pc = PV 143 := by
    simp only [ht5, Result.toState_pc, vDfC.res, E.eval, CmpOp.eval, t5d_16,
      (r5d .x31 (by decide)).trans ((r5c .x31 (by decide)).trans ((r5b .x31 (by decide)).trans t5a_31))]; decide
  have r45 : RegsPreserved [.x6, .x16, .x28, .x30, .x31] t4 t5 :=
    ((((r5a.mono (by decide)).trans r5b (fun _ h => h) (by decide)).trans r5c (fun _ h => h) (by decide)).trans r5d (fun _ h => h) (by decide)).trans r5e (fun _ h => h) (by decide)
  have m45 : MemEqOutside [(0x1510, 0x1578)] t4 t5 := fun m hm => by
    have h0 := hm _ (List.mem_singleton_self _); simp only at h0
    rw [m5e, m5d m (by intro r hr; rw [List.mem_singleton.1 hr]; simp only; omega), m5c,
      m5b m (by intro r hr; rw [List.mem_singleton.1 hr]; simp only; omega),
      m5a m (by rintro rfl; simp only [BitVec.reduceToNat] at h0; omega)]
  have mAll : MemEqOutside digestRange s t5 := fun m hm => by
    have h1 := hm (0x10e0, 0x1120) (by simp [digestRange])
    have h2 := hm (0x1400, 0x1578) (by simp [digestRange])
    simp only at h1 h2
    rw [m45 m (by intro r hr; rw [List.mem_singleton.1 hr]; simp only; omega),
      m4ad m (by rintro rfl; simp only [BitVec.reduceToNat] at h2; omega) (by rintro rfl; simp only [BitVec.reduceToNat] at h2; omega) (by rintro rfl; simp only [BitVec.reduceToNat] at h2; omega),
      mA0 m (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> simp only <;> omega),
      m23 m (by intro r hr; rw [List.mem_singleton.1 hr]; simp only; omega),
      m02 m (by intro r hr; rw [List.mem_singleton.1 hr]; simp only; omega)]
  have low : ∀ n < 0x1400, t5.getMem (BitVec.ofNat 64 n) = t2.getMem (BitVec.ofNat 64 n) := fun n hn => by
    rw [m45 _ (by intro r hr; rw [List.mem_singleton.1 hr, bv_ofNat_toNat_of_lt (by omega)]; simp only; omega),
      m4ad _ (by intro he; have := congrArg BitVec.toNat he; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp only [BitVec.reduceToNat] at this; omega)
        (by intro he; have := congrArg BitVec.toNat he; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp only [BitVec.reduceToNat] at this; omega)
        (by intro he; have := congrArg BitVec.toNat he; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp only [BitVec.reduceToNat] at this; omega),
      mA0 _ (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rw [bv_ofNat_toNat_of_lt (by omega)]; rcases hr with rfl | rfl <;> simp only <;> omega),
      m23 _ (by intro r hr; rw [List.mem_singleton.1 hr, bv_ofNat_toNat_of_lt (by omega)]; simp only; omega)]
  have mid : ∀ n, 0x1400 ≤ n → n < 0x1500 → n < 0x1470 ∨ 0x1478 ≤ n ∧ n < 0x14f0 → t5.getMem (BitVec.ofNat 64 n) = t3.getMem (BitVec.ofNat 64 n) := fun n hn1 hn2 hn3 => by
    rw [m45 _ (by intro r hr; rw [List.mem_singleton.1 hr, bv_ofNat_toNat_of_lt (by omega)]; simp only; omega),
      m4ad _ (by intro he; have := congrArg BitVec.toNat he; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp only [BitVec.reduceToNat] at this; omega)
        (by intro he; have := congrArg BitVec.toNat he; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp only [BitVec.reduceToNat] at this; omega)
        (by intro he; have := congrArg BitVec.toNat he; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp only [BitVec.reduceToNat] at this; omega),
      mA0 _ (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rw [bv_ofNat_toNat_of_lt (by omega)]; rcases hr with rfl | rfl <;> simp only <;> omega)]
  have hi5 : ∀ m : Word, m.toNat < 0x1510 ∨ 0x1570 ≤ m.toNat → t5.getMem m = t5a.getMem m := fun m hm => by
    rw [m5e, m5d m (by intro r hr; rw [List.mem_singleton.1 hr]; simp only; omega), m5c,
      m5b m (by intro r hr; rw [List.mem_singleton.1 hr]; simp only; omega)]
  obtain ⟨q0, q1, q14, q2, q3⟩ := wd_val a
  have hDm : CodeW.Dig.M.DigestInMem t5 (goodEquiv60 gd) := by
    rw [hgeq]
    refine ⟨(low 0x10e0 (by decide)).trans H2.pos, fun l hl => (low _ (by omega)).trans (H2.leaf l hl),
      ((low 0x1110 (by decide)).trans H2.own0).trans (by rw [← hO0]; rfl),
      (low 0x1118 (by decide)).trans H2.uLog, fun r hr => ?_, fun r hr => ?_, fun r => ?_⟩
    · dsimp only; rw [leaf_val a hr]
      by_cases h : r = 14
      · subst h
        have hm14 : t5.getMem 0x1470#64 = t4a.getMem 0x1470#64 :=
          (hi5 0x1470#64 (by decide)).trans ((m5a _ (by decide)).trans (m4ad _ (by decide) (by decide) (by decide)))
        refine (hm14.trans w14a).trans (I3.x6.trans (congrArg _ ?_))
        rw [show leafBit 14 = 79 from rfl, show roundL 14 = 2 from rfl]; omega
      · rw [mid _ (by omega) (by omega) (by omega)]; exact I3.leaf r (by omega)
    · rw [CodeW.Dig.Good.owner]
      by_cases h : r = 14
      · subst h
        have hm14 : t5.getMem 0x14f0#64 = t4a.getMem 0x14f0#64 :=
          (hi5 0x14f0#64 (by decide)).trans ((m5a _ (by decide)).trans (m4ad _ (by decide) (by decide) (by decide)))
        exact (hm14.trans o14a).trans I3.x28
      · rw [mid _ (by omega) (by omega) (by omega)]; exact I3.own r (by omega)
    · obtain ⟨r, hr⟩ := r
      change t5.getMem (BitVec.ofNat 64 (0x1500 + 8 * r)) = BitVec.ofNat 64 (CodeW.Dig.plainNo r (CodeW.Dig.word CodeW.Dig.p60 a r % roundN r))
      rcases (show r = 0 ∨ r = 1 ∨ (2 ≤ r ∧ r < 8) ∨ (8 ≤ r ∧ r < 14) ∨ r = 14 by omega) with rfl | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ | rfl
      · rw [CodeW.Dig.plainNo, if_pos rfl, q0, show roundN 0 = 255 from rfl]
        exact (hi5 0x1500#64 (by decide)).trans ((m5a _ (by decide)).trans ((m4d _ (by decide)).trans ((m4c _ (by decide)).trans k0b)))
      · rw [CodeW.Dig.plainNo, if_neg (by decide), if_pos rfl, q1, show roundN 1 = 255 from rfl]
        exact (hi5 0x1508#64 (by decide)).trans ((m5a _ (by decide)).trans ((m4d _ (by decide)).trans k1c))
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
        rw [CodeW.Dig.plainNo, if_neg (by omega), if_neg (by omega), if_pos (by omega), q2 j (by omega), show roundN (2 + j) = 255 from rfl]
        have hkeep : t5.getMem (BitVec.ofNat 64 (0x1510 + 8 * j)) = t5b.getMem (BitVec.ofNat 64 (0x1510 + 8 * j)) := by
          rw [m5e, m5d _ (by intro r hr; rw [List.mem_singleton.1 hr, bv_ofNat_toNat_of_lt (by omega)]; simp only; omega), m5c]
        rw [show 0x1500 + 8 * (2 + j) = 0x1510 + 8 * j by omega, hkeep, w5b j (by omega)]
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
        rw [CodeW.Dig.plainNo, if_neg (by omega), if_neg (by omega), if_pos (by omega), q3 j (by omega), show roundN (8 + j) = 255 from rfl]
        rw [show 0x1500 + 8 * (8 + j) = 0x1540 + 8 * j by omega, m5e, w5d j (by omega)]
      · rw [CodeW.Dig.plainNo, if_neg (by decide), if_neg (by decide), if_neg (by decide), q14, show roundN 14 = 255 from rfl]
        exact (hi5 0x1570#64 (by decide)).trans k14a
  have stTotal := ((((((((((sT1.trans sB).trans sC).trans sLi).trans sL).trans sA0).trans s4b).trans s4c).trans s4d).trans sDfB).trans s5b).trans ((s5c.trans s5d).trans s5e)
  have hkeepR : ∀ reg ∈ [Reg.x2, .x3, .x4, .x10], t5.getReg reg = s.getReg reg := fun reg hreg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
    rcases hreg with rfl | rfl | rfl | rfl <;>
      exact (r45 _ (by decide)).trans ((r34 _ (by decide)).trans ((r23 _ (by decide)).trans ((r12 _ (by decide)).trans (r01 _ (by decide)))))
  refine ⟨t5, _, _, ?_, ?_, stTotal, p5e, hkeepR .x2 (by simp), (hkeepR .x3 (by simp)).trans hgp, (hkeepR .x4 (by simp)).trans htp,
    hkeepR .x10 (by simp), mAll, digMem_of hDm⟩
  · simp only [vDhA.res, vDhA3.res, vDhB.res, vDhC.res, vDlInit.res, vDfA0.res, vDfB.res, vDfC.res]; omega
  · simp only [vDhA.res, vDhA3.res, vDhB.res, vDhC.res, vDlInit.res, vDfA0.res, vDfB.res, vDfC.res]; omega

end ShrincsGolfCandidate.S2769.Machine.VerifyTopP
end -- VfDigInline

section -- VerifyTopStartB
namespace ShrincsGolfCandidate.S2769.Machine.VerifyTopP

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

variable {pk : PublicKey}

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

/-- Inlined `check_hmsg` (`[14..53]`) and `decode_hmsg_fields` (`[54..144]`). -/
theorem dig_run (HT : HtSpec) (PS : PathSpec) (s : MachineState) (hpc : s.pc = PV 14) (p : ParsedSig) (a : BitVec 256) (hf : Fr pk s) (hh : HoutAt s a)
    (hraw : Raw s p) (hp : Encodable p) (hsig : SigInMem s p) (z1 : Zero s 0x10000) (z2 : Zero s 0x28000) : Sim s (afterHash pk p a) 197339 193539 Done := by
  obtain ⟨t, k, c, hk, hc, hst, t2, t3, t4, tm, hres⟩ := vf_check_hmsg s hpc hf.x3 hf.x4 a hf.ro hh
  refine (Sim.steps hst 73 (by omega) (by omega) (n := 197266) (K := 193466) ?_).mono (by decide) (by decide)
  unfold afterHash
  cases hd : decodeHMsg a with
  | none =>
    rw [hd] at hres
    exact (fail_run _ hres).mono (by decide) (by decide)
  | some q =>
    obtain ⟨gd, carry⟩ := q
    rw [hd] at hres
    obtain ⟨tpc, t10, t8, t12, t13, t39, t30⟩ := hres
    have ft : Fr pk t := hf.same t2 (t3.trans hf.x3.symm) (t4.trans hf.x4.symm) tm
    obtain ⟨w, k', c', hk', hc', hst', wpc, w2, w3, w4, w10, wm, wdg⟩ :=
      vf_decode_fields t tpc ft.x2 ft.x3 ft.x4 a gd carry (hout_keep hh fun b _ => tm b) ft.mt hd t8 t12 t13 t39 t30
    refine Sim.steps hst' 460 (by omega) (by omega) (n := 196806) (K := 193006) ?_
    exact join_run HT PS w wpc gd p carry (carry_lt hd)
      (ft.next w2 (w3.trans ft.x3.symm) (w4.trans ft.x4.symm) wm (by decide) (by decide))
      ((hraw.keep fun b _ => tm b).keep (eqOn wm (by decide))) hp
      (sig_keep (sig_keep hsig fun b _ => tm b) (eqOn wm (by decide))) wdg
      (zero_keep (zero_keep z1 fun b _ => tm b) (eqOn wm (by decide)))
      (zero_keep (zero_keep z2 fun b _ => tm b) (eqOn wm (by decide))) (w10.trans t10)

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

/-- The message hash (6-word copy loop, `0x1038` already 0). -/
theorem hash_run (HT : HtSpec) (PS : PathSpec) (s : MachineState) (hpc : s.pc = PV 1) (p : ParsedSig) (msg : Message) (hf : Fr pk s) (hmsg : MsgInMem s msg)
    (hraw : Raw s p) (hp : Encodable p) (hsig : SigInMem s p) (z1 : Zero s 0x10000) (z2 : Zero s 0x28000) (hz56 : s.getMem 0x1038#64 = 0#64) :
    Sim s (hQuery (wireHMsg (widen p.r) msg) >>= afterHash pk p) 197373 193572 Done := by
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
  refine Sim.steps stAll 28 le_rfl le_rfl (n := 197345) (K := 193544) ?_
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
  refine Sim.bind (n := 6) (K := 5) (n' := 197339) (K' := 193539)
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

/-- Prove the continuation equation before substituting the concrete hash programs. -/
private theorem parsedWith_bind
    (qMsg : ParsedSig → Query)
    (decH : BitVec 256 → Option (GoodDigest × Nat)) (join : ParsedSig → Nat → Option Nat)
    (pad : GoodDigest → ParsedSig → Bool)
    (fts : GoodDigest → ParsedSig → OracleComp HashSpec (Node × Node))
    (pk : PublicKey)
    (lays : GoodDigest → ParsedSig → Nat → Node × Node → OracleComp HashSpec (Option PublicKey))
    (p : ParsedSig)
    (aj : GoodDigest → Option Nat → OracleComp HashSpec Bool)
    (ad : Option (GoodDigest × Nat) → OracleComp HashSpec Bool)
    (hj : ∀ gd o, aj gd o = match o with
      | none => pure false
      | some t => if !pad gd p then pure false
        else fts gd p >>= fun m => lays gd p t m >>= fun k => pure (final pk k))
    (hd : ∀ d, ad d = match d with
      | none => pure false
      | some (gd, c) => aj gd (join p c)) :
    parsedWith qMsg decH join pad fts pk lays p = hQuery (qMsg p) >>= fun a => ad (decH a) := by
  unfold parsedWith
  refine bind_congr fun a => ?_
  rw [hd]
  rcases decH a with _ | ⟨gd, c⟩
  · rfl
  · simp only
    rw [hj]
    cases join p c <;> rfl

theorem parsed_eq (msg : Message) (p : ParsedSig) : verifyParsedM pk msg p = hQuery (wireHMsg (widen p.r) msg) >>= afterHash pk p := by
  exact parsedWith_bind (fun x => wireHMsg (widen x.r) msg) decodeHMsg
    (fun x c => authTopJoin x.authTopRem c) (fun gd x => padOK gd.pos x)
    ftsVerifyM pk (fun gd x t m => layersM gd.pos x (pkUnpackSum pk) t 3 0 m)
    p (afterJoin pk p) (afterDecode pk p) (fun _ _ => rfl) (fun _ => rfl)

/-- The whole program. -/
theorem all_run (UN : UnpackSpec) (HT : HtSpec) (PS : PathSpec) (msg : Message) (sig : Sig) : Sim (initialState vfSub .verify (msg, pk, sig)) (verifyIdeal pk msg sig) 257838 254037 Done := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := verify_init msg pk sig
  set s := initialState vfSub .verify (msg, pk, sig)
  obtain ⟨u, hst0, hu1, hux2, hux3, hux4, ⟨hr0, hr1, hr14, hmt, hro⟩, hlo⟩ := Rodec.vf_rodec s h1 h2 h6
  refine Sim.steps hst0 13222 (by decide) (by decide) (n := 244616) (K := 240815) ?_
  have eqlo : ∀ rs : List (Nat × Nat), (rs.all fun r => decide (r.2 ≤ RO_R0)) = true → EqOn rs s u := fun rs hrs a ⟨r, hr, _, h2'⟩ =>
    hlo a (by have := of_decide_eq_true (List.all_eq_true.mp hrs r hr); omega)
  have fu : Fr pk u := ⟨hux2, hux3, hux4, hro, ⟨(hlo _ (by decide)).trans h3.1, (hlo _ (by decide)).trans h3.2⟩,
    ⟨fun i hi => (hr0 i hi).trans (r0_words i hi), fun i hi => (hr1 i hi).trans (r1_words i hi),
     fun i hi => (hr14 i hi).trans (r14_words i hi), fun i hi => (hmt i hi).trans (mt_words i hi)⟩,
    (hlo 0x1378#64 (by decide)).trans (h7 0x1378#64 (by decide) (by decide))⟩
  have h4' : MsgInMem u msg := msg_keep h4 (eqlo ioR (by decide))
  have h5' : readBuffer u 80 S_BYTES = sig := (raw_keep (eqlo rawR (by decide))).trans h5
  have h7' : ∀ a : Word, 2856 ≤ a.toNat → a.toNat < RO_R0 → u.getMem a = 0 := fun a h h' => (hlo a h').trans (h7 a h h')
  have hctr0 : ∀ l < 4, u.getMem (BitVec.ofNat 64 (0x1070 + 8 * l)) = 0#64 := fun l hl =>
    h7' _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold RO_R0; omega)
  obtain ⟨t, k, c, hk, hc, hst, g4⟩ := UN u sig hu1 fu.x3 fu.x4 fu.ro h5' hctr0 (fu.ok (by decide)) fu.hi
  refine Sim.steps hst 47243 hk hc (n := 197373) (K := 193572) ?_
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
