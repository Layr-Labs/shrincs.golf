import ShrincsGolfCandidate.Match.Machine.Dig
import ShrincsGolfCandidate.Match.Machine.Slot
import ShrincsGolfCandidate.Match.Machine.Hash

/-!
# `bgs_verify`: tools

`Sim` is `SimRun` in the verify image with one number for steps and for cycles besides the hash calls. `Env` holds what the routine reads and never
writes; `Fr` is what stays true all the way; `Lv` adds what stays true within one round.
-/

namespace ShrincsGolfCandidate.S2769.Machine.FtsVerP

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

/-! ### Simulation with one bound -/

def Sim (s : MachineState) {α : Type} (ideal : OracleComp HashSpec α) (K B : Nat) (Q : MachineState → α → Prop) : Prop :=
  SimRun verifyImage s ideal K (fun t r c => Q t r ∧ Cost c K B)

theorem Sim.mono {s : MachineState} {α : Type} {i : OracleComp HashSpec α} {K B K' B' : Nat} {Q Q' : MachineState → α → Prop}
    (h : Sim s i K B Q) (hK : K ≤ K') (hB : B ≤ B') (hQ : ∀ t a, Q t a → Q' t a) : Sim s i K' B' Q' :=
  SimRun.conseq h hK fun t a c ⟨hq, h1, h2⟩ _ => ⟨hQ t a hq, by omega, h2.trans hB⟩

theorem Sim.pure {s : MachineState} {α : Type} {a : α} {Q : MachineState → α → Prop} (h : Q s a) : Sim s (pure a) 0 0 Q :=
  (SimRun.of_steps_val a (Steps.refl s)).conseq le_rfl fun t b c ⟨ht, hb, hc⟩ _ => by subst ht hb hc; exact ⟨h, by simp [Cost]⟩

theorem Sim.steps {s t : MachineState} {k cyc : Nat} {α : Type} {i : OracleComp HashSpec α} {K B : Nat} {Q : MachineState → α → Prop}
    (hs : Steps verifyImage s k cyc t) (K1 : Nat) (h1 : k ≤ K1) (h2 : cyc ≤ K1) (h : Sim t i K B Q) : Sim s i (K1 + K) B Q :=
  (SimRun.steps_then hs h).conseq (by omega) fun u a c ⟨c', ⟨hq, h3, h4⟩, _, hc⟩ _ => by
    subst hc; exact ⟨hq, by simp only [Cost, ExecCost.add, Nat.zero_add]; constructor <;> omega⟩

theorem Sim.bind {s : MachineState} {α β : Type} {i : OracleComp HashSpec α} {j : α → OracleComp HashSpec β} {K B K' B' : Nat}
    {P : MachineState → α → Prop} {Q : MachineState → β → Prop}
    (h : Sim s i K B P) (h' : ∀ t a, P t a → Sim t (j a) K' B' Q) : Sim s (i >>= j) (K + K') (B + B') Q :=
  SimRun.bind_flat h fun t a c ⟨hp, h1, h2⟩ _ => (h' t a hp).conseq le_rfl fun u b c' ⟨hq, h3, h4⟩ _ =>
    ⟨hq, by simp only [Cost, ExecCost.add, Nat.mul_add] at *; constructor <;> omega⟩

/-! ### Blocks of the routine -/

set_option maxRecDepth 20000 in
theorem codeAt_VF_unrank_cw : CodeAt verifyImage VF_PC_unrank_cw Dig.CODE_unrank_cwI := by
  have h := CodeAt.sub codeAt_VF_bgs_verify 14 24 (by decide)
  rw [show VF_PC_bgs_verify + BitVec.ofNat 64 (4 * 14) = VF_PC_unrank_cw by decide,
    show (CODE_bgs_verify.drop 14).take 24 = Dig.CODE_unrank_cwI by decide +kernel] at h
  exact h

theorem blk (off n : Nat) {pc : Word} {cfg : Config} {fuel : Nat} {r : Result}
    (h : symRun cfg ((CODE_bgs_verify.drop off).take n) pc fuel = some r) (hp : pc = VF_PC_bgs_verify + BitVec.ofNat 64 (4 * off))
    (hl : off + n ≤ CODE_bgs_verify.length)
    (s : MachineState) (hpc : s.pc = pc) (ho : r.obligs s) : Steps verifyImage s r.steps r.cycles (r.toState s) :=
  symRun_sound h (by rw [hp]; exact CodeAt.sub codeAt_VF_bgs_verify off n hl) s hpc ho

theorem resRegs {clob : List Reg} {r : Result} (h : regFilePreserved clob r.st.regs = true) (s : MachineState) : RegsPreserved clob s (r.toState s) :=
  SymState.regsPreserved h s _
theorem resMem {r : Result} (h : r.st.mem = []) (s : MachineState) (a : Word) : (r.toState s).getMem a = s.getMem a := SymState.memEq_of_nil h s _ a

theorem valid8 {a : Nat} (h8 : a % 8 = 0) (hhi : a + 8 ≤ MEMORY_BYTES) : accessValid (BitVec.ofNat 64 a) 8 = true := accessValid_of_align8 h8 hhi

/-! ### What stays true -/

structure Env (gd : GoodDigest) (p : ParsedSig) where
  s0 : MachineState
  sp : Word
  ra : Word
  hgp : s0.getReg .x3 = 0x1000#64
  htp : s0.getReg .x4 = 0x1000000#64
  ro : RodataAt s0
  sig : SigInMem s0 p
  dg : DigMem s0 gd
  sl : SlotsInMem s0 gd.pos p
  hd : ∀ j, p.hi j < 135
  non : p.non 4 < 512
  al : sp.toNat % 8 = 0
  lo : 0x200000 ≤ sp.toNat
  hi : sp.toNat + 144 ≤ RO_R0

variable {gd : GoodDigest} {p : ParsedSig}

def Env.rg (e : Env gd p) : List (Nat × Nat) := [(0x1000, 0x1060), (0x1240, 0x1260), (e.sp.toNat, e.sp.toNat + 144)]

structure Fr (e : Env gd p) (s : MachineState) : Prop where
  x2 : s.getReg .x2 = e.sp
  x8 : s.getReg .x8 = BitVec.ofNat 64 gd.pos.nat
  mem : MemEqOutside e.rg e.s0 s
  ra : s.getMem e.sp = e.ra
  gp : RegsPreserved (.x2 :: allClob) e.s0 s

/-- The stack slot at offset `k`. -/
theorem Env.slot (e : Env gd p) {k : Nat} (hk : k < 144) : (e.sp + BitVec.ofNat 64 k).toNat = e.sp.toNat + k := by
  have := e.hi
  rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by unfold RO_R0 at this; omega)]

theorem Env.slotOk (e : Env gd p) {k : Nat} (hk : k + 8 ≤ 144) (h8 : k % 8 = 0) : accessValid (e.sp + BitVec.ofNat 64 k) 8 = true := by
  have h1 := e.hi; have h2 := e.al
  exact accessValid_of_nat _ 8 (by rw [e.slot (by omega)]; unfold RO_R0 MEMORY_BYTES at *; omega) (by rw [e.slot (by omega)]; omega)

theorem Fr.get {e : Env gd p} {s : MachineState} (h : Fr e s) (a : Nat)
    (ha : (0x1060 ≤ a ∧ a < 0x1240) ∨ (0x1260 ≤ a ∧ a < 0x200000) ∨ (RO_R0 ≤ a ∧ a < 2 ^ 64)) :
    s.getMem (BitVec.ofNat 64 a) = e.s0.getMem (BitVec.ofNat 64 a) := by
  have h1 := e.lo; have h2 := e.hi
  refine h.mem _ fun rng hr => ?_
  rw [bv_ofNat_toNat_of_lt (by omega)]
  simp only [Env.rg, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> simp only <;> unfold RO_R0 at * <;> omega

/-- Memory changes of the called routines. -/
def callRg : List (Nat × Nat) := [(0x1000, 0x1060), (0x1240, 0x1260)]

theorem callRg_slot (e : Env gd p) {k : Nat} (hk : k < 144) :
    ∀ rng ∈ callRg, (e.sp + BitVec.ofNat 64 k).toNat < rng.1 ∨ rng.2 ≤ (e.sp + BitVec.ofNat 64 k).toNat := by
  have h1 := e.lo
  intro rng hr
  rw [e.slot hk]
  simp only [callRg, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> simp only <;> omega

theorem hash_callRg {s t : MachineState} (h : MemEqOutside hashBufRange s t) : MemEqOutside callRg s t :=
  h.mono fun a ha rng hr => ha rng (by simp only [hashBufRange, List.mem_singleton] at hr; subst hr; simp [callRg])
theorem digs_callRg {s t : MachineState} (h : MemEqOutside [(0x1240, 0x1260)] s t) : MemEqOutside callRg s t :=
  h.mono fun a ha rng hr => ha rng (by simp only [List.mem_singleton] at hr; subst hr; simp [callRg])
theorem memAll {rg : List (Nat × Nat)} {s t : MachineState} (h : ∀ a, t.getMem a = s.getMem a) : MemEqOutside rg s t := fun a _ => h a

theorem Fr.step {e : Env gd p} {s t : MachineState} (h : Fr e s) {c : List Reg} (hr : RegsPreserved c s t) (hm : MemEqOutside callRg s t)
    (hc : ∀ r ∈ [Reg.x2, .x8], r ∉ c) (hg : ∀ r ∈ c, r ∈ Reg.x2 :: allClob := by decide) : Fr e t where
  gp := h.gp.trans hr (fun _ h => h) hg
  x2 := (hr _ (hc _ (by simp))).trans h.x2
  x8 := (hr _ (hc _ (by simp))).trans h.x8
  mem := h.mem.trans (hm.mono fun a ha rng hr => ha rng (by
    simp only [callRg, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> simp [Env.rg]))
  ra := by
    have := hm (e.sp + BitVec.ofNat 64 0) (callRg_slot e (by omega))
    rw [BitVec.add_zero] at this; exact this.trans h.ra

structure Lv (e : Env gd p) (r : Nat) (s : MachineState) : Prop extends Fr e s where
  x9 : s.getReg .x9 = BitVec.ofNat 64 r
  x24 : s.getReg .x24 = BitVec.ofNat 64 (bgsWord1 gd.pos.nat 0 (gd.owner r))
  x21 : s.getReg .x21 = BitVec.ofNat 64 (roundL r)
  rnd : s.getMem (e.sp + 104#64) = BitVec.ofNat 64 (RO_RND + 8 * r)
  digs : FDigs s r (gd.ch.digits r)

theorem caps_le (r : Nat) : (S2795.caps r).length ≤ 4 := by unfold S2795.caps; split_ifs <;> decide

theorem Lv.step {e : Env gd p} {r : Nat} {s t : MachineState} (h : Lv e r s) {c : List Reg} (hr : RegsPreserved c s t)
    (hm : MemEqOutside hashBufRange s t) (hc : ∀ r ∈ [Reg.x2, .x8, .x9, .x24, .x21], r ∉ c)
    (hg : ∀ r ∈ c, r ∈ Reg.x2 :: allClob := by decide) : Lv e r t where
  toFr := h.toFr.step hr (hash_callRg hm) (fun r hr => hc r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto)) hg
  x9 := (hr _ (hc _ (by simp))).trans h.x9
  x24 := (hr _ (hc _ (by simp))).trans h.x24
  x21 := (hr _ (hc _ (by simp))).trans h.x21
  rnd := (hash_callRg hm _ (callRg_slot e (k := 104) (by omega))).trans h.rnd
  digs := fun d hd => by
    have := caps_le r
    refine (hm _ fun rng hr => ?_).trans (h.digs d hd)
    simp only [hashBufRange, List.mem_singleton] at hr; subst hr
    right; rw [BitVec.ofNat_add_ofNat, bv_ofNat_toNat_of_lt (by omega)]; omega

/-! ### Constants, addresses and bounds -/

theorem rnd_cap : ∀ r < 15, ∀ d < roundL r, (extractByte (roWords.getD (89 + r) 0) d).zeroExtend 64 = BitVec.ofNat 64 (CodeW.cap r d) := by decide +kernel
theorem rnd_lvl : ∀ r < 14, (extractByte (roWords.getD (89 + r) 0) 4).zeroExtend 64 = BitVec.ofNat 64 (roundL r) := by decide +kernel
theorem rnd_off : ∀ r < 15, (extractByte (roWords.getD (89 + r) 0) 7).zeroExtend 64 = BitVec.ofNat 64 (1 + ftsEdgeOff r) := by decide +kernel

theorem Fr.rndW {e : Env gd p} {s : MachineState} (h : Fr e s) {r : Nat} (hr : r < 15) :
    s.getMem (BitVec.ofNat 64 (RO_RND + 8 * r)) = roWords.getD (89 + r) 0 := by
  rw [h.get _ (by unfold RO_RND RO_R0; omega), ← e.ro (89 + r) (by omega)]
  congr 2; unfold RO_RND RODATA_LO; omega

theorem roundL_le (r : Nat) : 2 ≤ roundL r ∧ roundL r ≤ 4 := by unfold roundL; split_ifs <;> omega
theorem roundL_caps : ∀ r < 15, roundL r ≤ (S2795.caps r).length := by decide
theorem cap_le : ∀ r < 15, ∀ d < 4, CodeW.cap r d ≤ 19 := by decide
theorem edge_le : ∀ r < 15, ∀ d < roundL r, 1 + ftsEdgeOff r + d < 133 := by decide

theorem owner_lt (gd : GoodDigest) (r : Nat) : gd.owner r < 512 := by
  unfold GoodDigest.owner
  cases r with
  | zero =>
    have h1 : gd.pos.U ≤ 64 := by
      unfold HTPos.U HTPos.uLog HTPos.sh shallow; split_ifs <;> decide
    have h2 : 0 < gd.pos.U := Nat.two_pow_pos _
    exact lt_of_lt_of_le (Nat.mod_lt _ h2) (by omega)
  | succ r => unfold CodeW.owner; split_ifs
              · exact Nat.mod_lt _ (by decide)
              · decide

theorem leaf_lt (gd : GoodDigest) {r : Nat} (hr : r < 15) : gd.ch.leaf r < 2 ^ roundL r := by
  rw [Choice.leaf, dif_pos hr]; exact (gd.ch.lf ⟨r, hr⟩).isLt

theorem digits_mem (gd : GoodDigest) {r : Nat} (hr : r < 15) : gd.ch.digits r ∈ CodeW.words r := by
  rw [Choice.digits, dif_pos hr, CodeW.digitsOf]
  have h : (gd.ch.wd ⟨r, hr⟩).val < (CodeW.words r).length := by rw [CodeW.words_length r hr]; exact (gd.ch.wd ⟨r, hr⟩).isLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; exact List.getElem_mem h

theorem digit_le (gd : GoodDigest) {r d : Nat} (hr : r < 15) (hd : d < (S2795.caps r).length) : (gd.ch.digits r).getD d 0 ≤ CodeW.cap r d := by
  obtain ⟨h1, _, h3⟩ := CodeW.words_spec r hr _ (digits_mem gd hr)
  rw [CodeW.caps_length_s2795] at h1
  exact h3 d (by omega)

theorem word1 (pos ow : Nat) (hpos : pos < 2 ^ 40) (how : ow < 2 ^ 16) :
    BitVec.ofNat 64 pos ||| (BitVec.ofNat 64 ow <<< 48) = BitVec.ofNat 64 (bgsWord1 pos 0 ow) := by
  rw [bv_or_shift_eq_add (k := 48) (by omega) (by decide) (by omega)]
  unfold bgsWord1
  rw [Nat.mod_eq_of_lt hpos, Nat.mod_eq_of_lt how]; simp

/-- Headers as the code builds them. -/
theorem hdrGuard (r idx d : Nat) (hr : r < 16) (hi : idx < 4096) (hd : d < 32) :
    ((768#64 ||| (BitVec.ofNat 64 r <<< 12)) ||| (BitVec.ofNat 64 idx <<< 16)) ||| (BitVec.ofNat 64 d <<< 28) = packHdr0 0 KIND_BGS_GUARD r idx d 0 0 := by
  have h := packHdr0_or_fields 0 KIND_BGS_GUARD r idx d 0 (by decide) (by decide) hr hi hd (by decide)
  simpa [KIND_BGS_GUARD, show (3#64 <<< 8 : Word) = 768#64 from rfl] using h
theorem hdrGuard' (r idx d : Nat) (hr : r < 16) (hi : idx < 4096) (hd : d < 32) :
    (((BitVec.ofNat 64 r <<< 12) ||| 768#64) ||| (BitVec.ofNat 64 idx <<< 16)) ||| (BitVec.ofNat 64 d <<< 28) = packHdr0 0 KIND_BGS_GUARD r idx d 0 0 := by
  rw [BitVec.or_comm (BitVec.ofNat 64 r <<< 12) 768#64]; exact hdrGuard r idx d hr hi hd
theorem hdrNode (r idx d : Nat) (hr : r < 16) (hi : idx < 4096) (hd : d < 32) :
    (((BitVec.ofNat 64 r <<< 12) ||| 1280#64) ||| (BitVec.ofNat 64 idx <<< 16)) ||| (BitVec.ofNat 64 d <<< 28) = packHdr0 0 KIND_BGS_NODE r idx d 0 0 := by
  rw [BitVec.or_comm (BitVec.ofNat 64 r <<< 12) 1280#64]
  have h := packHdr0_or_fields 0 KIND_BGS_NODE r idx d 0 (by decide) (by decide) hr hi hd (by decide)
  simpa [KIND_BGS_NODE, show (5#64 <<< 8 : Word) = 1280#64 from rfl] using h
theorem hdrLeaf (r lf : Nat) (hr : r < 16) (hi : lf < 4096) :
    ((BitVec.ofNat 64 r <<< 12) ||| 1024#64) ||| (BitVec.ofNat 64 lf <<< 16) = packHdr0 0 KIND_BGS_LEAF r lf 0 0 0 := by
  rw [BitVec.or_comm (BitVec.ofNat 64 r <<< 12) 1024#64]
  have h := packHdr0_or_fields 0 KIND_BGS_LEAF r lf 0 0 (by decide) (by decide) hr hi (by decide) (by decide)
  simpa [KIND_BGS_LEAF, show (4#64 <<< 8 : Word) = 1024#64 from rfl] using h
theorem hdrMerkle (idx k : Nat) (hi : idx < 4096) (hk : k < 32) :
    ((BitVec.ofNat 64 idx <<< 16) ||| 1536#64) ||| (BitVec.ofNat 64 k <<< 28) = packHdr0 0 KIND_BGS_MERKLE 0 idx k 0 0 := by
  rw [BitVec.or_comm (BitVec.ofNat 64 idx <<< 16) 1536#64]
  have h := packHdr0_or_fields 0 KIND_BGS_MERKLE 0 idx k 0 (by decide) (by decide) (by decide) hi hk (by decide)
  simpa [KIND_BGS_MERKLE, show (6#64 <<< 8 : Word) = 1536#64 from rfl] using h
theorem hdrLast (lf : Nat) (hi : lf < 4096) : 536929024#64 ||| (BitVec.ofNat 64 lf <<< 16) = packHdr0 0 KIND_BGS_GUARD 14 lf 2 0 0 := by
  rw [← hdrGuard 14 lf 2 (by decide) hi (by decide), BitVec.or_assoc (768#64 ||| _), BitVec.or_comm (BitVec.ofNat 64 lf <<< 16), ← BitVec.or_assoc]
  rfl

/-- `andi x, 1` as a test of the parity. -/
theorem and1 (n : Nat) (hn : n < 2 ^ 64) : BitVec.ofNat 64 n &&& 1#64 = BitVec.ofNat 64 (n % 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt hn, show (1#64 : Word).toNat = 1 from rfl, Nat.and_one_is_mod, bv_ofNat_toNat_of_lt (by omega)]
theorem xor1 (n : Nat) (hn : n < 2 ^ 64) : BitVec.ofNat 64 n ^^^ 1#64 = BitVec.ofNat 64 (n ^^^ 1) := by
  apply BitVec.eq_of_toNat_eq
  have h : n ^^^ 1 < 2 ^ 64 := Nat.xor_lt_two_pow hn (by decide)
  rw [BitVec.toNat_xor, bv_ofNat_toNat_of_lt hn, show (1#64 : Word).toNat = 1 from rfl, bv_ofNat_toNat_of_lt h]
theorem shr1 (n : Nat) (hn : n < 2 ^ 64) : BitVec.ofNat 64 n >>> 1 = BitVec.ofNat 64 (n / 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt hn, Nat.shiftRight_eq_div_pow, bv_ofNat_toNat_of_lt (by omega)]

/-! ### The called routines -/

theorem chainCall (s : MachineState) (hpc : s.pc = VF_PC_run_chain) (hgp : s.getReg .x3 = 0x1000#64) (pos r ow d idx start steps : Nat) (nd : Node) (hb : start + steps < 128)
    (hn : NodeRegs s .x10 .x11 .x12 nd) (h3 : s.getReg .x13 = packHdr0 0 KIND_BGS_GUARD r idx d 0 0)
    (h4 : s.getReg .x14 = BitVec.ofNat 64 (bgsWord1 pos 0 ow)) (h5 : s.getReg .x15 = BitVec.ofNat 64 start)
    (h6 : s.getReg .x16 = BitVec.ofNat 64 steps) (h7 : s.getReg .x17 = if decide (r = 14 ∧ d = 2) then 1#64 else 0#64) :
    Sim s (ftsChainM pos r ow d idx start steps nd) (26 + 23 * steps) steps (fun t res =>
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ NodeRegs t .x10 .x11 .x12 res ∧ RegsPreserved runChainClob s t ∧ MemEqOutside hashBufRange s t) := by
  have h := runChain_specV codeAt_VF_run_chain s hpc hgp KIND_BGS_GUARD r idx d (bgsWord1 pos 0 ow) start steps _ nd hb hn.1 hn.2.1 hn.2.2 h3 h4 h5 h6 h7
  rw [chainIdeal_eq_ftsChainM] at h
  refine h.conseq (by omega) ?_
  rintro t a c ⟨h1, h2, h3, h4, h5, h6, _, h8, h9, _⟩ _
  refine ⟨⟨h1, ⟨h2, h3, h4⟩, h5, h6⟩, ?_, by omega⟩
  rw [h9, Nat.add_mul] at *; omega

theorem mergeCall (s : MachineState) (hpc : s.pc = VF_PC_hash_merge_m) (hgp : s.getReg .x3 = 0x1000#64) (kind layer word1 idx1 idx2 step : Nat) (l r : Node)
    (h0 : s.getReg .x10 = packHdr0 0 kind layer idx1 idx2 step 0) (h1 : s.getReg .x11 = BitVec.ofNat 64 word1)
    (hl : NodeRegs s .x12 .x13 .x14 l) (hr : NodeRegs s .x15 .x16 .x17 r) :
    Sim s (hQuery (wireCircuit 1 le_rfl kind layer word1 idx1 idx2 step [l, r])) 20 1 (fun t ans =>
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ (t.getMem ADDR_HOUT = ans.extractLsb' 0 64 ∧ t.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 ∧
        t.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64) ∧ RegsPreserved hashMergeMClob s t ∧ MemEqOutside hashBufRange s t) := by
  refine (hashMergeN_specV codeAt_VF_hash_merge_m s hpc hgp kind layer word1 idx1 idx2 step l r h0 h1 hl.1 hl.2.1 hl.2.2 hr.1 hr.2.1 hr.2.2).conseq (by decide) ?_
  rintro t a c ⟨h1, h2, h3, h4, _, h6, h7, rfl⟩ _
  exact ⟨⟨h1, ⟨h2, h3, h4⟩, h6, h7⟩, by simp only [Cost]; constructor <;> omega⟩

/-! ### `vf_lr_ord` and `vf_mv18` helpers -/

private def lrOrd0 : List (BitVec 32) := CODE_vf_lr_ord.take 2
private def lrOrd1 : List (BitVec 32) := (CODE_vf_lr_ord.drop 2).take 10
private def lrOrd2 : List (BitVec 32) := (CODE_vf_lr_ord.drop 11).take 1

shrincs_block lrOrd0Sym := symRun {} lrOrd0 VF_PC_vf_lr_ord 8
shrincs_block lrOrd1Sym := symRun {} lrOrd1 (VF_PC_vf_lr_ord + 8#64) 16
shrincs_block lrOrd2Sym := symRun {} lrOrd2 (VF_PC_vf_lr_ord + 44#64) 8
shrincs_block mv18Sym   := symRun {} CODE_vf_mv18 VF_PC_vf_mv18 8

theorem vf_lr_ord_spec (s : MachineState) (hpc : s.pc = VF_PC_vf_lr_ord) (idx : Nat) (hi : idx < 2 ^ 64) (a b : Node)
    (h5 : s.getReg .x5 = BitVec.ofNat 64 idx) (ha : NodeRegs s .x12 .x13 .x14 a) (hb : NodeRegs s .x15 .x16 .x17 b) :
    ∃ t n, n ≤ 12 ∧ Steps verifyImage s n n t ∧ t.pc = s.getReg .x29 &&& ~~~1#64 ∧
      NodeRegs t .x12 .x13 .x14 (order idx a b).1 ∧ NodeRegs t .x15 .x16 .x17 (order idx a b).2 ∧
      RegsPreserved [.x5, .x12, .x13, .x14, .x15, .x16, .x17] s t ∧ ∀ x, t.getMem x = s.getMem x := by
  have h1 := symRun_sound lrOrd0Sym (by simpa [lrOrd0] using CodeAt.sub codeAt_VF_vf_lr_ord 0 2 (by decide)) s hpc
    (by simp [Result.obligs, lrOrd0Sym.res, Oblig.all])
  set u := lrOrd0Sym.res.toState s with hu
  have hr1 : RegsPreserved [.x5, .x12, .x13, .x14, .x15, .x16, .x17] s u := SymState.regsPreserved (by decide) s _
  have hm1 : ∀ x, u.getMem x = s.getMem x := SymState.memEq_of_nil rfl s _
  have h29 : u.getReg .x29 = s.getReg .x29 := hr1 .x29 (by decide)
  have hu12 : u.getReg .x12 = nodeLo0 a := ha.1
  have hu13 : u.getReg .x13 = nodeLo1 a := ha.2.1
  have hu14 : u.getReg .x14 = BitVec.ofNat 64 (nodeHiBit a) := ha.2.2
  have hu15 : u.getReg .x15 = nodeLo0 b := hb.1
  have hu16 : u.getReg .x16 = nodeLo1 b := hb.2.1
  have hu17 : u.getReg .x17 = BitVec.ofNat 64 (nodeHiBit b) := hb.2.2
  rcases Nat.mod_two_eq_zero_or_one idx with h0 | h1p
  · have hupc : u.pc = VF_PC_vf_lr_ord + 44#64 := by
      simp only [hu, Result.toState_pc, lrOrd0Sym.res, E.eval, BinOp.eval, CmpOp.eval, h5, and1 idx hi, h0]; rfl
    have h2 := symRun_sound lrOrd2Sym (by simpa [lrOrd2] using CodeAt.sub codeAt_VF_vf_lr_ord 11 1 (by decide)) u hupc
      (by simp [Result.obligs, lrOrd2Sym.res, Oblig.all])
    refine ⟨lrOrd2Sym.res.toState u, 3, by decide, h1.trans h2, ?_, ?_, ?_,
      hr1.trans (SymState.regsPreserved (by decide) u _) (fun _ h => h) (fun _ h => h),
      fun x => (SymState.memEq_of_nil rfl u _ x).trans (hm1 x)⟩
    · simp only [Result.toState_pc, lrOrd2Sym.res, E.eval, BinOp.eval, h29]; rfl
    · simp only [order, if_pos h0]; exact ⟨hu12, hu13, hu14⟩
    · simp only [order, if_pos h0]; exact ⟨hu15, hu16, hu17⟩
  · have hupc : u.pc = VF_PC_vf_lr_ord + 8#64 := by
      simp only [hu, Result.toState_pc, lrOrd0Sym.res, E.eval, BinOp.eval, CmpOp.eval, h5, and1 idx hi, h1p]; rfl
    have h2 := symRun_sound lrOrd1Sym (by simpa [lrOrd1] using CodeAt.sub codeAt_VF_vf_lr_ord 2 10 (by decide)) u hupc
      (by simp [Result.obligs, lrOrd1Sym.res, Oblig.all])
    refine ⟨lrOrd1Sym.res.toState u, 12, le_rfl, h1.trans h2, ?_, ?_, ?_,
      hr1.trans (SymState.regsPreserved (by decide) u _) (fun _ h => h) (fun _ h => h),
      fun x => (SymState.memEq_of_nil rfl u _ x).trans (hm1 x)⟩
    · simp only [Result.toState_pc, lrOrd1Sym.res, E.eval, BinOp.eval, h29]; rfl
    · simp only [order, if_neg (show ¬ idx % 2 = 0 by omega)]
      exact ⟨hu15, hu16, hu17⟩
    · simp only [order, if_neg (show ¬ idx % 2 = 0 by omega)]
      exact ⟨hu12, hu13, hu14⟩

theorem vf_mv18_spec (s : MachineState) (hpc : s.pc = VF_PC_vf_mv18) (nd : Node) (hnd : NodeRegs s .x10 .x11 .x12 nd) :
    ∃ t, Steps verifyImage s 4 4 t ∧ t.pc = s.getReg .x29 &&& ~~~1#64 ∧
      NodeRegs t .x18 .x19 .x20 nd ∧ RegsPreserved [.x18, .x19, .x20] s t ∧ ∀ x, t.getMem x = s.getMem x := by
  have h1 := symRun_sound mv18Sym codeAt_VF_vf_mv18 s hpc (by simp [Result.obligs, mv18Sym.res, Oblig.all])
  refine ⟨mv18Sym.res.toState s, h1, ?_, ⟨hnd.1, hnd.2.1, hnd.2.2⟩, SymState.regsPreserved (by decide) s _, SymState.memEq_of_nil rfl s _⟩
  simp only [Result.toState_pc, mv18Sym.res, E.eval, BinOp.eval]; rfl

/-! ### `vf_bgs_ch` and `vf_sib_ord` / `vf_sib_ht` helpers (14w with top-slot check) -/

shrincs_block bgsChSym    := symRun {} CODE_vf_bgs_ch VF_PC_vf_bgs_ch 16
private def sibHtPre : List (BitVec 32) := CODE_vf_sib_ord.take 4
private def sibHtChk : List (BitVec 32) := (CODE_vf_sib_ord.drop 4).take 3
private def sibOrdBody : List (BitVec 32) := (CODE_vf_sib_ord.drop 7).take 7
private def sibOrdDone : List (BitVec 32) := (CODE_vf_sib_ord.drop 12).take 2
shrincs_block sibHtPreSym  := symRun {} sibHtPre VF_PC_vf_sib_ord 8
shrincs_block sibHtChkSym  := symRun {} sibHtChk (VF_PC_vf_sib_ord + 16#64) 8
shrincs_block sibOrdSym    := symRun {} sibOrdBody (VF_PC_vf_sib_ord + 28#64) 16
shrincs_block sibDoneSym   := symRun {} sibOrdDone (VF_PC_vf_sib_ord + 48#64) 8

theorem vf_bgs_ch_spec (s : MachineState) (hpc : s.pc = VF_PC_vf_bgs_ch) (hgp : s.getReg .x3 = 0x1000#64)
    (pos r ow d idx start steps : Nat) (hr : r < 16) (hi : idx < 4096) (hd : d < 32) (hnd14 : ¬(r = 14 ∧ d = 2))
    (nd : Node) (hb : start + steps < 128)
    (hn : NodeRegs s .x10 .x11 .x12 nd) (h9 : s.getReg .x9 = BitVec.ofNat 64 r) (h7 : s.getReg .x7 = BitVec.ofNat 64 idx)
    (h26 : s.getReg .x26 = BitVec.ofNat 64 d) (h24 : s.getReg .x24 = BitVec.ofNat 64 (bgsWord1 pos 0 ow))
    (h5 : s.getReg .x15 = BitVec.ofNat 64 start) (h6 : s.getReg .x16 = BitVec.ofNat 64 steps) :
    Sim s (ftsChainM pos r ow d idx start steps nd) (35 + 23 * steps) steps (fun t res =>
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ NodeRegs t .x10 .x11 .x12 res ∧ RegsPreserved runChainClob s t ∧ MemEqOutside hashBufRange s t) := by
  have st1 := symRun_sound bgsChSym codeAt_VF_vf_bgs_ch s hpc (by simp [Result.obligs, bgsChSym.res, Oblig.all])
  set u := bgsChSym.res.toState s with hu
  have ru : RegsPreserved [.x5, .x13, .x14, .x17] s u := SymState.regsPreserved (by decide) s _
  have mu : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have u13 : u.getReg .x13 = packHdr0 0 KIND_BGS_GUARD r idx d 0 0 := by
    simp only [hu, Result.toState_getReg, bgsChSym.res, RegFile.get, E.eval, BinOp.eval, h9, h7, h26]
    exact hdrGuard' r idx d hr hi hd
  have u17 : u.getReg .x17 = if decide (r = 14 ∧ d = 2) then 1#64 else 0#64 := by
    rw [if_neg (by simpa using hnd14)]; rfl
  have hc := chainCall u rfl ((ru .x3 (by decide)).trans hgp) pos r ow d idx start steps nd hb
    ⟨(ru .x10 (by decide)).trans hn.1, (ru .x11 (by decide)).trans hn.2.1, (ru .x12 (by decide)).trans hn.2.2⟩
    u13 h24 ((ru .x15 (by decide)).trans h5) ((ru .x16 (by decide)).trans h6) u17
  refine (Sim.steps st1 9 le_rfl le_rfl hc).mono (by omega) le_rfl ?_
  rintro t res ⟨tpc, tn, tr, tm⟩
  exact ⟨by rw [tpc, ru .x1 (by decide)], tn, ru.trans tr (by decide) (fun _ h => h), fun a ha => (tm a ha).trans (mu a)⟩

theorem vf_sib_ord_spec (s : MachineState) (hpc : s.pc = VF_PC_vf_sib_ord + 28#64) (idx : Nat) (hi : idx < 2 ^ 64)
    (addr : Word) (a b : Node)
    (h5 : s.getReg .x5 = addr) (h28 : s.getReg .x28 = BitVec.ofNat 64 idx) (ha : NodeRegs s .x12 .x13 .x14 a)
    (hacc0 : accessValid addr 8 = true) (hacc8 : accessValid (addr + 8#64) 8 = true) (hacc24 : accessValid (addr + 24#64) 8 = true)
    (hb0 : s.getMem addr ||| (s.getMem (addr + 24#64) &&& nodeLo0 a) = nodeLo0 b)
    (hb1 : s.getMem (addr + 8#64) = nodeLo1 b) (hb2 : nodeHiBit b = 0) :
    ∃ t n, n ≤ 19 ∧ Steps verifyImage s n n t ∧ t.pc = s.getReg .x29 &&& ~~~1#64 ∧
      NodeRegs t .x12 .x13 .x14 (order idx a b).1 ∧ NodeRegs t .x15 .x16 .x17 (order idx a b).2 ∧
      RegsPreserved [.x5, .x7, .x12, .x13, .x14, .x15, .x16, .x17] s t ∧ ∀ x, t.getMem x = s.getMem x := by
  have st1 := symRun_sound sibOrdSym (CodeAt.sub codeAt_VF_vf_sib_ord 7 7 (by decide)) s hpc (by
    simp only [Result.obligs, sibOrdSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h5, BitVec.add_zero]
    exact ⟨hacc8, hacc24, hacc0⟩)
  set u := sibOrdSym.res.toState s with hu
  have ru : RegsPreserved [.x5, .x7, .x15, .x16, .x17] s u := SymState.regsPreserved (by decide) s _
  have mu : ∀ x, u.getMem x = s.getMem x := SymState.memEq_of_nil rfl s _
  have u5 : u.getReg .x5 = BitVec.ofNat 64 idx := h28
  have ua : NodeRegs u .x12 .x13 .x14 a := ⟨(ru .x12 (by decide)).trans ha.1, (ru .x13 (by decide)).trans ha.2.1, (ru .x14 (by decide)).trans ha.2.2⟩
  have ub : NodeRegs u .x15 .x16 .x17 b := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [hu, Result.toState_getReg, sibOrdSym.res, RegFile.get, E.eval, BinOp.eval, h5, ha.1]
      exact hb0
    · simp only [hu, Result.toState_getReg, sibOrdSym.res, RegFile.get, E.eval, h5]
      exact hb1
    · change 0#64 = BitVec.ofNat 64 (nodeHiBit b); rw [hb2]
  obtain ⟨t, n, hn, st2, tpc, t12, t15, rt, mt⟩ := vf_lr_ord_spec u rfl idx hi a b u5 ua ub
  refine ⟨t, 7 + n, by omega, st1.trans st2, by rw [tpc, ru .x29 (by decide)], t12, t15,
    ru.trans rt (by decide) (by decide), fun x => (mt x).trans (mu x)⟩

/-- Shared tail from `vf_sib_ord_done` (`VF_PC_vf_sib_ord + 48`): sets `x17 = 0`, `x5 = x28` and runs `vf_lr_ord`. -/
theorem vf_sib_ord_done_spec (s : MachineState) (hpc : s.pc = VF_PC_vf_sib_ord + 48#64) (idx : Nat) (hi : idx < 2 ^ 64)
    (a b : Node) (h28 : s.getReg .x28 = BitVec.ofNat 64 idx) (ha : NodeRegs s .x12 .x13 .x14 a)
    (hb0 : s.getReg .x15 = nodeLo0 b) (hb1 : s.getReg .x16 = nodeLo1 b) (hb2 : nodeHiBit b = 0) :
    ∃ t n, n ≤ 14 ∧ Steps verifyImage s n n t ∧ t.pc = s.getReg .x29 &&& ~~~1#64 ∧
      NodeRegs t .x12 .x13 .x14 (order idx a b).1 ∧ NodeRegs t .x15 .x16 .x17 (order idx a b).2 ∧
      RegsPreserved [.x5, .x12, .x13, .x14, .x15, .x16, .x17] s t ∧ ∀ x, t.getMem x = s.getMem x := by
  have st1 := symRun_sound sibDoneSym (CodeAt.sub codeAt_VF_vf_sib_ord 12 2 (by decide)) s hpc
    (by simp [Result.obligs, sibDoneSym.res, Oblig.all])
  set u := sibDoneSym.res.toState s with hu
  have ru : RegsPreserved [.x5, .x17] s u := SymState.regsPreserved (by decide) s _
  have mu : ∀ x, u.getMem x = s.getMem x := SymState.memEq_of_nil rfl s _
  have u5 : u.getReg .x5 = BitVec.ofNat 64 idx := h28
  have ua : NodeRegs u .x12 .x13 .x14 a := ⟨(ru .x12 (by decide)).trans ha.1, (ru .x13 (by decide)).trans ha.2.1, (ru .x14 (by decide)).trans ha.2.2⟩
  have ub : NodeRegs u .x15 .x16 .x17 b := ⟨(ru .x15 (by decide)).trans hb0, (ru .x16 (by decide)).trans hb1,
    by change 0#64 = BitVec.ofNat 64 (nodeHiBit b); rw [hb2]⟩
  obtain ⟨t, n, hn, st2, tpc, t12, t15, rt, mt⟩ := vf_lr_ord_spec u rfl idx hi a b u5 ua ub
  refine ⟨t, 2 + n, by omega, st1.trans st2, by rw [tpc, ru .x29 (by decide)], t12, t15,
    ru.trans rt (by decide) (by decide), fun x => (mt x).trans (mu x)⟩

/-- Entry of `vf_sib_ord` (`[0..6]`): moves `x20/x21/0 -> x12/x13/x14`, `x25 -> x28`, and branches to `vf_join_top` iff `addr = 0x3520`. -/
theorem vf_sib_ht_pre (s : MachineState) (hpc : s.pc = VF_PC_vf_sib_ord) (idx : Nat) (addr : Word) (a : Node)
    (h5 : s.getReg .x5 = addr) (h25 : s.getReg .x25 = BitVec.ofNat 64 idx)
    (h20 : s.getReg .x20 = nodeLo0 a) (h21 : s.getReg .x21 = nodeLo1 a) (ha2 : nodeHiBit a = 0) :
    ∃ u, Steps verifyImage s 7 7 u ∧
      u.pc = (if addr = 0x3520#64 then VF_PC_vf_join_top else VF_PC_vf_sib_ord + 28#64) ∧
      u.getReg .x5 = addr ∧ u.getReg .x28 = BitVec.ofNat 64 idx ∧ NodeRegs u .x12 .x13 .x14 a ∧
      RegsPreserved [.x6, .x12, .x13, .x14, .x28] s u ∧ ∀ x, u.getMem x = s.getMem x := by
  have st1 := symRun_sound sibHtPreSym (by simpa [sibHtPre] using CodeAt.sub codeAt_VF_vf_sib_ord 0 4 (by decide)) s hpc
    (by simp [Result.obligs, sibHtPreSym.res, Oblig.all])
  set v := sibHtPreSym.res.toState s with hv
  have rv : RegsPreserved [.x12, .x13, .x14, .x28] s v := SymState.regsPreserved (by decide) s _
  have mv : ∀ x, v.getMem x = s.getMem x := SymState.memEq_of_nil rfl s _
  have st2 := symRun_sound sibHtChkSym (by simpa [sibHtChk] using CodeAt.sub codeAt_VF_vf_sib_ord 4 3 (by decide)) v rfl
    (by simp [Result.obligs, sibHtChkSym.res, Oblig.all])
  set u := sibHtChkSym.res.toState v with hu
  have ru : RegsPreserved [.x6] v u := SymState.regsPreserved (by decide) v _
  have mu : ∀ x, u.getMem x = v.getMem x := SymState.memEq_of_nil rfl v _
  have hv5 : v.getReg .x5 = addr := (rv .x5 (by decide)).trans h5
  refine ⟨u, st1.trans st2, ?_, (ru .x5 (by decide)).trans hv5, (ru .x28 (by decide)).trans h25,
    ⟨(ru .x12 (by decide)).trans h20, (ru .x13 (by decide)).trans h21,
      (ru .x14 (by decide)).trans (by change 0#64 = BitVec.ofNat 64 (nodeHiBit a); rw [ha2])⟩,
    rv.trans ru (by decide) (by decide), fun x => (mu x).trans (mv x)⟩
  simp only [hu, Result.toState_pc, sibHtChkSym.res, E.eval, BinOp.eval, CmpOp.eval, hv5]
  change (if (addr == 0x3520#64) = true then VF_PC_vf_join_top else VF_PC_vf_sib_ord + 28#64) = _
  by_cases he : addr = 0x3520#64 <;> simp [he]

theorem vf_sib_ht_spec (s : MachineState) (hpc : s.pc = VF_PC_vf_sib_ord) (idx : Nat) (hi : idx < 2 ^ 64)
    (addr : Word) (hne : addr ≠ 0x3520#64) (a b : Node)
    (h5 : s.getReg .x5 = addr) (h25 : s.getReg .x25 = BitVec.ofNat 64 idx)
    (h20 : s.getReg .x20 = nodeLo0 a) (h21 : s.getReg .x21 = nodeLo1 a) (ha2 : nodeHiBit a = 0)
    (hacc0 : accessValid addr 8 = true) (hacc8 : accessValid (addr + 8#64) 8 = true) (hacc24 : accessValid (addr + 24#64) 8 = true)
    (hb0 : s.getMem addr ||| (s.getMem (addr + 24#64) &&& nodeLo0 a) = nodeLo0 b)
    (hb1 : s.getMem (addr + 8#64) = nodeLo1 b) (hb2 : nodeHiBit b = 0) :
    ∃ t n, n ≤ 26 ∧ Steps verifyImage s n n t ∧ t.pc = s.getReg .x29 &&& ~~~1#64 ∧
      NodeRegs t .x12 .x13 .x14 (order idx a b).1 ∧ NodeRegs t .x15 .x16 .x17 (order idx a b).2 ∧
      RegsPreserved [.x5, .x6, .x7, .x12, .x13, .x14, .x15, .x16, .x17, .x28] s t ∧ ∀ x, t.getMem x = s.getMem x := by
  obtain ⟨u, st1, upc, u5, u28, ua, ru, mu⟩ := vf_sib_ht_pre s hpc idx addr a h5 h25 h20 h21 ha2
  rw [if_neg hne] at upc
  obtain ⟨t, n, hn, st2, tpc, t12, t15, rt, mt⟩ :=
    vf_sib_ord_spec u upc idx hi addr a b u5 u28 ua hacc0 hacc8 hacc24
      (by rw [mu, mu]; exact hb0) (by rw [mu]; exact hb1) hb2
  refine ⟨t, 7 + n, by omega, st1.trans st2, by rw [tpc, ru .x29 (by decide)], t12, t15,
    ru.trans rt (by decide) (by decide), fun x => (mt x).trans (mu x)⟩

/-- `hashMergeN_spec` for `verifyImage`, additionally recording `t.getMem 0x1038#64 = 0#64`. -/
theorem hashMergeN_z56 (s : MachineState) (hpc : s.pc = VF_PC_hash_merge_m) (hgp : s.getReg .x3 = 0x1000#64)
    (kind layer word1 idx1 idx2 step : Nat) (l r : Node)
    (ha0 : s.getReg .x10 = packHdr0 0 kind layer idx1 idx2 step 0)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 word1)
    (ha2 : s.getReg .x12 = nodeLo0 l) (ha3 : s.getReg .x13 = nodeLo1 l) (ha4 : s.getReg .x14 = BitVec.ofNat 64 (nodeHiBit l))
    (ha5 : s.getReg .x15 = nodeLo0 r) (ha6 : s.getReg .x16 = nodeLo1 r) (ha7 : s.getReg .x17 = BitVec.ofNat 64 (nodeHiBit r)) :
    let q := wireCircuit 1 le_rfl kind layer word1 idx1 idx2 step [l, r]
    SimRun verifyImage s (hQuery q) 18
      (fun t ans c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getMem ADDR_HOUT = ans.extractLsb' 0 64 ∧
        t.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 ∧
        t.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64 ∧
        t.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64 ∧
        t.getMem 0x1038#64 = 0#64 ∧
        RegsPreserved hashMergeMClob s t ∧
        MemEqOutside hashBufRange s t ∧
        c = ⟨18, 17 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩) := by
  intro q
  refine (hashMergeN_specV_full codeAt_VF_hash_merge_m s hpc hgp kind layer word1 idx1 idx2 step l r
    ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7).conseq le_rfl ?_
  rintro t ans c ⟨h1, _, _, _, _, hbuf, _, h2, h3, h4, h5, h6, h7, h8⟩ _
  have hz : t.getMem 0x1038#64 = 0#64 := by
    simpa [ADDR_HBUF, packet, nodesPayloadWord] using hbuf 7 (by decide)
  exact ⟨h1, h2, h3, h4, h5, hz, h6, h7, h8⟩

end ShrincsGolfCandidate.S2769.Machine.FtsVerP
