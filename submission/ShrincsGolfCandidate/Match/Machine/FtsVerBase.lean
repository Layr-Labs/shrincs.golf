import ShrincsGolfCandidate.Match.Machine.VfDig
import ShrincsGolfCandidate.Match.Machine.Slot
import ShrincsGolfCandidate.Match.Machine.VfHash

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
  have h := CodeAt.sub codeAt_VF_bgs_verify 10 21 (by decide)
  rw [show VF_PC_bgs_verify + BitVec.ofNat 64 (4 * 10) = VF_PC_unrank_cw by decide,
    show (CODE_bgs_verify.drop 10).take 21 = Dig.CODE_unrank_cwI by decide +kernel] at h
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
  hx2 : s0.getReg .x2 = 0x2000#64
  hgp : s0.getReg .x3 = 0x1000#64
  htp : s0.getReg .x4 = 0x1000000#64
  hz48 : s0.getMem 0x1030#64 = 0#64
  hz56 : s0.getMem 0x1038#64 = 0#64
  ro : VfRodataAt s0
  sig : SigInMemV s0 p
  dg : DigMem s0 gd
  sl : SlotsInMem s0 gd.pos p
  hd : ∀ j, p.hi j < 135
  non : p.non 4 < 128

variable {gd : GoodDigest} {p : ParsedSig}

/-- Memory changes of the called routines (`bgs_verify` and `smV` do ZERO stack writes and preserve `0x1030/0x1038`!). -/
def callRg : List (Nat × Nat) := [(0x1000, 0x1030), (0x1040, 0x1060), (0x1240, 0x1260)]
def Env.rg (_e : Env gd p) : List (Nat × Nat) := callRg

structure Fr (e : Env gd p) (s : MachineState) : Prop where
  x8 : s.getReg .x8 = BitVec.ofNat 64 gd.pos.nat
  mem : MemEqOutside callRg e.s0 s
  gp : RegsPreserved allClob e.s0 s

theorem Fr.get {e : Env gd p} {s : MachineState} (h : Fr e s) (a : Nat)
    (ha : (0x1060 ≤ a ∧ a < 0x1240) ∨ (0x1260 ≤ a ∧ a < 2 ^ 64)) :
    s.getMem (BitVec.ofNat 64 a) = e.s0.getMem (BitVec.ofNat 64 a) := by
  refine h.mem _ fun rng hr => ?_
  rw [bv_ofNat_toNat_of_lt (by omega)]
  simp only [callRg, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> simp only <;> omega

theorem Fr.x2 {e : Env gd p} {s : MachineState} (h : Fr e s) : s.getReg .x2 = 0x2000#64 :=
  (h.gp .x2 (by decide)).trans e.hx2

theorem Fr.z48 {e : Env gd p} {s : MachineState} (h : Fr e s) : s.getMem 0x1030#64 = 0#64 :=
  (h.mem 0x1030#64 (by simp [callRg])).trans e.hz48

theorem Fr.z56 {e : Env gd p} {s : MachineState} (h : Fr e s) : s.getMem 0x1038#64 = 0#64 :=
  (h.mem 0x1038#64 (by simp [callRg])).trans e.hz56

theorem hash_callRg {s t : MachineState} (h : MemEqOutside vfHashBufRange s t) : MemEqOutside callRg s t :=
  h.mono fun a ha rng hr => ha rng (by simp only [vfHashBufRange, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> simp [callRg])
theorem digs_callRg {s t : MachineState} (h : MemEqOutside [(0x1240, 0x1260)] s t) : MemEqOutside callRg s t :=
  h.mono fun a ha rng hr => ha rng (by simp only [List.mem_singleton] at hr; subst hr; simp [callRg])
theorem memAll {rg : List (Nat × Nat)} {s t : MachineState} (h : ∀ a, t.getMem a = s.getMem a) : MemEqOutside rg s t := fun a _ => h a

theorem Fr.step {e : Env gd p} {s t : MachineState} (h : Fr e s) {c : List Reg} (hr : RegsPreserved c s t) (hm : MemEqOutside callRg s t)
    (hc : Reg.x8 ∉ c) (hg : ∀ r ∈ c, r ∈ allClob := by decide) : Fr e t where
  gp := h.gp.trans hr (fun _ h => h) hg
  x8 := (hr _ hc).trans h.x8
  mem := h.mem.trans hm

structure Lv (e : Env gd p) (r : Nat) (s : MachineState) : Prop extends Fr e s where
  x9 : s.getReg .x9 = BitVec.ofNat 64 r
  x24 : s.getReg .x24 = BitVec.ofNat 64 (bgsWord1 gd.pos.nat 0 (gd.owner r))
  x21 : r ≠ 14 → s.getReg .x21 = BitVec.ofNat 64 (roundL r)
  x25 : s.getReg .x25 = BitVec.ofNat 64 (RO_RND + 8 * r)
  digs : FDigs s r (gd.ch.digits r)

theorem caps_le (r : Nat) : (S2795.caps r).length ≤ 4 := by unfold S2795.caps; split_ifs <;> decide

theorem Lv.step {e : Env gd p} {r : Nat} {s t : MachineState} (h : Lv e r s) {c : List Reg} (hr : RegsPreserved c s t)
    (hm : MemEqOutside vfHashBufRange s t) (hc : ∀ r ∈ [Reg.x8, .x9, .x24, .x21, .x25], r ∉ c)
    (hg : ∀ r ∈ c, r ∈ allClob := by decide) : Lv e r t where
  toFr := h.toFr.step hr (hash_callRg hm) (hc _ (by simp)) hg
  x9 := (hr _ (hc _ (by simp))).trans h.x9
  x24 := (hr _ (hc _ (by simp))).trans h.x24
  x21 h14 := (hr _ (hc _ (by simp))).trans (h.x21 h14)
  x25 := (hr _ (hc _ (by simp))).trans h.x25
  digs := fun d hd => by
    have := caps_le r
    refine (hm _ fun rng hr => ?_).trans (h.digs d hd)
    simp only [vfHashBufRange, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> (right; rw [BitVec.ofNat_add_ofNat, bv_ofNat_toNat_of_lt (by omega)]; omega)

/-! ### Constants, addresses and bounds -/

theorem rnd_cap : ∀ r < 15, ∀ d < roundL r, (extractByte (roWords.getD (89 + r) 0) d).zeroExtend 64 = BitVec.ofNat 64 (CodeW.cap r d) := by decide +kernel
theorem rnd_lvl : ∀ r < 14, (extractByte (roWords.getD (89 + r) 0) 4).zeroExtend 64 = BitVec.ofNat 64 (roundL r) := by decide +kernel
theorem rnd_off : ∀ r < 15, (extractByte (roWords.getD (89 + r) 0) 7).zeroExtend 64 = BitVec.ofNat 64 (1 + ftsEdgeOff r) := by decide +kernel

theorem Fr.rndW {e : Env gd p} {s : MachineState} (h : Fr e s) {r : Nat} (hr : r < 15) :
    s.getMem (BitVec.ofNat 64 (RO_RND + 8 * r)) = roWords.getD (89 + r) 0 := by
  rw [h.get _ (by unfold RO_RND; omega), ← e.ro.tail (by omega) (by omega)]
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
theorem hdrBgsBase (r idx d : Nat) (hr : r < 16) (hi : idx < 4096) (hd : d < 32) :
    ((((BitVec.ofNat 64 d <<< 12) ||| BitVec.ofNat 64 idx) <<< 4) ||| BitVec.ofNat 64 r) <<< 12 =
      packHdr0 0 0 r idx d 0 0 := by
  have h1 : (BitVec.ofNat 64 d <<< 12) ||| BitVec.ofNat 64 idx = BitVec.ofNat 64 (idx + d * 4096) := by
    rw [BitVec.or_comm]; exact bv_or_shift_eq_add hi (by decide) (by omega)
  have h2 : (BitVec.ofNat 64 (idx + d * 4096) <<< 4) ||| BitVec.ofNat 64 r =
      BitVec.ofNat 64 (r + (idx + d * 4096) * 16) := by
    rw [BitVec.or_comm]; exact bv_or_shift_eq_add hr (by decide) (by omega)
  rw [h1, h2]
  apply BitVec.eq_of_toNat_eq
  unfold packHdr0
  rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hd]
  omega

theorem hdrBgsOrKind (K r idx d : Nat) (hK : K < 16) (hr : r < 16) (hi : idx < 4096) (hd : d < 32) :
    packHdr0 0 0 r idx d 0 0 ||| BitVec.ofNat 64 (K * 256) = packHdr0 0 K r idx d 0 0 := by
  have h0 : packHdr0 0 0 r idx d 0 0 = BitVec.ofNat 64 (r + idx * 16 + d * 65536) <<< 12 := by
    apply BitVec.eq_of_toNat_eq; unfold packHdr0
    rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
        Nat.shiftLeft_eq, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hd]; omega
  rw [h0, BitVec.or_comm, bv_or_shift_eq_add (by omega) (by decide) (by omega)]
  unfold packHdr0
  rw [Nat.mod_eq_of_lt hK, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hd]
  congr 1; ring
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

theorem chainCall (s : MachineState) (hpc : s.pc = VF_PC_run_chain) (hgp : s.getReg .x3 = 0x1000#64)
    (hz48 : s.getMem 0x1030#64 = 0#64) (hz56 : s.getMem 0x1038#64 = 0#64)
    (pos r ow d idx start steps : Nat) (nd : Node) (hb : start + steps < 128)
    (hn : NodeRegs s .x10 .x11 .x12 nd) (h3 : s.getReg .x13 = packHdr0 0 KIND_BGS_GUARD r idx d 0 0)
    (h4 : s.getReg .x14 = BitVec.ofNat 64 (bgsWord1 pos 0 ow)) (h5 : s.getReg .x15 = BitVec.ofNat 64 start)
    (h6 : s.getReg .x16 = BitVec.ofNat 64 steps) (h7 : s.getReg .x17 = if decide (r = 14 ∧ d = 2) then 1#64 else 0#64) :
    Sim s (ftsChainM pos r ow d idx start steps nd) (24 + 23 * steps) steps (fun t res =>
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ NodeRegs t .x10 .x11 .x12 res ∧ RegsPreserved runChainClob s t ∧ MemEqOutside vfHashBufRange s t) := by
  have h := runChain_specV codeAt_VF_run_chain s hpc hgp hz48 hz56 KIND_BGS_GUARD r idx d (bgsWord1 pos 0 ow) start steps _ nd hb hn.1 hn.2.1 hn.2.2 h3 h4 h5 h6 h7
  rw [chainIdeal_eq_ftsChainM] at h
  refine h.conseq (by omega) ?_
  rintro t a c ⟨h1, h2, h3, h4, h5, h6, _, h8, h9, _⟩ _
  refine ⟨⟨h1, ⟨h2, h3, h4⟩, h5, h6⟩, ?_, by omega⟩
  rw [h9, Nat.add_mul] at *; omega

theorem mergeCall (s : MachineState) (hpc : s.pc = VF_PC_hash_merge_m) (hgp : s.getReg .x3 = 0x1000#64)
    (hz48 : s.getMem 0x1030#64 = 0#64) (hz56 : s.getMem 0x1038#64 = 0#64)
    (kind layer word1 idx1 idx2 step : Nat) (l r : Node)
    (h0 : s.getReg .x10 = packHdr0 0 kind layer idx1 idx2 step 0) (h1 : s.getReg .x11 = BitVec.ofNat 64 word1)
    (hri : RootInput s (l, r)) (h14 : s.getReg .x14 = BitVec.ofNat 64 (hiMaskOf [l, r]) <<< 40) :
    Sim s (hQuery (wireCircuit 1 le_rfl kind layer word1 idx1 idx2 step [l, r])) 9 1 (fun t ans =>
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ (t.getMem ADDR_HOUT = ans.extractLsb' 0 64 ∧ t.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 ∧
        t.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64) ∧ RegsPreserved hashMergeMClob s t ∧ MemEqOutside vfHashBufRange s t) := by
  refine (hashMergeN_specV codeAt_VF_hash_merge_m s hpc hgp hz48 hz56 kind layer word1 idx1 idx2 step l r h0 h1 hri h14).conseq (by decide) ?_
  rintro t a c ⟨h1, h2, h3, h4, _, h6, h7, rfl⟩ _
  exact ⟨⟨h1, ⟨h2, h3, h4⟩, h6, h7⟩, by simp only [Cost]; constructor <;> omega⟩

/-! ### `vf_bgs_hdr` and branchless `vf_lr_ord` helpers -/

shrincs_block bgsHdrSym := symRun {} CODE_vf_bgs_hdr VF_PC_vf_bgs_hdr 12
shrincs_block lrOrdSym  := symRun {} CODE_vf_lr_ord VF_PC_vf_lr_ord 16

theorem vf_bgs_hdr_spec (s : MachineState) (hpc : s.pc = VF_PC_vf_bgs_hdr)
    (r idx d : Nat) (hr : r < 16) (hi : idx < 4096) (hd : d < 32)
    (h9 : s.getReg .x9 = BitVec.ofNat 64 r) (h23 : s.getReg .x23 = BitVec.ofNat 64 idx)
    (h26 : s.getReg .x26 = BitVec.ofNat 64 d) :
    ∃ t, Steps verifyImage s 6 6 t ∧ t.pc = s.getReg .x29 &&& ~~~1#64 ∧
      t.getReg .x5 = packHdr0 0 0 r idx d 0 0 ∧
      RegsPreserved [.x5] s t ∧ ∀ x, t.getMem x = s.getMem x := by
  have st1 := symRun_sound bgsHdrSym codeAt_VF_vf_bgs_hdr s hpc (by simp [Result.obligs, bgsHdrSym.res, Oblig.all])
  refine ⟨bgsHdrSym.res.toState s, st1, ?_, ?_, SymState.regsPreserved (by decide) s _, SymState.memEq_of_nil rfl s _⟩
  · simp only [Result.toState_pc, bgsHdrSym.res, E.eval, BinOp.eval]; rfl
  · simp only [Result.toState_getReg, bgsHdrSym.res, RegFile.get, E.eval, BinOp.eval, h9, h23, h26,
      BitVec.reduceToNat, Nat.reduceMod]
    exact hdrBgsBase r idx d hr hi hd

theorem vf_lr_ord_spec (s : MachineState) (hpc : s.pc = VF_PC_vf_lr_ord) (hgp : s.getReg .x3 = 0x1000#64)
    (idx : Nat) (a b : Node)
    (h5 : s.getReg .x5 = BitVec.ofNat 64 (idx % 2))
    (ha0 : s.getReg .x10 = nodeLo0 a) (ha1 : s.getReg .x11 = nodeLo1 a)
    (hb0 : s.getReg .x15 = nodeLo0 b) (hb1 : s.getReg .x16 = nodeLo1 b) :
    ∃ t, Steps verifyImage s 8 8 t ∧ t.pc = s.getReg .x29 &&& ~~~1#64 ∧
      RootInput t (order idx a b) ∧
      RegsPreserved [.x6, .x7] s t ∧ MemEqOutside vfHashBufRange s t := by
  have hpar := Nat.mod_two_eq_zero_or_one idx
  have st1 := symRun_sound lrOrdSym codeAt_VF_vf_lr_ord s hpc (by
    simp only [Result.obligs, lrOrdSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hgp, h5]
    rcases hpar with h | h <;> (rw [h]; decide))
  set t := lrOrdSym.res.toState s with ht
  have hmem : MemEqOutside vfHashBufRange s t := by
    apply SymState.memEqOutside s _
    intro kv hkv addr haddr
    have h0 := haddr (0x1000, 0x1030) (by simp [vfHashBufRange])
    simp only [lrOrdSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hpar with hp | hp <;> (
      rcases hkv with rfl | rfl | rfl | rfl <;>
      (intro heq; have := congrArg BitVec.toNat heq; simp [Addr.eval, E.eval, BinOp.eval, hgp, h5, hp] at this; omega))
  refine ⟨t, st1, ?_, ?_, SymState.regsPreserved (by decide) s _, hmem⟩
  · simp only [ht, Result.toState_pc, lrOrdSym.res, E.eval, BinOp.eval]; rfl
  · rcases hpar with hp | hp
    · simp only [order, if_pos hp, RootInput]
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp [ht, Result.toState_getMem, lrOrdSym.res, memEval, Addr.eval, E.eval, BinOp.eval, hgp, h5, hp, ha0, ha1, hb0, hb1]
    · simp only [order, if_neg (show ¬ idx % 2 = 0 by omega), RootInput]
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp [ht, Result.toState_getMem, lrOrdSym.res, memEval, Addr.eval, E.eval, BinOp.eval, hgp, h5, hp, ha0, ha1, hb0, hb1]

/-! ### `vf_ld3`, `vf_bgs_ch` and `vf_sib_ord` / `vf_sib_ht` helpers (10w + 8w `vf_lr_ord`) -/

shrincs_block vfLd3Sym    := symRun {} CODE_vf_ld3 VF_PC_vf_ld3 8
private def bgsCh0Blk  : List (BitVec 32) := CODE_vf_bgs_ch.take 2
private def bgsCh1Blk  : List (BitVec 32) := (CODE_vf_bgs_ch.drop 1).take 1
private def bgsChTail  : List (BitVec 32) := (CODE_vf_bgs_ch.drop 2).take 2
shrincs_block bgsCh0Sym    := symRun {} bgsCh0Blk VF_PC_vf_bgs_ch 6
shrincs_block bgsCh1Sym    := symRun {} bgsCh1Blk (VF_PC_vf_bgs_ch + 4#64) 4
shrincs_block bgsChTailSym := symRun {} bgsChTail (VF_PC_vf_bgs_ch + 8#64) 6
private def sibHtChk   : List (BitVec 32) := CODE_vf_sib_ord.take 2
private def sibOrdBody : List (BitVec 32) := (CODE_vf_sib_ord.drop 2).take 8
private def sibOrdDone : List (BitVec 32) := (CODE_vf_sib_ord.drop 6).take 4
shrincs_block sibHtChkSym := symRun {} sibHtChk VF_PC_vf_sib_ord 8
shrincs_block sibOrdSym   := symRun {} sibOrdBody (VF_PC_vf_sib_ord + 8#64) 16
shrincs_block sibDoneSym  := symRun {} sibOrdDone (VF_PC_vf_sib_ord + 24#64) 8

theorem vf_ld3_spec (s : MachineState) (hpc : s.pc = VF_PC_vf_ld3) (addr : Word)
    (h5 : s.getReg .x5 = addr)
    (h0 : accessValid addr 8 = true) (h8 : accessValid (addr + 8#64) 8 = true) (h16 : accessValid (addr + 16#64) 8 = true) :
    ∃ t, Steps verifyImage s 4 4 t ∧ t.pc = s.getReg .x29 &&& ~~~1#64 ∧
      t.getReg .x10 = s.getMem addr ∧ t.getReg .x11 = s.getMem (addr + 8#64) ∧ t.getReg .x12 = s.getMem (addr + 16#64) ∧
      RegsPreserved [.x10, .x11, .x12] s t ∧ ∀ x, t.getMem x = s.getMem x := by
  have st1 := symRun_sound vfLd3Sym codeAt_VF_vf_ld3 s hpc (by
    simp only [Result.obligs, vfLd3Sym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h5, BitVec.add_zero]
    exact ⟨h16, h8, h0⟩)
  refine ⟨vfLd3Sym.res.toState s, st1, ?_, ?_, ?_, ?_, SymState.regsPreserved (by decide) s _, SymState.memEq_of_nil rfl s _⟩
  · simp only [Result.toState_pc, vfLd3Sym.res, E.eval, BinOp.eval]; rfl
  · simp only [Result.toState_getReg, vfLd3Sym.res, RegFile.get, E.eval, h5]
  · simp only [Result.toState_getReg, vfLd3Sym.res, RegFile.get, E.eval, BinOp.eval, h5]
  · simp only [Result.toState_getReg, vfLd3Sym.res, RegFile.get, E.eval, BinOp.eval, h5]

/-- Entry at `VF_PC_vf_bgs_ch + 4` taking caller-supplied `x17`, falling through to `VF_PC_run_chain`. -/
theorem vf_bgs_ch1_spec (s : MachineState) (hpc : s.pc = VF_PC_vf_bgs_ch + 4#64) (hgp : s.getReg .x3 = 0x1000#64)
    (hz48 : s.getMem 0x1030#64 = 0#64) (hz56 : s.getMem 0x1038#64 = 0#64)
    (pos r ow d idx start steps : Nat) (hr : r < 16) (hi : idx < 4096) (hd : d < 32)
    (nd : Node) (hb : start + steps < 128)
    (hn : NodeRegs s .x10 .x11 .x12 nd) (h9 : s.getReg .x9 = BitVec.ofNat 64 r) (h23 : s.getReg .x23 = BitVec.ofNat 64 idx)
    (h26 : s.getReg .x26 = BitVec.ofNat 64 d) (h24 : s.getReg .x24 = BitVec.ofNat 64 (bgsWord1 pos 0 ow))
    (h5 : s.getReg .x15 = BitVec.ofNat 64 start) (h6 : s.getReg .x16 = BitVec.ofNat 64 steps)
    (h17 : s.getReg .x17 = if decide (r = 14 ∧ d = 2) then 1#64 else 0#64) :
    Sim s (ftsChainM pos r ow d idx start steps nd) (33 + 23 * steps) steps (fun t res =>
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ NodeRegs t .x10 .x11 .x12 res ∧ RegsPreserved runChainClob s t ∧ MemEqOutside vfHashBufRange s t) := by
  have st1 := symRun_sound bgsCh1Sym (by simpa [bgsCh1Blk] using CodeAt.sub codeAt_VF_vf_bgs_ch 1 1 (by decide)) s hpc
    (by simp [Result.obligs, bgsCh1Sym.res, Oblig.all])
  set u1 := bgsCh1Sym.res.toState s with hu1
  have r1 : RegsPreserved [.x29] s u1 := SymState.regsPreserved (by decide) s _
  have m1 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have u1_29 : u1.getReg .x29 = VF_PC_vf_bgs_ch + 8#64 := rfl
  obtain ⟨u2, st2, p2, u2_5, r2, m2⟩ := vf_bgs_hdr_spec u1 rfl r idx d hr hi hd
    ((r1 .x9 (by decide)).trans h9) ((r1 .x23 (by decide)).trans h23) ((r1 .x26 (by decide)).trans h26)
  have p2' : u2.pc = VF_PC_vf_bgs_ch + 8#64 := by rw [p2, u1_29]; rfl
  have st3 := symRun_sound bgsChTailSym (by simpa [bgsChTail] using CodeAt.sub codeAt_VF_vf_bgs_ch 2 2 (by decide)) u2 p2'
    (by simp [Result.obligs, bgsChTailSym.res, Oblig.all])
  set u := bgsChTailSym.res.toState u2 with hu
  have r3 : RegsPreserved [.x13, .x14] u2 u := SymState.regsPreserved (by decide) u2 _
  have m3 : ∀ a, u.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl u2 _ a).trans ((m2 a).trans (m1 a))
  have ru : RegsPreserved [.x5, .x13, .x14, .x29] s u :=
    (r1.trans (c := [.x5, .x29]) r2 (by decide) (by decide)).trans r3 (by decide) (by decide)
  have u13 : u.getReg .x13 = packHdr0 0 KIND_BGS_GUARD r idx d 0 0 := by
    simp only [hu, Result.toState_getReg, bgsChTailSym.res, RegFile.get, E.eval, BinOp.eval, u2_5]
    exact hdrBgsOrKind KIND_BGS_GUARD r idx d (by decide) hr hi hd
  have u14 : u.getReg .x14 = BitVec.ofNat 64 (bgsWord1 pos 0 ow) := by
    simp only [hu, Result.toState_getReg, bgsChTailSym.res, RegFile.get, E.eval, r2 .x24 (by decide), r1 .x24 (by decide), h24]
  have hc := chainCall u rfl ((ru .x3 (by decide)).trans hgp) ((m3 _).trans hz48) ((m3 _).trans hz56) pos r ow d idx start steps nd hb
    ⟨(ru .x10 (by decide)).trans hn.1, (ru .x11 (by decide)).trans hn.2.1, (ru .x12 (by decide)).trans hn.2.2⟩
    u13 u14 ((ru .x15 (by decide)).trans h5) ((ru .x16 (by decide)).trans h6) ((ru .x17 (by decide)).trans h17)
  refine (Sim.steps ((st1.trans st2).trans st3) 9 (by decide) (by decide) hc).mono (by omega) le_rfl ?_
  rintro t res ⟨tpc, tn, tr, tm⟩
  exact ⟨by rw [tpc, ru .x1 (by decide)], tn, ru.trans tr (by decide) (fun _ h => h), fun a ha => (tm a ha).trans (m3 a)⟩

theorem vf_bgs_ch_spec (s : MachineState) (hpc : s.pc = VF_PC_vf_bgs_ch) (hgp : s.getReg .x3 = 0x1000#64)
    (hz48 : s.getMem 0x1030#64 = 0#64) (hz56 : s.getMem 0x1038#64 = 0#64)
    (pos r ow d idx start steps : Nat) (hr : r < 16) (hi : idx < 4096) (hd : d < 32) (hnd14 : ¬(r = 14 ∧ d = 2))
    (nd : Node) (hb : start + steps < 128)
    (hn : NodeRegs s .x10 .x11 .x12 nd) (h9 : s.getReg .x9 = BitVec.ofNat 64 r) (h23 : s.getReg .x23 = BitVec.ofNat 64 idx)
    (h26 : s.getReg .x26 = BitVec.ofNat 64 d) (h24 : s.getReg .x24 = BitVec.ofNat 64 (bgsWord1 pos 0 ow))
    (h5 : s.getReg .x15 = BitVec.ofNat 64 start) (h6 : s.getReg .x16 = BitVec.ofNat 64 steps) :
    Sim s (ftsChainM pos r ow d idx start steps nd) (34 + 23 * steps) steps (fun t res =>
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ NodeRegs t .x10 .x11 .x12 res ∧ RegsPreserved runChainClob s t ∧ MemEqOutside vfHashBufRange s t) := by
  have st1 := symRun_sound bgsCh0Sym (by simpa [bgsCh0Blk] using CodeAt.sub codeAt_VF_vf_bgs_ch 0 2 (by decide)) s hpc
    (by simp [Result.obligs, bgsCh0Sym.res, Oblig.all])
  set u1 := bgsCh0Sym.res.toState s with hu1
  have r1 : RegsPreserved [.x17, .x29] s u1 := SymState.regsPreserved (by decide) s _
  have m1 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have u1_29 : u1.getReg .x29 = VF_PC_vf_bgs_ch + 8#64 := rfl
  obtain ⟨u2, st2, p2, u2_5, r2, m2⟩ := vf_bgs_hdr_spec u1 rfl r idx d hr hi hd
    ((r1 .x9 (by decide)).trans h9) ((r1 .x23 (by decide)).trans h23) ((r1 .x26 (by decide)).trans h26)
  have p2' : u2.pc = VF_PC_vf_bgs_ch + 8#64 := by rw [p2, u1_29]; rfl
  have st3 := symRun_sound bgsChTailSym (by simpa [bgsChTail] using CodeAt.sub codeAt_VF_vf_bgs_ch 2 2 (by decide)) u2 p2'
    (by simp [Result.obligs, bgsChTailSym.res, Oblig.all])
  set u := bgsChTailSym.res.toState u2 with hu
  have r3 : RegsPreserved [.x13, .x14] u2 u := SymState.regsPreserved (by decide) u2 _
  have m3 : ∀ a, u.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl u2 _ a).trans ((m2 a).trans (m1 a))
  have ru : RegsPreserved [.x5, .x13, .x14, .x17, .x29] s u :=
    (r1.trans (c := [.x5, .x17, .x29]) r2 (by decide) (by decide)).trans r3 (by decide) (by decide)
  have u13 : u.getReg .x13 = packHdr0 0 KIND_BGS_GUARD r idx d 0 0 := by
    simp only [hu, Result.toState_getReg, bgsChTailSym.res, RegFile.get, E.eval, BinOp.eval, u2_5]
    exact hdrBgsOrKind KIND_BGS_GUARD r idx d (by decide) hr hi hd
  have u14 : u.getReg .x14 = BitVec.ofNat 64 (bgsWord1 pos 0 ow) := by
    simp only [hu, Result.toState_getReg, bgsChTailSym.res, RegFile.get, E.eval, r2 .x24 (by decide), r1 .x24 (by decide), h24]
  have u17 : u.getReg .x17 = if decide (r = 14 ∧ d = 2) then 1#64 else 0#64 := by
    rw [r3 .x17 (by decide), r2 .x17 (by decide), if_neg (by simpa using hnd14)]; rfl
  have hc := chainCall u rfl ((ru .x3 (by decide)).trans hgp) ((m3 _).trans hz48) ((m3 _).trans hz56) pos r ow d idx start steps nd hb
    ⟨(ru .x10 (by decide)).trans hn.1, (ru .x11 (by decide)).trans hn.2.1, (ru .x12 (by decide)).trans hn.2.2⟩
    u13 u14 ((ru .x15 (by decide)).trans h5) ((ru .x16 (by decide)).trans h6) u17
  refine (Sim.steps ((st1.trans st2).trans st3) 10 (by decide) (by decide) hc).mono (by omega) le_rfl ?_
  rintro t res ⟨tpc, tn, tr, tm⟩
  exact ⟨by rw [tpc, ru .x1 (by decide)], tn, ru.trans tr (by decide) (fun _ h => h), fun a ha => (tm a ha).trans (m3 a)⟩

/-- Body of `vf_sib_ord` from `+8` (`[2..9]` + `vf_lr_ord`), given `x7 = s.getMem (addr + 24)` and `x20/x21 = a`, `x25 = idx`. -/
theorem vf_sib_ord_body_spec (s : MachineState) (hpc : s.pc = VF_PC_vf_sib_ord + 8#64) (hgp : s.getReg .x3 = 0x1000#64)
    (idx : Nat) (hi : idx < 2 ^ 64) (addr : Word) (a b : Node)
    (h5 : s.getReg .x5 = addr) (h7 : s.getReg .x7 = s.getMem (addr + 24#64))
    (h20 : s.getReg .x20 = nodeLo0 a) (h21 : s.getReg .x21 = nodeLo1 a)
    (h25 : s.getReg .x25 = BitVec.ofNat 64 idx)
    (hacc0 : accessValid addr 8 = true) (hacc8 : accessValid (addr + 8#64) 8 = true)
    (hb0 : s.getMem addr ||| (s.getMem (addr + 24#64) &&& nodeLo0 a) = nodeLo0 b)
    (hb1 : s.getMem (addr + 8#64) = nodeLo1 b) :
    ∃ t, Steps verifyImage s 16 16 t ∧ t.pc = s.getReg .x29 &&& ~~~1#64 ∧
      RootInput t (order idx a b) ∧ t.getReg .x14 = 0#64 ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x14, .x15, .x16] s t ∧ MemEqOutside vfHashBufRange s t := by
  have st1 := symRun_sound sibOrdSym (CodeAt.sub codeAt_VF_vf_sib_ord 2 8 (by decide)) s hpc (by
    simp only [Result.obligs, sibOrdSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h5, BitVec.add_zero]
    exact ⟨hacc8, hacc0⟩)
  set u := sibOrdSym.res.toState s with hu
  have ru : RegsPreserved [.x5, .x7, .x10, .x11, .x14, .x15, .x16] s u := SymState.regsPreserved (by decide) s _
  have mu : ∀ x, u.getMem x = s.getMem x := SymState.memEq_of_nil rfl s _
  have u5 : u.getReg .x5 = BitVec.ofNat 64 (idx % 2) := by
    simp only [hu, Result.toState_getReg, sibOrdSym.res, RegFile.get, E.eval, BinOp.eval, h25]
    exact and1 idx hi
  have u15 : u.getReg .x15 = nodeLo0 b := by
    simp only [hu, Result.toState_getReg, sibOrdSym.res, RegFile.get, E.eval, BinOp.eval, h5, h7, h20]; exact hb0
  have u16 : u.getReg .x16 = nodeLo1 b := by
    simp only [hu, Result.toState_getReg, sibOrdSym.res, RegFile.get, E.eval, h5]; exact hb1
  obtain ⟨t, st2, tpc, tri, rt, mt⟩ := vf_lr_ord_spec u rfl ((ru .x3 (by decide)).trans hgp) idx a b u5 h20 h21 u15 u16
  refine ⟨t, st1.trans st2, by rw [tpc, ru .x29 (by decide)], tri,
    (rt .x14 (by decide)).trans rfl,
    ru.trans rt (by decide) (by decide), fun x hx => (mt x hx).trans (mu x)⟩

/-- Shared tail from `vf_sib_ord_6` (`VF_PC_vf_sib_ord + 24`): copies `x20/x21 -> x10/x11`, `x14 = 0`, `x5 = x25 & 1`, runs `vf_lr_ord`. -/
theorem vf_sib_ord_done_spec (s : MachineState) (hpc : s.pc = VF_PC_vf_sib_ord + 24#64) (hgp : s.getReg .x3 = 0x1000#64)
    (idx : Nat) (hi : idx < 2 ^ 64) (a b : Node)
    (h20 : s.getReg .x20 = nodeLo0 a) (h21 : s.getReg .x21 = nodeLo1 a) (h25 : s.getReg .x25 = BitVec.ofNat 64 idx)
    (hb0 : s.getReg .x15 = nodeLo0 b) (hb1 : s.getReg .x16 = nodeLo1 b) :
    ∃ t, Steps verifyImage s 12 12 t ∧ t.pc = s.getReg .x29 &&& ~~~1#64 ∧
      RootInput t (order idx a b) ∧ t.getReg .x14 = 0#64 ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x14] s t ∧ MemEqOutside vfHashBufRange s t := by
  have st1 := symRun_sound sibDoneSym (CodeAt.sub codeAt_VF_vf_sib_ord 6 4 (by decide)) s hpc
    (by simp [Result.obligs, sibDoneSym.res, Oblig.all])
  set u := sibDoneSym.res.toState s with hu
  have ru : RegsPreserved [.x5, .x10, .x11, .x14] s u := SymState.regsPreserved (by decide) s _
  have mu : ∀ x, u.getMem x = s.getMem x := SymState.memEq_of_nil rfl s _
  have u5 : u.getReg .x5 = BitVec.ofNat 64 (idx % 2) := by
    simp only [hu, Result.toState_getReg, sibDoneSym.res, RegFile.get, E.eval, BinOp.eval, h25]
    exact and1 idx hi
  obtain ⟨t, st2, tpc, tri, rt, mt⟩ := vf_lr_ord_spec u rfl ((ru .x3 (by decide)).trans hgp) idx a b u5
    h20 h21 ((ru .x15 (by decide)).trans hb0) ((ru .x16 (by decide)).trans hb1)
  refine ⟨t, st1.trans st2, by rw [tpc, ru .x29 (by decide)], tri,
    (rt .x14 (by decide)).trans rfl,
    ru.trans rt (by decide) (by decide), fun x hx => (mt x hx).trans (mu x)⟩

/-- Entry of `vf_sib_ord` (`[0..1]`): loads `x7 = 24(x5)` and branches to `vf_join_top` iff `x7 < 0`. -/
theorem vf_sib_ht_pre (s : MachineState) (hpc : s.pc = VF_PC_vf_sib_ord) (addr : Word)
    (h5 : s.getReg .x5 = addr)
    (hacc24 : accessValid (addr + 24#64) 8 = true) :
    ∃ u, Steps verifyImage s 2 2 u ∧
      u.pc = (if (s.getMem (addr + 24#64)).slt 0#64 then VF_PC_vf_join_top else VF_PC_vf_sib_ord + 8#64) ∧
      u.getReg .x5 = addr ∧ u.getReg .x7 = s.getMem (addr + 24#64) ∧
      RegsPreserved [.x7] s u ∧ ∀ x, u.getMem x = s.getMem x := by
  have st2 := symRun_sound sibHtChkSym (by simpa [sibHtChk] using CodeAt.sub codeAt_VF_vf_sib_ord 0 2 (by decide)) s hpc (by
    simp only [Result.obligs, sibHtChkSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h5, and_true]; exact hacc24)
  set u := sibHtChkSym.res.toState s with hu
  have ru : RegsPreserved [.x7] s u := SymState.regsPreserved (by decide) s _
  refine ⟨u, st2, ?_, (ru .x5 (by decide)).trans h5, ?_, ru, SymState.memEq_of_nil rfl s _⟩
  · simp only [hu, Result.toState_pc, sibHtChkSym.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, h5]; rfl
  · simp only [hu, Result.toState_getReg, sibHtChkSym.res, RegFile.get, E.eval, BinOp.eval, h5]

theorem vf_sib_ht_spec (s : MachineState) (hpc : s.pc = VF_PC_vf_sib_ord) (hgp : s.getReg .x3 = 0x1000#64)
    (idx : Nat) (hi : idx < 2 ^ 64) (addr : Word) (a b : Node)
    (h5 : s.getReg .x5 = addr) (h25 : s.getReg .x25 = BitVec.ofNat 64 idx)
    (h20 : s.getReg .x20 = nodeLo0 a) (h21 : s.getReg .x21 = nodeLo1 a)
    (hacc0 : accessValid addr 8 = true) (hacc8 : accessValid (addr + 8#64) 8 = true) (hacc24 : accessValid (addr + 24#64) 8 = true)
    (hpos : (s.getMem (addr + 24#64)).slt 0#64 = false)
    (hb0 : s.getMem addr ||| (s.getMem (addr + 24#64) &&& nodeLo0 a) = nodeLo0 b)
    (hb1 : s.getMem (addr + 8#64) = nodeLo1 b) :
    ∃ t, Steps verifyImage s 18 18 t ∧ t.pc = s.getReg .x29 &&& ~~~1#64 ∧
      RootInput t (order idx a b) ∧ t.getReg .x14 = 0#64 ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x14, .x15, .x16] s t ∧ MemEqOutside vfHashBufRange s t := by
  obtain ⟨u, st1, upc, u5, u7, ru, mu⟩ := vf_sib_ht_pre s hpc addr h5 hacc24
  simp only [hpos, Bool.false_eq_true, ↓reduceIte] at upc
  obtain ⟨t, st2, tpc, tri, t14, rt, mt⟩ :=
    vf_sib_ord_body_spec u upc ((ru .x3 (by decide)).trans hgp) idx hi addr a b u5 (by rw [mu]; exact u7)
      ((ru .x20 (by decide)).trans h20) ((ru .x21 (by decide)).trans h21) ((ru .x25 (by decide)).trans h25)
      hacc0 hacc8 (by rw [mu, mu]; exact hb0) (by rw [mu]; exact hb1)
  refine ⟨t, st1.trans st2, by rw [tpc, ru .x29 (by decide)], tri, t14,
    ru.trans rt (by decide) (by decide), fun x hx => (mt x hx).trans (mu x)⟩

/-- `hashMergeN_spec` for `verifyImage`, preserving `0x1030#64` and `0x1038#64`. -/
theorem hashMergeN_z56 (s : MachineState) (hpc : s.pc = VF_PC_hash_merge_m) (hgp : s.getReg .x3 = 0x1000#64)
    (hz48 : s.getMem 0x1030#64 = 0#64) (hz56 : s.getMem 0x1038#64 = 0#64)
    (kind layer word1 idx1 idx2 step : Nat) (l r : Node)
    (ha0 : s.getReg .x10 = packHdr0 0 kind layer idx1 idx2 step 0)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 word1)
    (hri : RootInput s (l, r))
    (ha4 : s.getReg .x14 = BitVec.ofNat 64 (hiMaskOf [l, r]) <<< 40) :
    let q := wireCircuit 1 le_rfl kind layer word1 idx1 idx2 step [l, r]
    SimRun verifyImage s (hQuery q) 9
      (fun t ans c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getMem ADDR_HOUT = ans.extractLsb' 0 64 ∧
        t.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 ∧
        t.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64 ∧
        t.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64 ∧
        t.getMem 0x1038#64 = 0#64 ∧
        RegsPreserved hashMergeMClob s t ∧
        MemEqOutside vfHashBufRange s t ∧
        c = ⟨9, 8 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩) := by
  intro q
  refine (hashMergeN_specV_full codeAt_VF_hash_merge_m s hpc hgp hz48 hz56 kind layer word1 idx1 idx2 step l r
    ha0 ha1 hri ha4).conseq le_rfl ?_
  rintro t ans c ⟨h1, _, _, _, _, hbuf, _, h2, h3, h4, h5, h6, h7, h8⟩ _
  have hz : t.getMem 0x1038#64 = 0#64 := (h7 0x1038#64 (by simp [vfHashBufRange])).trans hz56
  exact ⟨h1, h2, h3, h4, h5, hz, h6, h7, h8⟩


shrincs_block sibStepSym := symRun {} CODE_vf_sib_step VF_PC_vf_sib_step 8

/-- 2-word `vf_sib_step` stub (`addi x5, x27, 0; addi x27, x27, 32`) falling into `VF_PC_vf_sib_ord`. -/
theorem vf_sib_step_spec (s : MachineState) (hpc : s.pc = VF_PC_vf_sib_step) (addr : Word)
    (h27 : s.getReg .x27 = addr) :
    ∃ u, Steps verifyImage s 2 2 u ∧ u.pc = VF_PC_vf_sib_ord ∧
      u.getReg .x5 = addr ∧ u.getReg .x27 = addr + 32#64 ∧
      RegsPreserved [.x5, .x27] s u ∧ ∀ x, u.getMem x = s.getMem x := by
  have st := symRun_sound sibStepSym codeAt_VF_vf_sib_step s hpc (by simp [Result.obligs, sibStepSym.res, Oblig.all])
  refine ⟨sibStepSym.res.toState s, st, rfl,
    by simp [Result.toState_getReg, sibStepSym.res, RegFile.get, E.eval, h27],
    by simp [Result.toState_getReg, sibStepSym.res, RegFile.get, E.eval, BinOp.eval, h27],
    SymState.regsPreserved (by decide) s _, SymState.memEq_of_nil rfl s _⟩

end ShrincsGolfCandidate.S2769.Machine.FtsVerP
