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
    (hl : NodeRegs s .x12 .x13 .x14 l) (hr : NodeRegs s .x15 .x16 .x17 r) :
    Sim s (hQuery (wireCircuit 1 le_rfl kind layer word1 idx1 idx2 step [l, r])) 16 1 (fun t ans =>
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ (t.getMem ADDR_HOUT = ans.extractLsb' 0 64 ∧ t.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 ∧
        t.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64) ∧ RegsPreserved hashMergeMClob s t ∧ MemEqOutside vfHashBufRange s t) := by
  refine (hashMergeN_specV codeAt_VF_hash_merge_m s hpc hgp hz48 hz56 kind layer word1 idx1 idx2 step l r h0 h1 hl.1 hl.2.1 hl.2.2 hr.1 hr.2.1 hr.2.2).conseq (by decide) ?_
  rintro t a c ⟨h1, h2, h3, h4, _, h6, h7, rfl⟩ _
  exact ⟨⟨h1, ⟨h2, h3, h4⟩, h6, h7⟩, by simp only [Cost]; constructor <;> omega⟩

/-! ### `vf_lr_ord` and `vf_mv18` helpers -/

private def lrOrd0 : List (BitVec 32) := CODE_vf_lr_ord.take 1
private def lrOrd1 : List (BitVec 32) := (CODE_vf_lr_ord.drop 1).take 10
private def lrOrd2 : List (BitVec 32) := (CODE_vf_lr_ord.drop 10).take 1

shrincs_block lrOrd0Sym := symRun {} lrOrd0 VF_PC_vf_lr_ord 8
shrincs_block lrOrd1Sym := symRun {} lrOrd1 (VF_PC_vf_lr_ord + 4#64) 16
shrincs_block lrOrd2Sym := symRun {} lrOrd2 (VF_PC_vf_lr_ord + 40#64) 8
shrincs_block mv18Sym   := symRun {} CODE_vf_mv18 VF_PC_vf_mv18 8

theorem vf_lr_ord_spec (s : MachineState) (hpc : s.pc = VF_PC_vf_lr_ord) (idx : Nat) (hi : idx < 2 ^ 64) (a b : Node)
    (h5 : s.getReg .x5 = BitVec.ofNat 64 (idx % 2)) (ha : NodeRegs s .x12 .x13 .x14 a) (hb : NodeRegs s .x15 .x16 .x17 b) :
    ∃ t n, n ≤ 11 ∧ Steps verifyImage s n n t ∧ t.pc = s.getReg .x29 &&& ~~~1#64 ∧
      NodeRegs t .x12 .x13 .x14 (order idx a b).1 ∧ NodeRegs t .x15 .x16 .x17 (order idx a b).2 ∧
      RegsPreserved [.x5, .x12, .x13, .x14, .x15, .x16, .x17] s t ∧ ∀ x, t.getMem x = s.getMem x := by
  have h1 := symRun_sound lrOrd0Sym (by simpa [lrOrd0] using CodeAt.sub codeAt_VF_vf_lr_ord 0 1 (by decide)) s hpc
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
  · have hupc : u.pc = VF_PC_vf_lr_ord + 40#64 := by
      simp only [hu, Result.toState_pc, lrOrd0Sym.res, E.eval, BinOp.eval, CmpOp.eval, h5, h0]; rfl
    have h2 := symRun_sound lrOrd2Sym (by simpa [lrOrd2] using CodeAt.sub codeAt_VF_vf_lr_ord 10 1 (by decide)) u hupc
      (by simp [Result.obligs, lrOrd2Sym.res, Oblig.all])
    refine ⟨lrOrd2Sym.res.toState u, 2, by decide, h1.trans h2, ?_, ?_, ?_,
      hr1.trans (SymState.regsPreserved (by decide) u _) (fun _ h => h) (fun _ h => h),
      fun x => (SymState.memEq_of_nil rfl u _ x).trans (hm1 x)⟩
    · simp only [Result.toState_pc, lrOrd2Sym.res, E.eval, BinOp.eval, h29]; rfl
    · simp only [order, if_pos h0]; exact ⟨hu12, hu13, hu14⟩
    · simp only [order, if_pos h0]; exact ⟨hu15, hu16, hu17⟩
  · have hupc : u.pc = VF_PC_vf_lr_ord + 4#64 := by
      simp only [hu, Result.toState_pc, lrOrd0Sym.res, E.eval, BinOp.eval, CmpOp.eval, h5, h1p]; rfl
    have h2 := symRun_sound lrOrd1Sym (by simpa [lrOrd1] using CodeAt.sub codeAt_VF_vf_lr_ord 1 10 (by decide)) u hupc
      (by simp [Result.obligs, lrOrd1Sym.res, Oblig.all])
    refine ⟨lrOrd1Sym.res.toState u, 11, le_rfl, h1.trans h2, ?_, ?_, ?_,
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

/-! ### `vf_ld3`, `vf_bgs_ch` and `vf_sib_ord` / `vf_sib_ht` helpers (11w with sentinel `< 0` check) -/

shrincs_block vfLd3Sym    := symRun {} CODE_vf_ld3 VF_PC_vf_ld3 8
shrincs_block bgsChSym    := symRun {} CODE_vf_bgs_ch VF_PC_vf_bgs_ch 16
shrincs_block bgsCh1Sym   := symRun {} ((CODE_vf_bgs_ch.drop 1).take 8) (VF_PC_vf_bgs_ch + 4#64) 16
private def sibHtPre : List (BitVec 32) := CODE_vf_sib_ord.take 3
private def sibHtChk : List (BitVec 32) := (CODE_vf_sib_ord.drop 3).take 2
private def sibOrdBody : List (BitVec 32) := (CODE_vf_sib_ord.drop 5).take 6
private def sibOrdDone : List (BitVec 32) := (CODE_vf_sib_ord.drop 9).take 2
shrincs_block sibHtPreSym  := symRun {} sibHtPre VF_PC_vf_sib_ord 8
shrincs_block sibHtChkSym  := symRun {} sibHtChk (VF_PC_vf_sib_ord + 12#64) 8
shrincs_block sibOrdSym    := symRun {} sibOrdBody (VF_PC_vf_sib_ord + 20#64) 16
shrincs_block sibDoneSym   := symRun {} sibOrdDone (VF_PC_vf_sib_ord + 36#64) 8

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

theorem vf_bgs_ch_spec (s : MachineState) (hpc : s.pc = VF_PC_vf_bgs_ch) (hgp : s.getReg .x3 = 0x1000#64)
    (hz48 : s.getMem 0x1030#64 = 0#64) (hz56 : s.getMem 0x1038#64 = 0#64)
    (pos r ow d idx start steps : Nat) (hr : r < 16) (hi : idx < 4096) (hd : d < 32) (hnd14 : ¬(r = 14 ∧ d = 2))
    (nd : Node) (hb : start + steps < 128)
    (hn : NodeRegs s .x10 .x11 .x12 nd) (h9 : s.getReg .x9 = BitVec.ofNat 64 r) (h23 : s.getReg .x23 = BitVec.ofNat 64 idx)
    (h26 : s.getReg .x26 = BitVec.ofNat 64 d) (h24 : s.getReg .x24 = BitVec.ofNat 64 (bgsWord1 pos 0 ow))
    (h5 : s.getReg .x15 = BitVec.ofNat 64 start) (h6 : s.getReg .x16 = BitVec.ofNat 64 steps) :
    Sim s (ftsChainM pos r ow d idx start steps nd) (33 + 23 * steps) steps (fun t res =>
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ NodeRegs t .x10 .x11 .x12 res ∧ RegsPreserved runChainClob s t ∧ MemEqOutside vfHashBufRange s t) := by
  have st1 := symRun_sound bgsChSym codeAt_VF_vf_bgs_ch s hpc (by simp [Result.obligs, bgsChSym.res, Oblig.all])
  set u := bgsChSym.res.toState s with hu
  have ru : RegsPreserved [.x5, .x13, .x14, .x17] s u := SymState.regsPreserved (by decide) s _
  have mu : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have u13 : u.getReg .x13 = packHdr0 0 KIND_BGS_GUARD r idx d 0 0 := by
    simp only [hu, Result.toState_getReg, bgsChSym.res, RegFile.get, E.eval, BinOp.eval, h9, h23, h26]
    exact hdrGuard' r idx d hr hi hd
  have u17 : u.getReg .x17 = if decide (r = 14 ∧ d = 2) then 1#64 else 0#64 := by
    rw [if_neg (by simpa using hnd14)]; rfl
  have hc := chainCall u rfl ((ru .x3 (by decide)).trans hgp) ((mu _).trans hz48) ((mu _).trans hz56) pos r ow d idx start steps nd hb
    ⟨(ru .x10 (by decide)).trans hn.1, (ru .x11 (by decide)).trans hn.2.1, (ru .x12 (by decide)).trans hn.2.2⟩
    u13 h24 ((ru .x15 (by decide)).trans h5) ((ru .x16 (by decide)).trans h6) u17
  refine (Sim.steps st1 9 le_rfl le_rfl hc).mono (by omega) le_rfl ?_
  rintro t res ⟨tpc, tn, tr, tm⟩
  exact ⟨by rw [tpc, ru .x1 (by decide)], tn, ru.trans tr (by decide) (fun _ h => h), fun a ha => (tm a ha).trans (mu a)⟩

/-- Entry at `VF_PC_vf_bgs_ch + 4` taking caller-supplied `x17`. -/
theorem vf_bgs_ch1_spec (s : MachineState) (hpc : s.pc = VF_PC_vf_bgs_ch + 4#64) (hgp : s.getReg .x3 = 0x1000#64)
    (hz48 : s.getMem 0x1030#64 = 0#64) (hz56 : s.getMem 0x1038#64 = 0#64)
    (pos r ow d idx start steps : Nat) (hr : r < 16) (hi : idx < 4096) (hd : d < 32)
    (nd : Node) (hb : start + steps < 128)
    (hn : NodeRegs s .x10 .x11 .x12 nd) (h9 : s.getReg .x9 = BitVec.ofNat 64 r) (h23 : s.getReg .x23 = BitVec.ofNat 64 idx)
    (h26 : s.getReg .x26 = BitVec.ofNat 64 d) (h24 : s.getReg .x24 = BitVec.ofNat 64 (bgsWord1 pos 0 ow))
    (h5 : s.getReg .x15 = BitVec.ofNat 64 start) (h6 : s.getReg .x16 = BitVec.ofNat 64 steps)
    (h17 : s.getReg .x17 = if decide (r = 14 ∧ d = 2) then 1#64 else 0#64) :
    Sim s (ftsChainM pos r ow d idx start steps nd) (32 + 23 * steps) steps (fun t res =>
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ NodeRegs t .x10 .x11 .x12 res ∧ RegsPreserved runChainClob s t ∧ MemEqOutside vfHashBufRange s t) := by
  have st1 := symRun_sound bgsCh1Sym (by simpa using CodeAt.sub codeAt_VF_vf_bgs_ch 1 8 (by decide)) s hpc
    (by simp [Result.obligs, bgsCh1Sym.res, Oblig.all])
  set u := bgsCh1Sym.res.toState s with hu
  have ru : RegsPreserved [.x5, .x13, .x14] s u := SymState.regsPreserved (by decide) s _
  have mu : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have u13 : u.getReg .x13 = packHdr0 0 KIND_BGS_GUARD r idx d 0 0 := by
    simp only [hu, Result.toState_getReg, bgsCh1Sym.res, RegFile.get, E.eval, BinOp.eval, h9, h23, h26]
    exact hdrGuard' r idx d hr hi hd
  have hc := chainCall u rfl ((ru .x3 (by decide)).trans hgp) ((mu _).trans hz48) ((mu _).trans hz56) pos r ow d idx start steps nd hb
    ⟨(ru .x10 (by decide)).trans hn.1, (ru .x11 (by decide)).trans hn.2.1, (ru .x12 (by decide)).trans hn.2.2⟩
    u13 h24 ((ru .x15 (by decide)).trans h5) ((ru .x16 (by decide)).trans h6) ((ru .x17 (by decide)).trans h17)
  refine (Sim.steps st1 8 le_rfl le_rfl hc).mono (by omega) le_rfl ?_
  rintro t res ⟨tpc, tn, tr, tm⟩
  exact ⟨by rw [tpc, ru .x1 (by decide)], tn, ru.trans tr (by decide) (fun _ h => h), fun a ha => (tm a ha).trans (mu a)⟩

/-- Body of `vf_sib_ord` from `+20` (`[5..10]` + `vf_lr_ord`), given `x7 = s.getMem (addr + 24)` and `x25 = idx`. -/
theorem vf_sib_ord_body_spec (s : MachineState) (hpc : s.pc = VF_PC_vf_sib_ord + 20#64) (idx : Nat) (hi : idx < 2 ^ 64)
    (addr : Word) (a b : Node)
    (h5 : s.getReg .x5 = addr) (h7 : s.getReg .x7 = s.getMem (addr + 24#64))
    (h25 : s.getReg .x25 = BitVec.ofNat 64 idx) (ha : NodeRegs s .x12 .x13 .x14 a)
    (hacc0 : accessValid addr 8 = true) (hacc8 : accessValid (addr + 8#64) 8 = true)
    (hb0 : s.getMem addr ||| (s.getMem (addr + 24#64) &&& nodeLo0 a) = nodeLo0 b)
    (hb1 : s.getMem (addr + 8#64) = nodeLo1 b) (hb2 : nodeHiBit b = 0) :
    ∃ t n, n ≤ 18 ∧ Steps verifyImage s n n t ∧ t.pc = s.getReg .x29 &&& ~~~1#64 ∧
      NodeRegs t .x12 .x13 .x14 (order idx a b).1 ∧ NodeRegs t .x15 .x16 .x17 (order idx a b).2 ∧
      RegsPreserved [.x5, .x7, .x12, .x13, .x14, .x15, .x16, .x17] s t ∧ ∀ x, t.getMem x = s.getMem x := by
  have st1 := symRun_sound sibOrdSym (CodeAt.sub codeAt_VF_vf_sib_ord 5 6 (by decide)) s hpc (by
    simp only [Result.obligs, sibOrdSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h5, BitVec.add_zero]
    exact ⟨hacc8, hacc0⟩)
  set u := sibOrdSym.res.toState s with hu
  have ru : RegsPreserved [.x5, .x7, .x15, .x16, .x17] s u := SymState.regsPreserved (by decide) s _
  have mu : ∀ x, u.getMem x = s.getMem x := SymState.memEq_of_nil rfl s _
  have u5 : u.getReg .x5 = BitVec.ofNat 64 (idx % 2) := by
    rw [← and1 idx hi, ← h25]; rfl
  have ua : NodeRegs u .x12 .x13 .x14 a := ⟨(ru .x12 (by decide)).trans ha.1, (ru .x13 (by decide)).trans ha.2.1, (ru .x14 (by decide)).trans ha.2.2⟩
  have ub : NodeRegs u .x15 .x16 .x17 b := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [hu, Result.toState_getReg, sibOrdSym.res, RegFile.get, E.eval, BinOp.eval, h5, h7, ha.1]
      exact hb0
    · simp only [hu, Result.toState_getReg, sibOrdSym.res, RegFile.get, E.eval, h5]
      exact hb1
    · change 0#64 = BitVec.ofNat 64 (nodeHiBit b); rw [hb2]
  obtain ⟨t, n, hn, st2, tpc, t12, t15, rt, mt⟩ := vf_lr_ord_spec u rfl idx hi a b u5 ua ub
  refine ⟨t, 6 + n, by omega, st1.trans st2, by rw [tpc, ru .x29 (by decide)], t12, t15,
    ru.trans rt (by decide) (by decide), fun x => (mt x).trans (mu x)⟩

/-- Entry at `vf_sib_ord_bgs` (`VF_PC_vf_sib_ord + 12#64`): loads `24(x5)`, checks `< 0` (false for any slot mask `< 2^63`), then runs body + `vf_lr_ord`. -/
theorem vf_sib_ord_spec (s : MachineState) (hpc : s.pc = VF_PC_vf_sib_ord + 12#64) (idx : Nat) (hi : idx < 2 ^ 64)
    (addr : Word) (a b : Node)
    (h5 : s.getReg .x5 = addr) (h25 : s.getReg .x25 = BitVec.ofNat 64 idx) (ha : NodeRegs s .x12 .x13 .x14 a)
    (hacc0 : accessValid addr 8 = true) (hacc8 : accessValid (addr + 8#64) 8 = true) (hacc24 : accessValid (addr + 24#64) 8 = true)
    (hpos : (s.getMem (addr + 24#64)).slt 0#64 = false)
    (hb0 : s.getMem addr ||| (s.getMem (addr + 24#64) &&& nodeLo0 a) = nodeLo0 b)
    (hb1 : s.getMem (addr + 8#64) = nodeLo1 b) (hb2 : nodeHiBit b = 0) :
    ∃ t n, n ≤ 20 ∧ Steps verifyImage s n n t ∧ t.pc = s.getReg .x29 &&& ~~~1#64 ∧
      NodeRegs t .x12 .x13 .x14 (order idx a b).1 ∧ NodeRegs t .x15 .x16 .x17 (order idx a b).2 ∧
      RegsPreserved [.x5, .x7, .x12, .x13, .x14, .x15, .x16, .x17] s t ∧ ∀ x, t.getMem x = s.getMem x := by
  have st1 := symRun_sound sibHtChkSym (by simpa [sibHtChk] using CodeAt.sub codeAt_VF_vf_sib_ord 3 2 (by decide)) s hpc (by
    simp only [Result.obligs, sibHtChkSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h5, and_true]; exact hacc24)
  set u := sibHtChkSym.res.toState s with hu
  have ru : RegsPreserved [.x7] s u := SymState.regsPreserved (by decide) s _
  have mu : ∀ x, u.getMem x = s.getMem x := SymState.memEq_of_nil rfl s _
  have upc : u.pc = VF_PC_vf_sib_ord + 20#64 := by
    simp only [hu, Result.toState_pc, sibHtChkSym.res, E.eval, BinOp.eval, CmpOp.eval, h5, hpos, Bool.false_eq_true, ↓reduceIte]; rfl
  have u7 : u.getReg .x7 = u.getMem (addr + 24#64) := by
    rw [mu]; simp only [hu, Result.toState_getReg, sibHtChkSym.res, RegFile.get, E.eval, BinOp.eval, h5]
  obtain ⟨t, n, hn, st2, tpc, t12, t15, rt, mt⟩ := vf_sib_ord_body_spec u upc idx hi addr a b
    ((ru .x5 (by decide)).trans h5) u7 ((ru .x25 (by decide)).trans h25)
    ⟨(ru .x12 (by decide)).trans ha.1, (ru .x13 (by decide)).trans ha.2.1, (ru .x14 (by decide)).trans ha.2.2⟩
    hacc0 hacc8 (by rw [mu, mu]; exact hb0) (by rw [mu]; exact hb1) hb2
  refine ⟨t, 2 + n, by omega, st1.trans st2, by rw [tpc, ru .x29 (by decide)], t12, t15,
    ru.trans rt (by decide) (by decide), fun x => (mt x).trans (mu x)⟩

/-- Shared tail from `vf_sib_ord_done` (`VF_PC_vf_sib_ord + 36`): sets `x17 = 0`, `x5 = x25` and runs `vf_lr_ord`. -/
theorem vf_sib_ord_done_spec (s : MachineState) (hpc : s.pc = VF_PC_vf_sib_ord + 36#64) (idx : Nat) (hi : idx < 2 ^ 64)
    (a b : Node) (h25 : s.getReg .x25 = BitVec.ofNat 64 idx) (ha : NodeRegs s .x12 .x13 .x14 a)
    (hb0 : s.getReg .x15 = nodeLo0 b) (hb1 : s.getReg .x16 = nodeLo1 b) (hb2 : nodeHiBit b = 0) :
    ∃ t n, n ≤ 14 ∧ Steps verifyImage s n n t ∧ t.pc = s.getReg .x29 &&& ~~~1#64 ∧
      NodeRegs t .x12 .x13 .x14 (order idx a b).1 ∧ NodeRegs t .x15 .x16 .x17 (order idx a b).2 ∧
      RegsPreserved [.x5, .x12, .x13, .x14, .x15, .x16, .x17] s t ∧ ∀ x, t.getMem x = s.getMem x := by
  have st1 := symRun_sound sibDoneSym (CodeAt.sub codeAt_VF_vf_sib_ord 9 2 (by decide)) s hpc
    (by simp [Result.obligs, sibDoneSym.res, Oblig.all])
  set u := sibDoneSym.res.toState s with hu
  have ru : RegsPreserved [.x5, .x17] s u := SymState.regsPreserved (by decide) s _
  have mu : ∀ x, u.getMem x = s.getMem x := SymState.memEq_of_nil rfl s _
  have u5 : u.getReg .x5 = BitVec.ofNat 64 (idx % 2) := by
    rw [← and1 idx hi, ← h25]; rfl
  have ua : NodeRegs u .x12 .x13 .x14 a := ⟨(ru .x12 (by decide)).trans ha.1, (ru .x13 (by decide)).trans ha.2.1, (ru .x14 (by decide)).trans ha.2.2⟩
  have ub : NodeRegs u .x15 .x16 .x17 b := ⟨(ru .x15 (by decide)).trans hb0, (ru .x16 (by decide)).trans hb1,
    by change 0#64 = BitVec.ofNat 64 (nodeHiBit b); rw [hb2]⟩
  obtain ⟨t, n, hn, st2, tpc, t12, t15, rt, mt⟩ := vf_lr_ord_spec u rfl idx hi a b u5 ua ub
  refine ⟨t, 2 + n, by omega, st1.trans st2, by rw [tpc, ru .x29 (by decide)], t12, t15,
    ru.trans rt (by decide) (by decide), fun x => (mt x).trans (mu x)⟩

/-- Entry of `vf_sib_ord` (`[0..4]`): moves `x20/x21/0 -> x12/x13/x14`, loads `x7 = 24(x5)`, and branches to `vf_join_top` iff `x7 < 0`. -/
theorem vf_sib_ht_pre (s : MachineState) (hpc : s.pc = VF_PC_vf_sib_ord) (addr : Word) (a : Node)
    (h5 : s.getReg .x5 = addr)
    (h20 : s.getReg .x20 = nodeLo0 a) (h21 : s.getReg .x21 = nodeLo1 a) (ha2 : nodeHiBit a = 0)
    (hacc24 : accessValid (addr + 24#64) 8 = true) :
    ∃ u, Steps verifyImage s 5 5 u ∧
      u.pc = (if (s.getMem (addr + 24#64)).slt 0#64 then VF_PC_vf_join_top else VF_PC_vf_sib_ord + 20#64) ∧
      u.getReg .x5 = addr ∧ u.getReg .x7 = s.getMem (addr + 24#64) ∧
      NodeRegs u .x12 .x13 .x14 a ∧
      RegsPreserved [.x7, .x12, .x13, .x14] s u ∧ ∀ x, u.getMem x = s.getMem x := by
  have st1 := symRun_sound sibHtPreSym (by simpa [sibHtPre] using CodeAt.sub codeAt_VF_vf_sib_ord 0 3 (by decide)) s hpc
    (by simp [Result.obligs, sibHtPreSym.res, Oblig.all])
  set v := sibHtPreSym.res.toState s with hv
  have rv : RegsPreserved [.x12, .x13, .x14] s v := SymState.regsPreserved (by decide) s _
  have mv : ∀ x, v.getMem x = s.getMem x := SymState.memEq_of_nil rfl s _
  have hv5 : v.getReg .x5 = addr := (rv .x5 (by decide)).trans h5
  have st2 := symRun_sound sibHtChkSym (by simpa [sibHtChk] using CodeAt.sub codeAt_VF_vf_sib_ord 3 2 (by decide)) v rfl (by
    simp only [Result.obligs, sibHtChkSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hv5, and_true]; exact hacc24)
  set u := sibHtChkSym.res.toState v with hu
  have ru : RegsPreserved [.x7] v u := SymState.regsPreserved (by decide) v _
  have mu : ∀ x, u.getMem x = v.getMem x := SymState.memEq_of_nil rfl v _
  refine ⟨u, st1.trans st2, ?_, (ru .x5 (by decide)).trans hv5, ?_,
    ⟨(ru .x12 (by decide)).trans h20, (ru .x13 (by decide)).trans h21,
      (ru .x14 (by decide)).trans (by change 0#64 = BitVec.ofNat 64 (nodeHiBit a); rw [ha2])⟩,
    rv.trans ru (by decide) (by decide), fun x => (mu x).trans (mv x)⟩
  · simp only [hu, Result.toState_pc, sibHtChkSym.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, hv5, mv]
    rfl
  · simp only [hu, Result.toState_getReg, sibHtChkSym.res, RegFile.get, E.eval, BinOp.eval, hv5, mv]

theorem vf_sib_ht_spec (s : MachineState) (hpc : s.pc = VF_PC_vf_sib_ord) (idx : Nat) (hi : idx < 2 ^ 64)
    (addr : Word) (a b : Node)
    (h5 : s.getReg .x5 = addr) (h25 : s.getReg .x25 = BitVec.ofNat 64 idx)
    (h20 : s.getReg .x20 = nodeLo0 a) (h21 : s.getReg .x21 = nodeLo1 a) (ha2 : nodeHiBit a = 0)
    (hacc0 : accessValid addr 8 = true) (hacc8 : accessValid (addr + 8#64) 8 = true) (hacc24 : accessValid (addr + 24#64) 8 = true)
    (hpos : (s.getMem (addr + 24#64)).slt 0#64 = false)
    (hb0 : s.getMem addr ||| (s.getMem (addr + 24#64) &&& nodeLo0 a) = nodeLo0 b)
    (hb1 : s.getMem (addr + 8#64) = nodeLo1 b) (hb2 : nodeHiBit b = 0) :
    ∃ t n, n ≤ 24 ∧ Steps verifyImage s n n t ∧ t.pc = s.getReg .x29 &&& ~~~1#64 ∧
      NodeRegs t .x12 .x13 .x14 (order idx a b).1 ∧ NodeRegs t .x15 .x16 .x17 (order idx a b).2 ∧
      RegsPreserved [.x5, .x7, .x12, .x13, .x14, .x15, .x16, .x17] s t ∧ ∀ x, t.getMem x = s.getMem x := by
  obtain ⟨u, st1, upc, u5, u7, ua, ru, mu⟩ := vf_sib_ht_pre s hpc addr a h5 h20 h21 ha2 hacc24
  simp only [hpos, Bool.false_eq_true, ↓reduceIte] at upc
  obtain ⟨t, n, hn, st2, tpc, t12, t15, rt, mt⟩ :=
    vf_sib_ord_body_spec u upc idx hi addr a b u5 (by rw [mu]; exact u7) ((ru .x25 (by decide)).trans h25) ua hacc0 hacc8
      (by rw [mu, mu]; exact hb0) (by rw [mu]; exact hb1) hb2
  refine ⟨t, 5 + n, by omega, st1.trans st2, by rw [tpc, ru .x29 (by decide)], t12, t15,
    ru.trans rt (by decide) (by decide), fun x => (mt x).trans (mu x)⟩

/-- `hashMergeN_spec` for `verifyImage`, preserving `0x1030#64` and `0x1038#64`. -/
theorem hashMergeN_z56 (s : MachineState) (hpc : s.pc = VF_PC_hash_merge_m) (hgp : s.getReg .x3 = 0x1000#64)
    (hz48 : s.getMem 0x1030#64 = 0#64) (hz56 : s.getMem 0x1038#64 = 0#64)
    (kind layer word1 idx1 idx2 step : Nat) (l r : Node)
    (ha0 : s.getReg .x10 = packHdr0 0 kind layer idx1 idx2 step 0)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 word1)
    (ha2 : s.getReg .x12 = nodeLo0 l) (ha3 : s.getReg .x13 = nodeLo1 l) (ha4 : s.getReg .x14 = BitVec.ofNat 64 (nodeHiBit l))
    (ha5 : s.getReg .x15 = nodeLo0 r) (ha6 : s.getReg .x16 = nodeLo1 r) (ha7 : s.getReg .x17 = BitVec.ofNat 64 (nodeHiBit r)) :
    let q := wireCircuit 1 le_rfl kind layer word1 idx1 idx2 step [l, r]
    SimRun verifyImage s (hQuery q) 16
      (fun t ans c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getMem ADDR_HOUT = ans.extractLsb' 0 64 ∧
        t.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 ∧
        t.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64 ∧
        t.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64 ∧
        t.getMem 0x1038#64 = 0#64 ∧
        RegsPreserved hashMergeMClob s t ∧
        MemEqOutside vfHashBufRange s t ∧
        c = ⟨16, 15 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩) := by
  intro q
  refine (hashMergeN_specV_full codeAt_VF_hash_merge_m s hpc hgp hz48 hz56 kind layer word1 idx1 idx2 step l r
    ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7).conseq le_rfl ?_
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
