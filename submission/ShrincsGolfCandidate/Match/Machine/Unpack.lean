import ShrincsGolfCandidate.Match.Machine.Rod
import ShrincsGolfCandidate.S2795.Machine.DivLimbs
import ShrincsGolfCandidate.Match.Bind2Codec
import ShrincsGolfCandidate.Match.Machine.Iface

section E1UnpackBase

/-! # Lane U: bounded runs, loops, the frame of `unpack_sig`, and its calls -/

namespace ShrincsGolfCandidate.S2769.Machine.UnpackU

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2795 (FracCodec.decode FracCodec.decode_cons FracCodec.decodeChecked)
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafByteSpecs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.DivLimbs

set_option maxRecDepth 8000

/-! ### Bounded runs -/

/-- `verify` runs from `s` to `t` in at most `n` steps and `n` cycles. -/
def Go (n : Nat) (s t : MachineState) : Prop := ∃ k c, k ≤ n ∧ c ≤ n ∧ Steps verifyImage s k c t

theorem Go.refl (s : MachineState) : Go 0 s s := ⟨0, 0, le_rfl, le_rfl, Steps.refl _⟩
theorem Go.trans {a b : Nat} {s t u : MachineState} (h : Go a s t) (h' : Go b t u) : Go (a + b) s u := by
  obtain ⟨k, c, h1, h2, h3⟩ := h
  obtain ⟨k', c', h1', h2', h3'⟩ := h'
  exact ⟨k + k', c + c', by omega, by omega, h3.trans h3'⟩
theorem Go.mono {a b : Nat} {s t : MachineState} (h : Go a s t) (hab : a ≤ b) : Go b s t := by
  obtain ⟨k, c, h1, h2, h3⟩ := h
  exact ⟨k, c, by omega, by omega, h3⟩

/-- A loop of `n` rounds of cost at most `a`. -/
theorem Go.loop {I : Nat → MachineState → Prop} {n a : Nat} (hstep : ∀ i < n, ∀ s, I i s → ∃ t, Go a s t ∧ I (i + 1) t) {s : MachineState} (h0 : I 0 s) :
    ∃ t, Go (n * a) s t ∧ I n t := by
  have : ∀ m ≤ n, ∃ t, Go (m * a) s t ∧ I m t := by
    intro m
    induction m with
    | zero => exact fun _ => ⟨s, (Go.refl s).mono (by omega), h0⟩
    | succ m ih =>
      intro hm
      obtain ⟨t, h1, h2⟩ := ih (by omega)
      obtain ⟨u, h3, h4⟩ := hstep m (by omega) t h2
      exact ⟨u, (h1.trans h3).mono (by rw [Nat.succ_mul]), h4⟩
  exact this n le_rfl

/-- Address of instruction `k` of `unpack_sig`. -/
abbrev PU (k : Nat) : Word := BitVec.ofNat 64 (0x19cc + 4 * k)

theorem codeU (k len : Nat) (h : k + len ≤ 173) : CodeAt verifyImage (PU k) ((CODE_unpack_sig.drop k).take len) := by
  have h1 := CodeAt.sub codeAt_VF_unpack_sig k len h
  have h2 : VF_PC_unpack_sig + BitVec.ofNat 64 (4 * k) = PU k := bv_ofNat_add _ _
  rwa [h2] at h1

theorem go_sym {cfg : Config} {k len fuel : Nat} {r : Result} (hrun : symRun cfg ((CODE_unpack_sig.drop k).take len) (PU k) fuel = some r)
    (n : Nat) (h : k + len ≤ 173) (hn : r.steps ≤ n ∧ r.cycles ≤ n) (s : MachineState) (hpc : s.pc = PU k) (hobl : r.obligs s) : Go n s (r.toState s) :=
  ⟨_, _, hn.1, hn.2, symRun_sound hrun (codeU k len h) s hpc hobl⟩

/-! ### Words -/

theorem onat_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : (BitVec.ofNat 64 a = BitVec.ofNat 64 b) ↔ a = b := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rwa [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at this
  · rintro rfl; rfl

theorem onat_ult {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = decide (a < b) := by
  rw [bv_ult_eq, bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb]

theorem valid8 {a : Nat} (h8 : a % 8 = 0) (hhi : a + 8 ≤ 0x1000000) : accessValid (BitVec.ofNat 64 a) 8 = true := accessValid_of_align8 h8 hhi

/-- Glue a low part and a shifted high part. -/
theorem or_glue {a b k : Nat} (ha : a < 2 ^ k) (hk : k < 64) : BitVec.ofNat 64 a ||| BitVec.ofNat 64 b <<< k = BitVec.ofNat 64 (a + b * 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  have ha' : a < 2 ^ 64 := lt_trans ha (Nat.pow_lt_pow_right (by decide) hk)
  have h1 := nat_lor_eq_add_of_shift (b := b) ha
  have h2 : (BitVec.ofNat 64 b <<< k) = BitVec.ofNat 64 (b * 2 ^ k) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_mul_mod]
  rw [h2, ← BitVec.ofNat_or, ← h1, Nat.shiftLeft_eq]

/-! ### The frame -/

/-- Work memory that `unpack_sig` writes, without its stack. -/
def wrk : List (Nat × Nat) := [(0x1060, 0x10e0), (0x1800, 0x1fc8), (0x2000, 0x30a0)]

/-- What stays true from the prologue to the epilogue: signature, radices, saved return address, frame. -/
structure Fr (s0 : MachineState) (sp : Nat) (sig : Sig) (t : MachineState) : Prop where
  raw : readBuffer t 80 S_BYTES = sig
  ro : ∀ k < 17, t.getMem (BitVec.ofNat 64 (RO_HEAD + 8 * k)) = BitVec.ofNat 64 (smallRad.getD k 0)
  spv : t.getReg .x2 = BitVec.ofNat 64 sp
  ra : t.getMem (BitVec.ofNat 64 sp) = s0.getReg .x1
  gp : t.getReg .x3 = s0.getReg .x3
  tp : t.getReg .x4 = s0.getReg .x4
  mem : MemEqOutside (wrk ++ [(sp, sp + 80)]) s0 t

theorem Fr.next {s0 t u : MachineState} {sp : Nat} {sig : Sig} (h : Fr s0 sp sig t) (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {clob : List Reg}
    (hr : RegsPreserved clob t u) (hc : (Reg.x2 ∉ clob ∧ Reg.x3 ∉ clob ∧ Reg.x4 ∉ clob)) {rs : List (Nat × Nat)} (hm : MemEqOutside rs t u)
    (hrs : ∀ r ∈ rs, 0x1060 ≤ r.1 ∧ r.2 ≤ 0x10e0 ∨ 0x1800 ≤ r.1 ∧ r.2 ≤ 0x1fc8 ∨ 0x2000 ≤ r.1 ∧ r.2 ≤ 0x30a0) : Fr s0 sp sig u where
  raw := by
    rw [← h.raw]
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    rw [readBuffer_getLsbD u 80 S_BYTES b hb, readBuffer_getLsbD t 80 S_BYTES b hb]
    unfold MachineState.getByte
    have hb' : b < 8 * 2756 := hb
    rw [hm _ fun r hr => by
      rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]
      have := hrs r hr; omega]
  ro k hk := by
    rw [← h.ro k hk]
    refine hm _ fun r hr => ?_
    have := hrs r hr
    rw [bv_ofNat_toNat_of_lt (by unfold RO_HEAD; omega)]
    unfold RO_HEAD; omega
  spv := (hr _ hc.1).trans h.spv
  ra := by
    rw [← h.ra]
    refine hm _ fun r hr => ?_
    have := hrs r hr
    rw [bv_ofNat_toNat_of_lt hsp.2]; omega
  gp := (hr _ hc.2.1).trans h.gp
  tp := (hr _ hc.2.2).trans h.tp
  mem a ha := by
    rw [← h.mem a ha]
    refine hm a fun r hr => ?_
    have := hrs r hr
    have h1 := ha (0x1060, 0x10e0) (by simp [wrk])
    have h2 := ha (0x1800, 0x1fc8) (by simp [wrk])
    have h3 := ha (0x2000, 0x30a0) (by simp [wrk])
    omega

/-! ### Bytes of the signature -/

theorem rb_num {t : MachineState} {sig : Sig} (h : readBuffer t 80 S_BYTES = sig) (j n : Nat) (hj : j + n ≤ 2756) :
    (readBuffer t (80 + j) n).toNat = sig.toNat / 2 ^ (8 * j) % 2 ^ (8 * n) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, BitVec.testBit_toNat, BitVec.testBit_toNat]
  by_cases hi : i < 8 * n
  · rw [← h, readBuffer_getLsbD t (80 + j) n i hi, readBuffer_getLsbD t 80 S_BYTES (i + 8 * j) (by show _ < 8 * 2756; omega), decide_eq_true hi, Bool.true_and,
      show 80 + (i + 8 * j) / 8 = 80 + j + i / 8 by omega, show (i + 8 * j) % 8 = i % 8 by omega]
  · rw [BitVec.getLsbD_of_ge _ _ (by omega), decide_eq_false hi, Bool.false_and]

/-- `n` bytes of the signature from byte `j` on. -/
def byt (sig : Sig) (j n : Nat) : Nat := sig.toNat / 2 ^ (8 * j) % 2 ^ (8 * n)
theorem byt_lt (sig : Sig) (j n : Nat) : byt sig j n < 2 ^ (8 * n) := Nat.mod_lt _ (by positivity)

/-! ### Calls -/

theorem call_llb (s : MachineState) (hpc : s.pc = VF_PC_load_le_bytes) (sig : Sig) (hraw : readBuffer s 80 S_BYTES = sig) (p n : Nat)
    (hn1 : 1 ≤ n) (hn8 : n ≤ 8) (hj : 80 ≤ p ∧ p + n ≤ 2836) (h10 : s.getReg .x10 = BitVec.ofNat 64 p) (h11 : s.getReg .x11 = BitVec.ofNat 64 n) :
    ∃ t, Go (5 + 6 * n) s t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x10 = BitVec.ofNat 64 (byt sig (p - 80) n) ∧ RegsPreserved loadLeBytesClob s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨t, h1, h2, h3, h4, h5⟩ := loadLeBytes_spec codeAt_VF_load_le_bytes s hpc (BitVec.ofNat 64 p) n hn1 hn8
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) h10 h11
  refine ⟨t, ⟨_, _, le_rfl, le_rfl, h1⟩, h2, ?_, h4, h5⟩
  rw [h3, bv_ofNat_toNat_of_lt (by omega), byt, ← rb_num hraw (p - 80) n (by omega), show 80 + (p - 80) = p by omega]

theorem call_l15 (s : MachineState) (hpc : s.pc = VF_PC_load_le_15) (sig : Sig) (hraw : readBuffer s 80 S_BYTES = sig) (p : Nat)
    (hj : 80 ≤ p ∧ p + 15 ≤ 2836) (h10 : s.getReg .x10 = BitVec.ofNat 64 p) :
    ∃ t, Go 43 s t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x10 = BitVec.ofNat 64 (byt sig (p - 80) 15 % 2 ^ 64) ∧
      t.getReg .x11 = BitVec.ofNat 64 (byt sig (p - 80) 15 / 2 ^ 64) ∧ RegsPreserved loadLe15Clob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨t, h1, h2, h3, h4, h5, h6⟩ := loadLe15_spec codeAt_VF_load_le_15 s hpc (BitVec.ofNat 64 p)
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) h10
  have hb : (readBuffer s (BitVec.ofNat 64 p).toNat 15).toNat = byt sig (p - 80) 15 := by
    rw [bv_ofNat_toNat_of_lt (by omega), byt, ← rb_num hraw (p - 80) 15 (by omega), show 80 + (p - 80) = p by omega]
  have hlt := byt_lt sig (p - 80) 15
  refine ⟨t, ⟨_, _, le_rfl, le_rfl, h1⟩, h2, ?_, ?_, h5, h6⟩
  · rw [h3]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.extractLsb'_toNat, hb, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
  · rw [h4]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, hb, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega

theorem call_dml (s : MachineState) (hpc : s.pc = VF_PC_divmod_limbs32) (N D : Nat) (hD0 : 0 < D) (hD : D < 2 ^ 32) (hl : LimbsInMem s 40 N)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 D) (h11 : s.getReg .x11 = 40#64) :
    ∃ t, Go 610 s t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x10 = BitVec.ofNat 64 (N % D) ∧ LimbsInMem t 40 (N / D) ∧
      RegsPreserved divmodLimbs32Clob s t ∧ MemEqOutside [(0x1800, 0x1940)] s t := by
  obtain ⟨t, h1, h⟩ := divmodLimbs32_spec codeAt_VF_divmod_limbs32 40 N D (by decide) (by decide) hD0 hD s hpc hl h10 h11
  exact ⟨t, ⟨_, _, by decide, by decide, h1⟩, h⟩

end ShrincsGolfCandidate.S2769.Machine.UnpackU

end E1UnpackBase

section E1UnpackTri

/-! # Lane U: the digits of the mixed-radix number, and the rejection test -/

namespace ShrincsGolfCandidate.S2769.Machine.UnpackU

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2795 (FracCodec.decode FracCodec.decode_cons FracCodec.decodeChecked)
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafByteSpecs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.DivLimbs

set_option maxRecDepth 8000

/-! ### Numbers -/

/-- Product of the first `i` radices. -/
def preRad (i : Nat) : Nat := (smallRad.take i).prod
/-- Digits of `N`. -/
def dig (N i : Nat) : Nat := N / preRad i % smallRad.getD i 0

theorem decode_getD : ∀ (rs : List Nat) (v i : Nat), i < rs.length → (FracCodec.decode rs v).getD i 0 = v / (rs.take i).prod % rs.getD i 0
  | [], _, _, h => absurd h (by simp)
  | r :: rs, v, 0, _ => by simp
  | r :: rs, v, i + 1, h => by
    rw [FracCodec.decode_cons, List.getD_cons_succ, decode_getD rs (v / r) i (by simpa using h), List.take_succ_cons, List.prod_cons, List.getD_cons_succ,
      Nat.div_div_eq_div_mul]

theorem dig_eq (N : Nat) {i : Nat} (h : i < 185) : (FracCodec.decode smallRad N).getD i 0 = dig N i :=
  decode_getD _ _ _ (by rw [smallRad_length]; exact h)

theorem preRad_succ {i : Nat} (h : i < 185) : preRad (i + 1) = preRad i * smallRad.getD i 0 := by
  have h' : i < smallRad.length := by rw [smallRad_length]; exact h
  rw [preRad, preRad, List.take_add_one, List.getElem?_eq_getElem h', Option.toList_some, List.prod_append, List.prod_singleton,
    List.getD_eq_getElem _ _ h']

theorem dig_next (N : Nat) {i : Nat} (h : i < 185) : N / preRad i / smallRad.getD i 0 = N / preRad (i + 1) := by
  rw [preRad_succ h, Nat.div_div_eq_div_mul]

theorem triRad_eq : ∀ k < 56, smallRad.getD (17 + 3 * k) 0 = 135 ∧ smallRad.getD (17 + 3 * k + 1) 0 = 135 ∧ smallRad.getD (17 + 3 * k + 2) 0 = 135 := by
  decide +kernel
theorem headRad_pos : ∀ k < 17, 0 < smallRad.getD k 0 ∧ smallRad.getD k 0 < 2 ^ 32 := by decide +kernel
theorem smallRad_big : 2 ^ 1256 < 2 ^ 32 * smallRad.prod := by decide +kernel
theorem preRad_all : preRad 185 = smallRad.prod := by
  rw [preRad, List.take_of_length_le (by rw [smallRad_length])]

/-- The three digits of one division by `135 ^ 3`. -/
theorem tri_math (N k : Nat) (hk : k < 56) :
    let q := N / preRad (17 + 3 * k) % 2460375
    q % 135 = dig N (17 + 3 * k) ∧ q / 135 % 135 = dig N (17 + 3 * k + 1) ∧ q / 135 / 135 = dig N (17 + 3 * k + 2) ∧
      N / preRad (17 + 3 * k) / 2460375 = N / preRad (17 + 3 * (k + 1)) := by
  intro q
  obtain ⟨e0, e1, e2⟩ := triRad_eq k hk
  have n0 := dig_next N (i := 17 + 3 * k) (by omega)
  have n1 := dig_next N (i := 17 + 3 * k + 1) (by omega)
  have n2 := dig_next N (i := 17 + 3 * k + 2) (by omega)
  rw [e0] at n0; rw [e1] at n1; rw [e2] at n2
  have n3 : preRad (17 + 3 * (k + 1)) = preRad (17 + 3 * k + 2 + 1) := rfl
  rw [dig, dig, dig, e0, e1, e2, n3, ← n2, ← n1, ← n0]
  simp only [q]
  generalize N / preRad (17 + 3 * k) = x
  omega

/-- The program rejects exactly the numbers that the definition rejects: the last quotient fits one limb. -/
theorem reject_iff {N : Nat} (hN : N < 2 ^ 1256) : N / preRad 185 % 2 ^ 32 = 0 ↔ N < smallRad.prod := by
  have hb := smallRad_big
  rw [preRad_all]
  have hp : 0 < smallRad.prod := by omega
  have h2 : N / smallRad.prod < 2 ^ 32 := (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
  rw [Nat.mod_eq_of_lt (by omega), Nat.div_eq_zero_iff]
  omega

/-! ### The triples: 38 to 51 -/

/-- Digits `0 .. k - 1` in memory. -/
def Digs (t : MachineState) (N k : Nat) : Prop := ∀ i < k, t.getMem (BitVec.ofNat 64 (0x1a00 + 8 * i)) = BitVec.ofNat 64 (dig N i)

theorem Digs.keep {t u : MachineState} {N k : Nat} (h : Digs t N k) (hk : k ≤ 185) {rs : List (Nat × Nat)} (hm : MemEqOutside rs t u)
    (hrs : ∀ r ∈ rs, r.2 ≤ 0x1a00 ∨ 0x1a00 + 8 * k ≤ r.1) : Digs u N k := fun i hi => by
  rw [← h i hi]
  refine hm _ fun r hr => ?_
  have := hrs r hr
  rw [bv_ofNat_toNat_of_lt (by omega)]; omega

shrincs_block tC := symRun {} ((CODE_unpack_sig.drop 38).take 4) (PU 38) 9
shrincs_block tD := symRun {} ((CODE_unpack_sig.drop 42).take 10) (PU 42) 19

structure TriI (s0 : MachineState) (sp : Nat) (sig : Sig) (N k : Nat) (t : MachineState) : Prop where
  fr : Fr s0 sp sig t
  pc : t.pc = PU (if k < 56 then 38 else 52)
  s0 : t.getReg .x8 = BitVec.ofNat 64 k
  s1 : t.getReg .x9 = 56#64
  s2 : t.getReg .x18 = BitVec.ofNat 64 (0x1a00 + 8 * (17 + 3 * k))
  s3 : t.getReg .x19 = 0x1a00#64
  s4 : t.getReg .x20 = 135#64
  limbs : LimbsInMem t 40 (N / preRad (17 + 3 * k))
  digs : Digs t N (17 + 3 * k)

theorem tri_post (a p k : Nat) (ha : a < 2 ^ 64) (hk : k < 56) (hp : p = 0x1a00 + 8 * (17 + 3 * k)) (r : Nat) (hr : 0 < r ∧ r < 2 ^ 64) (s : MachineState)
    (hpc : s.pc = PU 42) (h8 : s.getReg .x8 = BitVec.ofNat 64 k) (h9 : s.getReg .x9 = 56#64) (h10 : s.getReg .x10 = BitVec.ofNat 64 a)
    (h18 : s.getReg .x18 = BitVec.ofNat 64 p) (h20 : s.getReg .x20 = BitVec.ofNat 64 r) :
    ∃ t, Go 22 s t ∧ t.pc = PU (if k + 1 < 56 then 38 else 52) ∧ t.getReg .x8 = BitVec.ofNat 64 (k + 1) ∧ t.getReg .x18 = BitVec.ofNat 64 (p + 24) ∧
      RegsPreserved [.x6, .x8, .x10, .x18] s t ∧ MemEqOutside [(p, p + 24)] s t ∧ t.getMem (BitVec.ofNat 64 p) = BitVec.ofNat 64 (a % r) ∧
      t.getMem (BitVec.ofNat 64 (p + 8)) = BitVec.ofNat 64 (a / r % r) ∧ t.getMem (BitVec.ofNat 64 (p + 16)) = BitVec.ofNat 64 (a / r / r) := by
  have hq : a / r < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) ha
  have g := go_sym tD 22 (by decide) (by decide) s hpc (by
    simp only [Result.obligs, tD.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h18, bv_ofNat_add, and_true, BitVec.add_zero]
    refine ⟨valid8 ?_ ?_, valid8 ?_ ?_, valid8 ?_ ?_⟩ <;> omega)
  have hu : (BitVec.ofNat 64 (k + 1)).ult 56#64 = decide (k + 1 < 56) := onat_ult (by omega) (by decide)
  have hmem : ∀ x, (tD.res.toState s).getMem x = if x = BitVec.ofNat 64 (p + 16) then BitVec.ofNat 64 (a / r / r) else
      if x = BitVec.ofNat 64 (p + 8) then BitVec.ofNat 64 (a / r % r) else if x = BitVec.ofNat 64 p then BitVec.ofNat 64 (a % r) else s.getMem x := fun x => by
    simp only [Result.toState_getMem, tD.res, memEval, Addr.eval, E.eval, BinOp.eval, h18, h20, h10, bv_ofNat_add, BitVec.add_zero,
      rv64_divu_ofNat a r ha hr.1 hr.2, rv64_remu_ofNat a r ha hr.1 hr.2, rv64_remu_ofNat (a / r) r hq hr.1 hr.2, rv64_divu_ofNat (a / r) r hq hr.1 hr.2]
  refine ⟨_, g, ?_, ?_, ?_, SymState.regsPreserved (by decide) s _, fun x hx => ?_, ?_, ?_, ?_⟩
  · simp only [Result.toState_pc, tD.res, E.eval, CmpOp.eval, BinOp.eval, h8, h9, bv_ofNat_add, hu]
    by_cases h : k + 1 < 56 <;> simp only [h] <;> rfl
  · simp only [Result.toState_getReg, tD.res, RegFile.get, E.eval, BinOp.eval, h8, bv_ofNat_add]
  · simp only [Result.toState_getReg, tD.res, RegFile.get, E.eval, BinOp.eval, h18, bv_ofNat_add]
  · have := hx _ List.mem_cons_self
    have hne : ∀ j < 24, x ≠ BitVec.ofNat 64 (p + j) := by
      rintro j hj rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega
    rw [hmem, if_neg (hne 16 (by decide)), if_neg (hne 8 (by decide)), if_neg (by simpa using hne 0 (by decide))]
  · rw [hmem, if_neg (by rw [onat_inj] <;> omega), if_neg (by rw [onat_inj] <;> omega), if_pos rfl]
  · rw [hmem, if_neg (by rw [onat_inj] <;> omega), if_pos rfl]
  · rw [hmem, if_pos rfl]

theorem tri_step {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} {N k : Nat} (hk : k < 56) (s : MachineState)
    (h : TriI s0 sp sig N k s) : ∃ t, Go 636 s t ∧ TriI s0 sp sig N (k + 1) t := by
  have hpc := h.pc
  rw [if_pos hk] at hpc
  have g2 := go_sym tC 4 (by decide) (by decide) s hpc (by simp [Result.obligs, tC.res, Oblig.all])
  have k2 : RegsPreserved [.x1, .x10, .x11] s (tC.res.toState s) := SymState.regsPreserved (by decide) s _
  have m2 : ∀ a, (tC.res.toState s).getMem a = s.getMem a := fun a => rfl
  have e1 : (tC.res.toState s).getReg .x1 = PU 42 := rfl
  have e11 : (tC.res.toState s).getReg .x11 = 40#64 := rfl
  have e10 : (tC.res.toState s).getReg .x10 = BitVec.ofNat 64 2460375 := rfl
  have p2 : (tC.res.toState s).pc = VF_PC_divmod_limbs32 := rfl
  generalize tC.res.toState s = t2 at *
  obtain ⟨t3, g3, p3, v3, l3, k3, m3⟩ := call_dml t2 p2 (N / preRad (17 + 3 * k)) _ (by decide) (by decide)
    ⟨h.limbs.1, fun i hi => by rw [m2]; exact h.limbs.2 i hi⟩ e10 e11
  rw [e1] at p3
  obtain ⟨t4, g4, p4, v8, v18, k4, m4, d0, d1, d2⟩ := tri_post _ _ k (lt_trans (Nat.mod_lt _ (by decide)) (by decide)) hk rfl 135 (by decide) t3 p3
    (by rw [k3 _ (by decide), k2 _ (by decide), h.s0]) (by rw [k3 _ (by decide), k2 _ (by decide), h.s1]) v3
    (by rw [k3 _ (by decide), k2 _ (by decide), h.s2]) (by rw [k3 _ (by decide), k2 _ (by decide), h.s4])
  obtain ⟨q0, q1, q2, q3⟩ := tri_math N k hk
  have m13 : MemEqOutside [(0x1800, 0x1940)] s t3 := fun a ha => by rw [m3 a ha, m2]
  have k13 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x28, .x29] s t3 := k2.trans k3 (by decide) (by decide)
  have f3 := h.fr.next hsp k13 (by decide) m13 (by simp)
  refine ⟨t4, ((g2.trans g3).trans g4).mono (by decide), ?_, p4, v8, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine f3.next hsp k4 (by decide) m4 ?_
    simp only [List.mem_singleton, forall_eq]; omega
  · rw [k4 _ (by decide), k13 _ (by decide), h.s1]
  · rw [v18]; congr 1
  · rw [k4 _ (by decide), k13 _ (by decide), h.s3]
  · rw [k4 _ (by decide), k13 _ (by decide), h.s4]
  · rw [← q3]
    refine l3.of_memEqOutside (by decide) m4 ?_
    simp only [List.mem_singleton, forall_eq]; omega
  · have hd : Digs t4 N (17 + 3 * k) := (h.digs.keep (by omega) m13 (by simp)).keep (by omega) m4 (by simp)
    intro i hi
    rcases (show i < 17 + 3 * k ∨ i = 17 + 3 * k ∨ i = 17 + 3 * k + 1 ∨ i = 17 + 3 * k + 2 by omega) with h | rfl | rfl | rfl
    · exact hd i h
    · rw [d0, q0]
    · rw [← q1, ← d1]; congr 2
    · rw [← q2, ← d2]; congr 2

theorem tri_loop {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} {N : Nat} (s : MachineState)
    (h : TriI s0 sp sig N 0 s) : ∃ t, Go 35616 s t ∧ TriI s0 sp sig N 56 t :=
  Go.loop (n := 56) (a := 636) (fun _ hi s hs => tri_step hsp hi s hs) h

end ShrincsGolfCandidate.S2769.Machine.UnpackU

end E1UnpackTri

section E1UnpackHead

/-! # Lane U: prologue, limbs and the first 17 digits (instructions 0 to 37) -/

namespace ShrincsGolfCandidate.S2769.Machine.UnpackU

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2795 (FracCodec.decode FracCodec.decode_cons FracCodec.decodeChecked)
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafByteSpecs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.DivLimbs

set_option maxRecDepth 8000

/-- Part of a run of bytes. -/
theorem byt_sub (sig : Sig) (j m a n : Nat) (h : a + n ≤ m) : byt sig (j + a) n = byt sig j m / 2 ^ (8 * a) % 2 ^ (8 * n) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [byt, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases hi : i < 8 * n
  · rw [decide_eq_true hi, decide_eq_true (by omega : i + 8 * a < 8 * m), Bool.true_and, Bool.true_and, Bool.true_and]
    congr 1; ring
  · simp [hi]

/-- The mixed-radix number. -/
def smallN (sig : Sig) : Nat := byt sig 2599 157
theorem smallN_lt (sig : Sig) : smallN sig < 2 ^ 1256 := byt_lt sig 2599 157

theorem limb_at (sig : Sig) (k : Nat) (hk : k < 39) : byt sig (2599 + 4 * k) 4 = smallN sig / 2 ^ (32 * k) % 2 ^ 32 := by
  rw [byt_sub sig 2599 157 (4 * k) 4 (by omega), smallN, show 8 * (4 * k) = 32 * k by ring]
theorem limb_last (sig : Sig) : byt sig 2755 1 = smallN sig / 2 ^ (32 * 39) % 2 ^ 32 := by
  have h := byt_sub sig 2599 157 156 1 (by decide)
  have hlt : smallN sig / 2 ^ 1248 < 2 ^ 8 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]; exact smallN_lt sig
  rw [show 2755 = 2599 + 156 from rfl, h]
  change smallN sig / 2 ^ 1248 % 2 ^ 8 = smallN sig / 2 ^ 1248 % 2 ^ 32
  rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]

/-! ### Prologue and limbs: 0 to 23 -/

shrincs_block hA := symRun {} ((CODE_unpack_sig.drop 0).take 7) (PU 0) 19
shrincs_block hB := symRun {} ((CODE_unpack_sig.drop 7).take 3) (PU 7) 19
shrincs_block hC := symRun {} ((CODE_unpack_sig.drop 10).take 4) (PU 10) 19
shrincs_block hD := symRun {} ((CODE_unpack_sig.drop 14).take 3) (PU 14) 19
shrincs_block hE := symRun {} ((CODE_unpack_sig.drop 17).take 7) (PU 17) 19

/-- The first `k` limbs are in memory. -/
def Lims (t : MachineState) (N k : Nat) : Prop := ∀ i < k, t.getMem (BitVec.ofNat 64 (0x1800 + 8 * i)) = BitVec.ofNat 64 (N / 2 ^ (32 * i) % 2 ^ 32)

structure LimI (s0 : MachineState) (sp : Nat) (sig : Sig) (k : Nat) (t : MachineState) : Prop where
  fr : Fr s0 sp sig t
  pc : t.pc = PU (if k < 39 then 7 else 14)
  s0 : t.getReg .x8 = BitVec.ofNat 64 (2679 + 4 * k)
  s1 : t.getReg .x9 = BitVec.ofNat 64 (0x1800 + 8 * k)
  s2 : t.getReg .x18 = 0x1938#64
  lims : Lims t (smallN sig) k

/-- A store of one limb extends `Lims`. -/
theorem Lims.store {t u : MachineState} {N k : Nat} (h : Lims t N k) (hk : k < 41)
    (hm : ∀ x, u.getMem x = if x = BitVec.ofNat 64 (0x1800 + 8 * k) then BitVec.ofNat 64 (N / 2 ^ (32 * k) % 2 ^ 32) else t.getMem x) : Lims u N (k + 1) := fun i hi => by
  rw [hm]
  by_cases hik : i = k
  · subst hik; rw [if_pos rfl]
  · rw [if_neg (by rw [onat_inj] <;> omega), h i (by omega)]

theorem store_frame {t u : MachineState} {p : Nat} {v : Word} (hm : ∀ x, u.getMem x = if x = BitVec.ofNat 64 p then v else t.getMem x) (hp : p < 2 ^ 63) :
    MemEqOutside [(p, p + 8)] t u := fun x hx => by
  have := hx _ List.mem_cons_self
  rw [hm, if_neg (by rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega)]

theorem prologue (s : MachineState) (hpc : s.pc = VF_PC_unpack_sig) (sig : Sig) (hro : RodataAt s) (hsig : readBuffer s 80 S_BYTES = sig)
    (hsp : StackOK s 80) (hhi : (s.getReg .x2).toNat ≤ RODATA_LO) :
    ∃ t, Go 7 s t ∧ LimI s ((s.getReg .x2).toNat - 80) sig 0 t := by
  obtain ⟨h8, hlo, -⟩ := hsp
  have hhi' : (s.getReg .x2).toNat ≤ 0xfffa70 := hhi
  have e2 : s.getReg .x2 + 18446744073709551536#64 = BitVec.ofNat 64 ((s.getReg .x2).toNat - 80) := bv_add_neg_imm (k := 80) (by omega)
  generalize hS : (s.getReg .x2).toNat - 80 = sp at *
  have g := go_sym hA 7 (by decide) (by decide) s hpc (by
    simp only [Result.obligs, hA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, e2, and_true]
    exact valid8 (by omega) (by omega))
  have hm : ∀ x, (hA.res.toState s).getMem x = if x = BitVec.ofNat 64 sp then s.getReg .x1 else s.getMem x := fun x => by
    simp only [Result.toState_getMem, hA.res, memEval, Addr.eval, E.eval, e2]
  have hk : RegsPreserved [.x2, .x8, .x9, .x18] s (hA.res.toState s) := SymState.regsPreserved (by decide) s _
  have hf := store_frame hm (by omega)
  refine ⟨_, g, ⟨?_, ?_, ?_, ?_, hk _ (by decide), hk _ (by decide), fun a ha => hf a ?_⟩, rfl, rfl, rfl, rfl, fun i hi => absurd hi (by omega)⟩
  · rw [← hsig]
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    rw [readBuffer_getLsbD _ 80 S_BYTES b hb, readBuffer_getLsbD s 80 S_BYTES b hb]
    unfold MachineState.getByte
    have hb' : b < 8 * 2756 := hb
    rw [hf _ fun r hr => by
      rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]
      rw [List.mem_singleton] at hr; subst hr
      left; show _ < sp; omega]
  · intro k hk
    have e : (roWords.drop 72 |>.take 17).getD k 0 = ((smallRad.take 17).map (BitVec.ofNat 64)).getD k 0 := by rw [roWords_head]
    have e' : ∀ k < 17, (roWords.drop 72 |>.take 17).getD k 0 = roWords.getD (72 + k) 0 ∧
        ((smallRad.take 17).map (BitVec.ofNat 64)).getD k 0 = BitVec.ofNat 64 (smallRad.getD k 0) := by decide +kernel
    rw [(e' k hk).1, (e' k hk).2, ← hro (72 + k) (by omega)] at e
    rw [← e, show RODATA_LO + 8 * (72 + k) = RO_HEAD + 8 * k by unfold RODATA_LO RO_HEAD; omega, hm, if_neg]
    rw [onat_inj (by unfold RO_HEAD; omega) (by omega)]; unfold RO_HEAD; omega
  · simp only [Result.toState_getReg, hA.res, RegFile.get, E.eval, BinOp.eval, e2]
  · rw [hm, if_pos rfl]
  · intro r hr
    rw [List.mem_singleton] at hr; subst hr
    have := ha (sp, sp + 80) (by simp)
    show _ < sp ∨ sp + 8 ≤ _; omega

theorem lim_step {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} {k : Nat} (hk : k < 39) (s : MachineState)
    (h : LimI s0 sp sig k s) : ∃ t, Go 36 s t ∧ LimI s0 sp sig (k + 1) t := by
  have hpc := h.pc
  rw [if_pos hk] at hpc
  have g1 := go_sym hB 3 (by decide) (by decide) s hpc (by simp [Result.obligs, hB.res, Oblig.all])
  have k1 : RegsPreserved [.x1, .x10, .x11] s (hB.res.toState s) := SymState.regsPreserved (by decide) s _
  have m1 : ∀ a, (hB.res.toState s).getMem a = s.getMem a := fun a => rfl
  have f1 := h.fr.next hsp k1 (by decide) (rs := []) (fun a _ => m1 a) (by simp)
  have e1 : (hB.res.toState s).getReg .x1 = PU 10 := rfl
  have e10 : (hB.res.toState s).getReg .x10 = BitVec.ofNat 64 (2679 + 4 * k) := h.s0
  have e11 : (hB.res.toState s).getReg .x11 = BitVec.ofNat 64 4 := rfl
  have p1 : (hB.res.toState s).pc = VF_PC_load_le_bytes := rfl
  generalize hB.res.toState s = t1 at *
  obtain ⟨t2, g2, p2, v2, k2, m2⟩ := call_llb t1 p1 sig f1.raw _ 4 (by decide) (by decide) (by omega) e10 e11
  rw [e1] at p2
  rw [show 2679 + 4 * k - 80 = 2599 + 4 * k by omega, limb_at sig k hk] at v2
  have k12 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x28] s t2 := k1.trans k2 (by decide) (by decide)
  have m12 : ∀ a, t2.getMem a = s.getMem a := fun a => (m2 a).trans (m1 a)
  have h8 := (k12 .x8 (by decide)).trans h.s0
  have h9 := (k12 .x9 (by decide)).trans h.s1
  have h18 := (k12 .x18 (by decide)).trans h.s2
  have g3 := go_sym hC 4 (by decide) (by decide) t2 p2 (by
    simp only [Result.obligs, hC.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h9, BitVec.add_zero, and_true]
    exact valid8 (by omega) (by omega))
  have hm : ∀ x, (hC.res.toState t2).getMem x = if x = BitVec.ofNat 64 (0x1800 + 8 * k) then BitVec.ofNat 64 (smallN sig / 2 ^ (32 * k) % 2 ^ 32) else t2.getMem x :=
    fun x => by simp only [Result.toState_getMem, hC.res, memEval, Addr.eval, E.eval, h9, v2, BitVec.add_zero]
  have k3 : RegsPreserved [.x8, .x9] t2 (hC.res.toState t2) := SymState.regsPreserved (by decide) t2 _
  have hu : (BitVec.ofNat 64 (0x1800 + 8 * k + 8)).ult 0x1938#64 = decide (0x1800 + 8 * k + 8 < 0x1938) := onat_ult (by omega) (by decide)
  refine ⟨_, ((g1.trans g2).trans g3).mono (by decide), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (h.fr.next hsp k12 (by decide) (rs := []) (fun a _ => m12 a) (by simp)).next hsp k3 (by decide) (store_frame hm (by omega)) ?_
    simp only [List.mem_singleton, forall_eq]; omega
  · simp only [Result.toState_pc, hC.res, E.eval, CmpOp.eval, BinOp.eval, h9, h18, bv_ofNat_add, hu]
    by_cases h : k + 1 < 39
    · rw [if_pos h, decide_eq_true (by omega)]; rfl
    · rw [if_neg h, decide_eq_false (by omega)]; rfl
  · simp only [Result.toState_getReg, hC.res, RegFile.get, E.eval, BinOp.eval, h8, bv_ofNat_add]; congr 1
  · simp only [Result.toState_getReg, hC.res, RegFile.get, E.eval, BinOp.eval, h9, bv_ofNat_add]; congr 1
  · exact (k3 _ (by decide)).trans h18
  · exact Lims.store (fun i hi => (m12 _).trans (h.lims i hi)) (by omega) hm

/-! ### The first 17 digits: 24 to 37 -/

shrincs_block hF := symRun {} ((CODE_unpack_sig.drop 24).take 5) (PU 24) 19
shrincs_block hG := symRun {} ((CODE_unpack_sig.drop 29).take 5) (PU 29) 19
shrincs_block hH := symRun {} ((CODE_unpack_sig.drop 34).take 4) (PU 34) 19

structure HeadI (s0 : MachineState) (sp : Nat) (sig : Sig) (N k : Nat) (t : MachineState) : Prop where
  fr : Fr s0 sp sig t
  pc : t.pc = PU (if k < 17 then 24 else 34)
  s0 : t.getReg .x8 = BitVec.ofNat 64 k
  s1 : t.getReg .x9 = 17#64
  s2 : t.getReg .x18 = BitVec.ofNat 64 RO_HEAD
  s3 : t.getReg .x19 = 0x1a00#64
  limbs : LimbsInMem t 40 (N / preRad k)
  digs : Digs t N k

/-- Last limb, constants of the next loop. -/
theorem lim_end {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} (s : MachineState)
    (h : LimI s0 sp sig 39 s) : ∃ t, Go 33 s t ∧ HeadI s0 sp sig (smallN sig) 0 t := by
  have hpc : s.pc = PU 14 := h.pc
  have g1 := go_sym hD 3 (by decide) (by decide) s hpc (by simp [Result.obligs, hD.res, Oblig.all])
  have k1 : RegsPreserved [.x1, .x10, .x11] s (hD.res.toState s) := SymState.regsPreserved (by decide) s _
  have m1 : ∀ a, (hD.res.toState s).getMem a = s.getMem a := fun a => rfl
  have f1 := h.fr.next hsp k1 (by decide) (rs := []) (fun a _ => m1 a) (by simp)
  have e1 : (hD.res.toState s).getReg .x1 = PU 17 := rfl
  have e10 : (hD.res.toState s).getReg .x10 = BitVec.ofNat 64 2835 := h.s0
  have e11 : (hD.res.toState s).getReg .x11 = BitVec.ofNat 64 1 := rfl
  have p1 : (hD.res.toState s).pc = VF_PC_load_le_bytes := rfl
  generalize hD.res.toState s = t1 at *
  obtain ⟨t2, g2, p2, v2, k2, m2⟩ := call_llb t1 p1 sig f1.raw _ 1 (by decide) (by decide) (by omega) e10 e11
  rw [e1] at p2
  rw [show 2835 - 80 = 2755 from rfl, limb_last sig] at v2
  have k12 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x28] s t2 := k1.trans k2 (by decide) (by decide)
  have m12 : ∀ a, t2.getMem a = s.getMem a := fun a => (m2 a).trans (m1 a)
  have h9 : t2.getReg .x9 = 6456#64 := (k12 .x9 (by decide)).trans h.s1
  have g3 := go_sym hE 7 (by decide) (by decide) t2 p2 (by
    simp only [Result.obligs, hE.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h9, and_true]; decide)
  have hm : ∀ x, (hE.res.toState t2).getMem x = if x = BitVec.ofNat 64 (0x1800 + 8 * 39) then BitVec.ofNat 64 (smallN sig / 2 ^ (32 * 39) % 2 ^ 32) else t2.getMem x :=
    fun x => by
      simp only [Result.toState_getMem, hE.res, memEval, Addr.eval, E.eval, h9, v2]
      rfl
  have k3 : RegsPreserved [.x8, .x9, .x18, .x19] t2 (hE.res.toState t2) := SymState.regsPreserved (by decide) t2 _
  have hL : Lims (hE.res.toState t2) (smallN sig) 40 := Lims.store (k := 39) (fun i hi => (m12 _).trans (h.lims i hi)) (by decide) hm
  refine ⟨_, ((g1.trans g2).trans g3).mono (by decide), ?_, rfl, rfl, rfl, rfl, rfl, ?_, fun i hi => absurd hi (by omega)⟩
  · refine (h.fr.next hsp k12 (by decide) (rs := []) (fun a _ => m12 a) (by simp)).next hsp k3 (by decide) (store_frame hm (by decide)) ?_
    simp only [List.mem_singleton, forall_eq]; decide
  · rw [show preRad 0 = 1 from rfl, Nat.div_one]
    refine ⟨lt_trans (smallN_lt sig) (Nat.pow_lt_pow_right (by decide) (by decide)), fun i hi => ?_⟩
    rw [← hL i hi]; congr 1; exact bv_ofNat_add _ _

theorem shl3 (k : Nat) : BitVec.ofNat 64 k <<< ((3#64 : Word).toNat % 64) = BitVec.ofNat 64 (8 * k) := by
  rw [show (3#64 : Word).toNat % 64 = 3 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega

theorem head_step {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} {N k : Nat} (hk : k < 17) (s : MachineState)
    (h : HeadI s0 sp sig N k s) : ∃ t, Go 620 s t ∧ HeadI s0 sp sig N (k + 1) t := by
  have hpc := h.pc
  rw [if_pos hk] at hpc
  have hro := h.fr.ro k hk
  have a1 : s.getReg .x18 + s.getReg .x8 <<< ((3#64 : Word).toNat % 64) = BitVec.ofNat 64 (RO_HEAD + 8 * k) := by
    rw [h.s0, h.s2, shl3, bv_ofNat_add]
  have g1 := go_sym hF 5 (by decide) (by decide) s hpc (by
    simp only [Result.obligs, hF.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, a1, BitVec.add_zero, and_true]
    exact valid8 (by unfold RO_HEAD; omega) (by unfold RO_HEAD; omega))
  have k1 : RegsPreserved [.x1, .x5, .x6, .x10, .x11] s (hF.res.toState s) := SymState.regsPreserved (by decide) s _
  have m1 : ∀ a, (hF.res.toState s).getMem a = s.getMem a := fun a => rfl
  have e1 : (hF.res.toState s).getReg .x1 = PU 29 := rfl
  have e10 : (hF.res.toState s).getReg .x10 = BitVec.ofNat 64 (smallRad.getD k 0) := by
    simp only [Result.toState_getReg, hF.res, RegFile.get, E.eval, BinOp.eval, a1, hro]
  have e11 : (hF.res.toState s).getReg .x11 = 40#64 := rfl
  have p1 : (hF.res.toState s).pc = VF_PC_divmod_limbs32 := rfl
  generalize hF.res.toState s = t1 at *
  obtain ⟨t2, g2, p2, v2, l2, k2, m2⟩ := call_dml t1 p1 (N / preRad k) _ (headRad_pos k hk).1 (headRad_pos k hk).2
    ⟨h.limbs.1, fun i hi => by rw [m1]; exact h.limbs.2 i hi⟩ e10 e11
  rw [e1] at p2
  rw [dig_next N (by omega)] at l2
  have k12 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x28, .x29] s t2 := k1.trans k2 (by decide) (by decide)
  have m12 : MemEqOutside [(0x1800, 0x1940)] s t2 := fun a ha => (m2 a ha).trans (m1 a)
  have h8 := (k12 .x8 (by decide)).trans h.s0
  have h9 := (k12 .x9 (by decide)).trans h.s1
  have h19 := (k12 .x19 (by decide)).trans h.s3
  have a2 : t2.getReg .x19 + t2.getReg .x8 <<< ((3#64 : Word).toNat % 64) = BitVec.ofNat 64 (0x1a00 + 8 * k) := by
    rw [h8, h19, shl3, bv_ofNat_add]
  have g3 := go_sym hG 5 (by decide) (by decide) t2 p2 (by
    simp only [Result.obligs, hG.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, a2, BitVec.add_zero, and_true]
    exact valid8 (by omega) (by omega))
  have hm : ∀ x, (hG.res.toState t2).getMem x = if x = BitVec.ofNat 64 (0x1a00 + 8 * k) then BitVec.ofNat 64 (dig N k) else t2.getMem x :=
    fun x => by simp only [Result.toState_getMem, hG.res, memEval, Addr.eval, E.eval, BinOp.eval, a2, v2, BitVec.add_zero, dig]
  have k3 : RegsPreserved [.x5, .x6, .x8] t2 (hG.res.toState t2) := SymState.regsPreserved (by decide) t2 _
  have m3 := store_frame hm (by omega)
  have hu : (BitVec.ofNat 64 (k + 1)).ult 17#64 = decide (k + 1 < 17) := onat_ult (by omega) (by decide)
  refine ⟨_, ((g1.trans g2).trans g3).mono (by decide), ?_, ?_, ?_, (k3 _ (by decide)).trans h9, (k3 _ (by decide)).trans ((k12 _ (by decide)).trans h.s2),
    (k3 _ (by decide)).trans h19, ?_, fun i hi => ?_⟩
  · refine (h.fr.next hsp k12 (by decide) m12 (by simp)).next hsp k3 (by decide) m3 ?_
    simp only [List.mem_singleton, forall_eq]; omega
  · simp only [Result.toState_pc, hG.res, E.eval, CmpOp.eval, BinOp.eval, h8, h9, bv_ofNat_add, hu]
    by_cases h : k + 1 < 17 <;> simp only [h] <;> rfl
  · simp only [Result.toState_getReg, hG.res, RegFile.get, E.eval, BinOp.eval, h8, bv_ofNat_add]
  · refine l2.of_memEqOutside (by decide) m3 ?_
    simp only [List.mem_singleton, forall_eq]; omega
  · rw [hm]
    by_cases hik : i = k
    · subst hik; rw [if_pos rfl]
    · rw [if_neg (by rw [onat_inj] <;> omega)]
      exact (h.digs.keep (by omega) m12 (by simp)) i (by omega)

theorem head_end {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} {N : Nat} (s : MachineState)
    (h : HeadI s0 sp sig N 17 s) : ∃ t, Go 4 s t ∧ TriI s0 sp sig N 0 t := by
  have hpc : s.pc = PU 34 := h.pc
  have g := go_sym hH 4 (by decide) (by decide) s hpc (by simp [Result.obligs, hH.res, Oblig.all])
  have k1 : RegsPreserved [.x8, .x9, .x18, .x20] s (hH.res.toState s) := SymState.regsPreserved (by decide) s _
  have m1 : ∀ a, (hH.res.toState s).getMem a = s.getMem a := fun a => rfl
  refine ⟨_, g, h.fr.next hsp k1 (by decide) (rs := []) (fun a _ => m1 a) (by simp), rfl, rfl, rfl, ?_, (k1 _ (by decide)).trans h.s3, rfl, h.limbs, h.digs⟩
  simp only [Result.toState_getReg, hH.res, RegFile.get, E.eval, BinOp.eval, h.s3, bv_ofNat_add]

/-- From the entry to the rejection test. -/
theorem digits_run (s : MachineState) (hpc : s.pc = VF_PC_unpack_sig) (sig : Sig) (hro : RodataAt s) (hsig : readBuffer s 80 S_BYTES = sig)
    (hsp : StackOK s 80) (hhi : (s.getReg .x2).toNat ≤ RODATA_LO) :
    ∃ t, Go 47712 s t ∧ TriI s ((s.getReg .x2).toNat - 80) sig (smallN sig) 56 t := by
  have hsp' : 0x200000 ≤ (s.getReg .x2).toNat - 80 ∧ (s.getReg .x2).toNat - 80 < 2 ^ 64 := by
    have := hsp.2.1; have := (s.getReg .x2).isLt; omega
  obtain ⟨t1, g1, i1⟩ := prologue s hpc sig hro hsig hsp hhi
  obtain ⟨t2, g2, i2⟩ := Go.loop (n := 39) (a := 36) (fun _ hi s hs => lim_step hsp' hi s hs) i1
  obtain ⟨t3, g3, i3⟩ := lim_end hsp' t2 i2
  obtain ⟨t4, g4, i4⟩ := Go.loop (n := 17) (a := 620) (fun _ hi s hs => head_step hsp' hi s hs) i3
  obtain ⟨t5, g5, i5⟩ := head_end hsp' t4 i4
  obtain ⟨t6, g6, i6⟩ := tri_loop hsp' t5 i5
  exact ⟨t6, ((((g1.trans g2).trans g3).trans g4).trans g5 |>.trans g6).mono (by decide), i6⟩

end ShrincsGolfCandidate.S2769.Machine.UnpackU

end E1UnpackHead

section E1UnpackSlots

/-! # Lane U: chain values (instructions 101 to 131) -/

namespace ShrincsGolfCandidate.S2769.Machine.UnpackU

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2795 (FracCodec.decode FracCodec.decode_cons FracCodec.decodeChecked)
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafByteSpecs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.DivLimbs

set_option maxRecDepth 8000

/-! ### Digit bounds -/

theorem smallRad_le : ∀ i < 185, 0 < smallRad.getD i 0 ∧ (14 ≤ i → smallRad.getD i 0 ≤ 512) ∧ (16 ≤ i → smallRad.getD i 0 ≤ 155) ∧ smallRad.getD i 0 < 2 ^ 24 := by decide +kernel
theorem dig_lt (N : Nat) {i : Nat} (h : i < 185) : dig N i < smallRad.getD i 0 := Nat.mod_lt _ (smallRad_le i h).1

/-! ### Expected words -/

/-- Bit 120 of slots 128 to 132: those of slots 128, 129 are bits 6, 7 of byte 2,509 (after the stream), the other three are digit 14. -/
def bitT (sig : Sig) (N : Nat) : Nat := dig N 14 * 4 + byt sig 2509 1 / 2 ^ 6
theorem bitT_lt (sig : Sig) (N : Nat) : bitT sig N < 2 ^ 64 := by
  have h2 := dig_lt N (i := 14) (by decide)
  have h3 := (smallRad_le 14 (by decide)).2.1 (by decide)
  have h4 := byt_lt sig 2509 1
  unfold bitT; omega
/-- Word that holds bit 120 of slot `i` as its lowest bit. -/
def bitW (sig : Sig) (N i : Nat) : Nat := if i < 64 then byt sig 2583 8 / 2 ^ i else if i < 128 then byt sig 2591 8 / 2 ^ (i - 64) else bitT sig N / 2 ^ (i - 128)
/-- Second word of slot `i`. -/
def slot1 (sig : Sig) (N i : Nat) : Nat := byt sig (15 * i) 15 / 2 ^ 64 + bitW sig N i % 2 * 2 ^ 56 + dig N (16 + i) * 2 ^ 57
/-- Third word of slot `i`. -/
def slot2 (N i : Nat) : Nat := dig N (16 + i) / 2 ^ 7

/-- Slots `0 .. k - 1` are in memory. -/
def Slots (t : MachineState) (sig : Sig) (N k : Nat) : Prop := ∀ i < k,
  t.getMem (BitVec.ofNat 64 (0x2000 + 32 * i)) = BitVec.ofNat 64 (byt sig (15 * i) 15 % 2 ^ 64) ∧
  t.getMem (BitVec.ofNat 64 (0x2000 + 32 * i + 8)) = BitVec.ofNat 64 (slot1 sig N i) ∧ t.getMem (BitVec.ofNat 64 (0x2000 + 32 * i + 16)) = BitVec.ofNat 64 (slot2 N i)

theorem Slots.keep {t u : MachineState} {sig : Sig} {N k : Nat} (h : Slots t sig N k) (hk : k ≤ 133) {rs : List (Nat × Nat)} (hm : MemEqOutside rs t u)
    (hrs : ∀ r ∈ rs, r.2 ≤ 0x2000 ∨ 0x2000 + 32 * k ≤ r.1) : Slots u sig N k := fun i hi => by
  have key : ∀ j < 24, u.getMem (BitVec.ofNat 64 (0x2000 + 32 * i + j)) = t.getMem (BitVec.ofNat 64 (0x2000 + 32 * i + j)) := fun j hj =>
    hm _ fun r hr => by have := hrs r hr; rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  have h0 := key 0 (by decide)
  rw [Nat.add_zero] at h0
  rw [h0, key 8 (by decide), key 16 (by decide)]
  exact h i hi

/-- Salt and counters are in memory. -/
structure Hd (t : MachineState) (sig : Sig) (N : Nat) : Prop where
  r0 : t.getMem 0x1060#64 = BitVec.ofNat 64 (byt sig 2572 8)
  r1 : t.getMem 0x1068#64 = BitVec.ofNat 64 (byt sig 2580 3 + (sig.extractLsb' 20074 4).toNat * 2 ^ 24)
  ctr : ∀ l < 4, t.getMem (BitVec.ofNat 64 (0x1070 + 8 * l)) = BitVec.ofNat 64 (dig N l)

theorem Hd.keep {t u : MachineState} {sig : Sig} {N : Nat} (h : Hd t sig N) {rs : List (Nat × Nat)} (hm : MemEqOutside rs t u)
    (hrs : ∀ r ∈ rs, 0x1090 ≤ r.1) : Hd u sig N where
  r0 := (hm _ fun r hr => .inl (lt_of_lt_of_le (by decide) (hrs r hr))).trans h.r0
  r1 := (hm _ fun r hr => .inl (lt_of_lt_of_le (by decide) (hrs r hr))).trans h.r1
  ctr l hl := (hm _ fun r hr => by have := hrs r hr; rw [bv_ofNat_toNat_of_lt (by omega)]; omega).trans (h.ctr l hl)

/-! ### One slot -/

structure SlotI (s0 : MachineState) (sp : Nat) (sig : Sig) (N k : Nat) (t : MachineState) : Prop where
  fr : Fr s0 sp sig t
  s0 : t.getReg .x8 = BitVec.ofNat 64 (80 + 15 * k)
  s3 : t.getReg .x19 = 0x1a00#64
  s4 : t.getReg .x20 = BitVec.ofNat 64 (0x2000 + 32 * k)
  digs : Digs t N 185
  slots : Slots t sig N k
  hd : Hd t sig N

theorem SlotI.next {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} {N k : Nat} {s t : MachineState} (h : SlotI s0 sp sig N k s)
    (hk : k < 133) {clob : List Reg} (hr : RegsPreserved clob s t) (hc : (Reg.x2 ∉ clob ∧ Reg.x3 ∉ clob ∧ Reg.x4 ∉ clob) ∧ Reg.x19 ∉ clob)
    (h8 : t.getReg .x8 = BitVec.ofNat 64 (80 + 15 * k + 15)) (h20 : t.getReg .x20 = BitVec.ofNat 64 (0x2000 + 32 * k + 32))
    (hm : MemEqOutside [(0x2000 + 32 * k, 0x2000 + 32 * k + 24)] s t)
    (h0 : t.getMem (BitVec.ofNat 64 (0x2000 + 32 * k)) = BitVec.ofNat 64 (byt sig (15 * k) 15 % 2 ^ 64))
    (h1 : t.getMem (BitVec.ofNat 64 (0x2000 + 32 * k + 8)) = BitVec.ofNat 64 (slot1 sig N k))
    (h2 : t.getMem (BitVec.ofNat 64 (0x2000 + 32 * k + 16)) = BitVec.ofNat 64 (slot2 N k)) : SlotI s0 sp sig N (k + 1) t where
  fr := h.fr.next hsp hr hc.1 hm (by simp only [List.mem_singleton, forall_eq]; omega)
  s0 := by rw [h8]; congr 1
  s3 := (hr _ hc.2).trans h.s3
  s4 := by rw [h20]; congr 1
  digs := h.digs.keep le_rfl hm (by simp only [List.mem_singleton, forall_eq]; omega)
  slots i hi := by
    by_cases hik : i = k
    · subst hik; exact ⟨h0, h1, h2⟩
    · exact (h.slots.keep (by omega) hm (by simp)) i (by omega)
  hd := h.hd.keep hm (by simp only [List.mem_singleton, forall_eq]; omega)

/-- Three stores of one slot. -/
theorem slot_stores {t u : MachineState} {p : Nat} {a b c : Word} (hp : p < 2 ^ 63) (hm : ∀ x, u.getMem x =
      if x = BitVec.ofNat 64 (p + 16) then c else if x = BitVec.ofNat 64 (p + 8) then b else if x = BitVec.ofNat 64 p then a else t.getMem x) :
    MemEqOutside [(p, p + 24)] t u ∧ u.getMem (BitVec.ofNat 64 p) = a ∧ u.getMem (BitVec.ofNat 64 (p + 8)) = b ∧ u.getMem (BitVec.ofNat 64 (p + 16)) = c := by
  refine ⟨fun x hx => ?_, ?_, ?_, ?_⟩
  · have := hx _ List.mem_cons_self
    have hne : ∀ j < 24, x ≠ BitVec.ofNat 64 (p + j) := by
      rintro j hj rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega
    rw [hm, if_neg (hne 16 (by decide)), if_neg (hne 8 (by decide)), if_neg (by simpa using hne 0 (by decide))]
  · rw [hm, if_neg (by rw [onat_inj] <;> omega), if_neg (by rw [onat_inj] <;> omega), if_pos rfl]
  · rw [hm, if_neg (by rw [onat_inj] <;> omega), if_pos rfl]
  · rw [hm, if_pos rfl]

/-! ### Chain values: 101 to 131 -/

shrincs_block cA := symRun {} ((CODE_unpack_sig.drop 101).take 2) (PU 101) 29
shrincs_block cB := symRun {} ((CODE_unpack_sig.drop 103).take 4) (PU 103) 29
shrincs_block cC := symRun {} ((CODE_unpack_sig.drop 107).take 2) (PU 107) 29
shrincs_block cD := symRun {} ((CODE_unpack_sig.drop 109).take 2) (PU 109) 29
shrincs_block cE := symRun {} ((CODE_unpack_sig.drop 111).take 3) (PU 111) 29
shrincs_block cF := symRun {} ((CODE_unpack_sig.drop 114).take 2) (PU 114) 29
shrincs_block cG := symRun {} ((CODE_unpack_sig.drop 116).take 16) (PU 116) 29

structure ChainI (s0 : MachineState) (sp : Nat) (sig : Sig) (N k : Nat) (t : MachineState) : Prop extends SlotI s0 sp sig N k t where
  pc : t.pc = PU (if k < 133 then 101 else 132)
  s1 : t.getReg .x9 = BitVec.ofNat 64 k
  s2 : t.getReg .x18 = 133#64
  s5 : t.getReg .x21 = BitVec.ofNat 64 (bitT sig N)
  s6 : t.getReg .x22 = BitVec.ofNat 64 (byt sig 2583 8)
  s7 : t.getReg .x23 = BitVec.ofNat 64 (byt sig 2591 8)

theorem sub_imm (a k : Nat) (hk : k ≤ a) (ha : a < 2 ^ 64) : BitVec.ofNat 64 a + BitVec.ofNat 64 (2 ^ 64 - k) = BitVec.ofNat 64 (a - k) := by
  rw [bv_add_neg_imm (by rw [bv_ofNat_toNat_of_lt ha]; exact hk), bv_ofNat_toNat_of_lt ha]

theorem srl_num (x k : Nat) (hx : x < 2 ^ 64) (hk : k < 64) : BitVec.ofNat 64 x >>> ((BitVec.ofNat 64 k).toNat % 64) = BitVec.ofNat 64 (x / 2 ^ k) := by
  rw [bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt hk, bv_shr_ofNat_eq _ _ hx]

/-- Choice of the word with bit 120; the first store happens here too. -/
theorem bit_sel (sig : Sig) (N k p : Nat) (a b : Word) (hk : k < 133) (hp : p % 8 = 0 ∧ p < 2 ^ 20) (s : MachineState) (hpc : s.pc = PU 103)
    (h9 : s.getReg .x9 = BitVec.ofNat 64 k) (h10 : s.getReg .x10 = a) (h11 : s.getReg .x11 = b) (h20 : s.getReg .x20 = BitVec.ofNat 64 p)
    (h21 : s.getReg .x21 = BitVec.ofNat 64 (bitT sig N)) (h22 : s.getReg .x22 = BitVec.ofNat 64 (byt sig 2583 8)) (h23 : s.getReg .x23 = BitVec.ofNat 64 (byt sig 2591 8)) :
    ∃ t, Go 9 s t ∧ t.pc = PU 116 ∧ t.getReg .x6 = BitVec.ofNat 64 (bitW sig N k) ∧ t.getReg .x10 = b ∧ RegsPreserved [.x5, .x6, .x7, .x10] s t ∧
      ∀ x, t.getMem x = if x = BitVec.ofNat 64 p then a else s.getMem x := by
  have b6 := byt_lt sig 2583 8
  have b7 := byt_lt sig 2591 8
  have b5 := bitT_lt sig N
  have g1 := go_sym cB 4 (by decide) (by decide) s hpc (by
    simp only [Result.obligs, cB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h20, BitVec.add_zero, and_true]
    exact valid8 hp.1 (by omega))
  have hm : ∀ x, (cB.res.toState s).getMem x = if x = BitVec.ofNat 64 p then a else s.getMem x := fun x => by
    simp only [Result.toState_getMem, cB.res, memEval, Addr.eval, E.eval, h20, h10, BitVec.add_zero]
  have k1 : RegsPreserved [.x5, .x6, .x7, .x10] s (cB.res.toState s) := SymState.regsPreserved (by decide) s _
  have v10 : (cB.res.toState s).getReg .x10 = b := by simp only [Result.toState_getReg, cB.res, RegFile.get, E.eval, BinOp.eval, h11]
  have hu : (BitVec.ofNat 64 k).ult 64#64 = decide (k < 64) := onat_ult (by omega) (by decide)
  have p1 : (cB.res.toState s).pc = PU (if k < 64 then 107 else 109) := by
    simp only [Result.toState_pc, cB.res, E.eval, CmpOp.eval, h9, hu]
    by_cases h : k < 64 <;> simp only [h] <;> rfl
  generalize cB.res.toState s = t1 at *
  have e9 := (k1 .x9 (by decide)).trans h9
  have tr : ∀ {t2 : MachineState}, RegsPreserved [.x5, .x6, .x7] t1 t2 → RegsPreserved [.x5, .x6, .x7, .x10] s t2 ∧ t2.getReg .x10 = b := fun h =>
    ⟨k1.trans h (by decide) (by decide), (h _ (by decide)).trans v10⟩
  by_cases c1 : k < 64
  · rw [if_pos c1] at p1
    have g2 := go_sym cC 2 (by decide) (by decide) t1 p1 (by simp [Result.obligs, cC.res, Oblig.all])
    obtain ⟨k2, w10⟩ := tr (t2 := cC.res.toState t1) (SymState.regsPreserved (by decide) t1 _)
    refine ⟨_, (g1.trans g2).mono (by decide), rfl, ?_, w10, k2, hm⟩
    simp only [Result.toState_getReg, cC.res, RegFile.get, E.eval, BinOp.eval, e9, k1 .x22 (by decide), h22]
    rw [srl_num _ _ b6 c1, bitW, if_pos c1]
  · rw [if_neg c1] at p1
    have g2 := go_sym cD 2 (by decide) (by decide) t1 p1 (by simp [Result.obligs, cD.res, Oblig.all])
    have k2 : RegsPreserved [.x5, .x6, .x7] t1 (cD.res.toState t1) := SymState.regsPreserved (by decide) t1 _
    have m2 : ∀ x, (cD.res.toState t1).getMem x = t1.getMem x := fun x => rfl
    have hu : (BitVec.ofNat 64 k).ult 128#64 = decide (k < 128) := onat_ult (by omega) (by decide)
    have p2 : (cD.res.toState t1).pc = PU (if k < 128 then 111 else 114) := by
      simp only [Result.toState_pc, cD.res, E.eval, CmpOp.eval, e9, hu]
      by_cases h : k < 128 <;> simp only [h] <;> rfl
    generalize cD.res.toState t1 = t2 at *
    have f9 := (k2 .x9 (by decide)).trans e9
    by_cases c2 : k < 128
    · rw [if_pos c2] at p2
      have g3 := go_sym cE 3 (by decide) (by decide) t2 p2 (by simp [Result.obligs, cE.res, Oblig.all])
      have k3 : RegsPreserved [.x5, .x6, .x7] t2 (cE.res.toState t2) := SymState.regsPreserved (by decide) t2 _
      obtain ⟨k4, w10⟩ := tr (k2.trans k3 (fun _ h => h) (fun _ h => h))
      refine ⟨_, ((g1.trans g2).trans g3).mono (by decide), rfl, ?_, w10, k4, fun x => (m2 x).trans (hm x)⟩
      have e := sub_imm k 64 (by omega) (by omega)
      simp only [Result.toState_getReg, cE.res, RegFile.get, E.eval, BinOp.eval, f9, k2 .x23 (by decide), k1 .x23 (by decide), h23]
      rw [show (18446744073709551552#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 64) from rfl, e, srl_num _ _ b7 (by omega), bitW, if_neg c1, if_pos c2]
    · rw [if_neg c2] at p2
      have g3 := go_sym cF 2 (by decide) (by decide) t2 p2 (by simp [Result.obligs, cF.res, Oblig.all])
      have k3 : RegsPreserved [.x5, .x6, .x7] t2 (cF.res.toState t2) := SymState.regsPreserved (by decide) t2 _
      obtain ⟨k4, w10⟩ := tr (k2.trans k3 (fun _ h => h) (fun _ h => h))
      refine ⟨_, ((g1.trans g2).trans g3).mono (by decide), rfl, ?_, w10, k4, fun x => (m2 x).trans (hm x)⟩
      have e := sub_imm k 128 (by omega) (by omega)
      simp only [Result.toState_getReg, cF.res, RegFile.get, E.eval, BinOp.eval, f9, k2 .x21 (by decide), k1 .x21 (by decide), h21]
      rw [show (18446744073709551488#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 128) from rfl, e, srl_num _ _ (by omega) (by omega), bitW, if_neg c1, if_neg c2]

theorem chain_step {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} {N k : Nat} (hk : k < 133) (s : MachineState)
    (h : ChainI s0 sp sig N k s) : ∃ t, Go 70 s t ∧ ChainI s0 sp sig N (k + 1) t := by
  have hpc := h.pc
  rw [if_pos hk] at hpc
  have g1 := go_sym cA 2 (by decide) (by decide) s hpc (by simp [Result.obligs, cA.res, Oblig.all])
  have k1 : RegsPreserved [.x1, .x10] s (cA.res.toState s) := SymState.regsPreserved (by decide) s _
  have m1 : ∀ a, (cA.res.toState s).getMem a = s.getMem a := fun a => rfl
  have f1 := h.fr.next hsp k1 (by decide) (rs := []) (fun a _ => m1 a) (by simp)
  have e1 : (cA.res.toState s).getReg .x1 = PU 103 := rfl
  have e10 : (cA.res.toState s).getReg .x10 = BitVec.ofNat 64 (80 + 15 * k) := h.s0
  have p1 : (cA.res.toState s).pc = VF_PC_load_le_15 := rfl
  generalize cA.res.toState s = t1 at *
  obtain ⟨t2, g2, p2, v2, w2, k2, m2⟩ := call_l15 t1 p1 sig f1.raw _ (by omega) e10
  rw [e1] at p2
  rw [show 80 + 15 * k - 80 = 15 * k by omega] at v2 w2
  have k12 : RegsPreserved [.x1, .x5, .x6, .x10, .x11] s t2 := k1.trans k2 (by decide) (by decide)
  obtain ⟨t3, g3, p3, v6, v10, k3, m3⟩ := bit_sel sig N k (0x2000 + 32 * k) _ _ hk (by omega) t2 p2 ((k12 _ (by decide)).trans h.s1) v2 w2
    ((k12 _ (by decide)).trans h.s4) ((k12 _ (by decide)).trans h.s5) ((k12 _ (by decide)).trans h.s6) ((k12 _ (by decide)).trans h.s7)
  have k13 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11] s t3 := k12.trans k3 (by decide) (by decide)
  have h8 := (k13 .x8 (by decide)).trans h.s0
  have h9 := (k13 .x9 (by decide)).trans h.s1
  have h18 := (k13 .x18 (by decide)).trans h.s2
  have h19 := (k13 .x19 (by decide)).trans h.s3
  have h20 := (k13 .x20 (by decide)).trans h.s4
  have a1 : t3.getReg .x19 + (t3.getReg .x9 + 16#64) <<< ((3#64 : Word).toNat % 64) = BitVec.ofNat 64 (0x1a00 + 8 * (16 + k)) := by
    rw [h9, h19, bv_ofNat_add, shl3, bv_ofNat_add, Nat.add_comm k 16]
  have hd : t3.getMem (BitVec.ofNat 64 (0x1a00 + 8 * (16 + k))) = BitVec.ofNat 64 (dig N (16 + k)) := by
    rw [m3, if_neg (by rw [onat_inj] <;> omega), m2, m1, h.digs _ (by omega)]
  have g4 := go_sym cG 16 (by decide) (by decide) t3 p3 (by
    simp only [Result.obligs, cG.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, a1, h20, bv_ofNat_add, BitVec.add_zero, and_true]
    refine ⟨valid8 ?_ ?_, valid8 ?_ ?_, valid8 ?_ ?_⟩ <;> omega)
  have hL := byt_lt sig (15 * k) 15
  have hD := dig_lt N (i := 16 + k) (by omega)
  have hD' := (smallRad_le (16 + k) (by omega)).2.2.1 (by omega)
  have hA : byt sig (15 * k) 15 / 2 ^ 64 < 2 ^ 56 := by omega
  have eb : BitVec.ofNat 64 (bitW sig N k) &&& 1#64 = BitVec.ofNat 64 (bitW sig N k % 2) := by
    rw [show (1#64 : Word) = BitVec.ofNat 64 (2 ^ 1 - 1) from rfl, bv_and_mask_eq _ 1 (by decide), BitVec.toNat_ofNat]
    congr 1; omega
  have e2 : (BitVec.ofNat 64 (byt sig (15 * k) 15 / 2 ^ 64) ||| BitVec.ofNat 64 (bitW sig N k % 2) <<< 56) ||| BitVec.ofNat 64 (dig N (16 + k)) <<< 57 =
      BitVec.ofNat 64 (slot1 sig N k) := by
    rw [or_glue hA (by decide), or_glue (by omega) (by decide), slot1]
  have e3 : BitVec.ofNat 64 (dig N (16 + k)) >>> 7 = BitVec.ofNat 64 (slot2 N k) := by
    rw [bv_shr_ofNat_eq _ _ (by omega), slot2]
  have m4 : ∀ x, (cG.res.toState t3).getMem x = if x = BitVec.ofNat 64 (0x2000 + 32 * k + 16) then BitVec.ofNat 64 (slot2 N k) else
      if x = BitVec.ofNat 64 (0x2000 + 32 * k + 8) then BitVec.ofNat 64 (slot1 sig N k) else
      if x = BitVec.ofNat 64 (0x2000 + 32 * k) then BitVec.ofNat 64 (byt sig (15 * k) 15 % 2 ^ 64) else s.getMem x := fun x => by
    rw [← m1 x, ← m2 x, ← m3 x, ← e2, ← e3, ← eb]
    simp only [Result.toState_getMem, cG.res, memEval, Addr.eval, E.eval, BinOp.eval, a1, h20, hd, v6, v10, bv_ofNat_add]
    rfl
  obtain ⟨m, q0, q1, q2⟩ := slot_stores (by omega) m4
  have k4 : RegsPreserved [.x6, .x7, .x8, .x9, .x10, .x20, .x28, .x29] t3 (cG.res.toState t3) := SymState.regsPreserved (by decide) t3 _
  have k14 : RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x20, .x28, .x29] s (cG.res.toState t3) := k13.trans k4 (by decide) (by decide)
  have hu : (BitVec.ofNat 64 (k + 1)).ult 133#64 = decide (k + 1 < 133) := onat_ult (by omega) (by decide)
  refine ⟨_, (((g1.trans g2).trans g3).trans g4).mono (by decide), h.toSlotI.next hsp (by omega) k14 (by decide) ?_ ?_ m q0 q1 q2, ?_, ?_,
    (k14 _ (by decide)).trans h.s2, (k14 _ (by decide)).trans h.s5, (k14 _ (by decide)).trans h.s6, (k14 _ (by decide)).trans h.s7⟩
  · simp only [Result.toState_getReg, cG.res, RegFile.get, E.eval, BinOp.eval, h8, bv_ofNat_add]
  · simp only [Result.toState_getReg, cG.res, RegFile.get, E.eval, BinOp.eval, h20, bv_ofNat_add]
  · simp only [Result.toState_pc, cG.res, E.eval, CmpOp.eval, BinOp.eval, h9, h18, bv_ofNat_add, hu]
    by_cases h : k + 1 < 133 <;> simp only [h] <;> rfl
  · simp only [Result.toState_getReg, cG.res, RegFile.get, E.eval, BinOp.eval, h9, bv_ofNat_add]

/-- The loop. -/
theorem slots_run {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} {N : Nat} (s : MachineState)
    (h : ChainI s0 sp sig N 0 s) : ∃ t, Go 9310 s t ∧ ChainI s0 sp sig N 133 t :=
  Go.loop (n := 133) (a := 70) (fun _ hi s hs => chain_step hsp hi s hs) h

end ShrincsGolfCandidate.S2769.Machine.UnpackU

end E1UnpackSlots

section E1UnpackTail

/-! # Lane U: counters, salt, bit words (55 to 100), carried remainders (132 to 168), epilogue -/

namespace ShrincsGolfCandidate.S2769.Machine.UnpackU

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2795 (FracCodec.decode FracCodec.decode_cons FracCodec.decodeChecked)
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafByteSpecs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.DivLimbs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### 55 to 100 -/

shrincs_block eA := symRun {} ((CODE_unpack_sig.drop 55).take 4) (PU 55) 29
shrincs_block eB := symRun {} ((CODE_unpack_sig.drop 59).take 2) (PU 59) 29
shrincs_block eC := symRun {} ((CODE_unpack_sig.drop 61).take 2) (PU 61) 29
shrincs_block eD := symRun {} ((CODE_unpack_sig.drop 63).take 2) (PU 63) 29
shrincs_block eP := symRun {} ((CODE_unpack_sig.drop 65).take 6) (PU 65) 29
shrincs_block eE := symRun {} ((CODE_unpack_sig.drop 71).take 5) (PU 71) 29
shrincs_block eF := symRun {} ((CODE_unpack_sig.drop 76).take 6) (PU 76) 29
shrincs_block eG := symRun {} ((CODE_unpack_sig.drop 82).take 10) (PU 82) 29
shrincs_block eH := symRun {} ((CODE_unpack_sig.drop 92).take 4) (PU 92) 29
shrincs_block eI := symRun {} ((CODE_unpack_sig.drop 96).take 5) (PU 96) 29

/-- Digits, constants and frame between the loops. -/
structure MidI (s0 : MachineState) (sp : Nat) (sig : Sig) (N : Nat) (t : MachineState) : Prop where
  fr : Fr s0 sp sig t
  s3 : t.getReg .x19 = 0x1a00#64
  digs : Digs t N 185

theorem MidI.next {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} {N : Nat} {s t : MachineState} (h : MidI s0 sp sig N s)
    {clob : List Reg} (hr : RegsPreserved clob s t) (hc : (Reg.x2 ∉ clob ∧ Reg.x3 ∉ clob ∧ Reg.x4 ∉ clob) ∧ Reg.x19 ∉ clob)
    {rs : List (Nat × Nat)} (hm : MemEqOutside rs s t) (hrs : ∀ r ∈ rs, 0x1060 ≤ r.1 ∧ r.2 ≤ 0x10e0) : MidI s0 sp sig N t where
  fr := h.fr.next hsp hr hc.1 hm fun r hr => .inl (hrs r hr)
  s3 := (hr _ hc.2).trans h.s3
  digs := h.digs.keep le_rfl hm fun r hr => by have := hrs r hr; omega

/-- Digit `i` loaded at a fixed offset from `s3`. -/
theorem MidI.at {s0 : MachineState} {sp : Nat} {sig : Sig} {N : Nat} {t : MachineState} (h : MidI s0 sp sig N t) (i : Nat) (hi : i < 185) :
    t.getMem (t.getReg .x19 + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 (dig N i) := by
  rw [h.s3, show (0x1a00#64 : Word) = BitVec.ofNat 64 0x1a00 from rfl, bv_ofNat_add, h.digs i hi]

/-- Copy of the four counters. -/
theorem ctr_copy {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} {N : Nat} (s : MachineState) (h : MidI s0 sp sig N s)
    (hpc : s.pc = PU 55) : ∃ t, Go 10 s t ∧ t.pc = PU 65 ∧ MidI s0 sp sig N t ∧ ∀ l < 4, t.getMem (BitVec.ofNat 64 (0x1070 + 8 * l)) = BitVec.ofNat 64 (dig N l) := by
  have v0 : s.getMem (s.getReg .x19) = BitVec.ofNat 64 (dig N 0) := by simpa using h.at 0 (by decide)
  have g1 := go_sym eA 4 (by decide) (by decide) s hpc (by
    simp only [Result.obligs, eA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h.s3, and_true]; decide)
  have m1 : ∀ x, (eA.res.toState s).getMem x = if x = BitVec.ofNat 64 0x1070 then BitVec.ofNat 64 (dig N 0) else s.getMem x := fun x => by
    rw [← v0]; simp only [Result.toState_getMem, eA.res, memEval, Addr.eval, E.eval]; rfl
  have i1 := h.next hsp (SymState.regsPreserved (clob := [.x5, .x6]) (by decide) s _) (by decide) (store_frame m1 (by decide)) (by simp)
  have r1 : (eA.res.toState s).getReg .x5 = 0x1070#64 := rfl
  have p1 : (eA.res.toState s).pc = PU 59 := rfl
  change MidI s0 sp sig N (eA.res.toState s) at i1
  generalize eA.res.toState s = t1 at *
  have v1 := i1.at 1 (by decide)
  have g2 := go_sym eB 2 (by decide) (by decide) t1 p1 (by
    simp only [Result.obligs, eB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, i1.s3, r1, and_true]; decide)
  have m2 : ∀ x, (eB.res.toState t1).getMem x = if x = BitVec.ofNat 64 0x1078 then BitVec.ofNat 64 (dig N 1) else t1.getMem x := fun x => by
    rw [← v1]; simp only [Result.toState_getMem, eB.res, memEval, Addr.eval, E.eval, BinOp.eval, r1]; rfl
  have i2 := i1.next hsp (SymState.regsPreserved (clob := [.x6]) (by decide) t1 _) (by decide) (store_frame m2 (by decide)) (by simp)
  have r2 : (eB.res.toState t1).getReg .x5 = 0x1070#64 := r1
  have p2 : (eB.res.toState t1).pc = PU 61 := rfl
  change MidI s0 sp sig N (eB.res.toState t1) at i2
  generalize eB.res.toState t1 = t2 at *
  have v2 := i2.at 2 (by decide)
  have g3 := go_sym eC 2 (by decide) (by decide) t2 p2 (by
    simp only [Result.obligs, eC.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, i2.s3, r2, and_true]; decide)
  have m3 : ∀ x, (eC.res.toState t2).getMem x = if x = BitVec.ofNat 64 0x1080 then BitVec.ofNat 64 (dig N 2) else t2.getMem x := fun x => by
    rw [← v2]; simp only [Result.toState_getMem, eC.res, memEval, Addr.eval, E.eval, BinOp.eval, r2]; rfl
  have i3 := i2.next hsp (SymState.regsPreserved (clob := [.x6]) (by decide) t2 _) (by decide) (store_frame m3 (by decide)) (by simp)
  have r3 : (eC.res.toState t2).getReg .x5 = 0x1070#64 := r2
  have p3 : (eC.res.toState t2).pc = PU 63 := rfl
  change MidI s0 sp sig N (eC.res.toState t2) at i3
  generalize eC.res.toState t2 = t3 at *
  have v3 := i3.at 3 (by decide)
  have g4 := go_sym eD 2 (by decide) (by decide) t3 p3 (by
    simp only [Result.obligs, eD.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, i3.s3, r3, and_true]; decide)
  have m4 : ∀ x, (eD.res.toState t3).getMem x = if x = BitVec.ofNat 64 0x1088 then BitVec.ofNat 64 (dig N 3) else t3.getMem x := fun x => by
    rw [← v3]; simp only [Result.toState_getMem, eD.res, memEval, Addr.eval, E.eval, BinOp.eval, r3]; rfl
  have i4 := i3.next hsp (SymState.regsPreserved (clob := [.x6]) (by decide) t3 _) (by decide) (store_frame m4 (by decide)) (by simp)
  refine ⟨_, ((g1.trans g2).trans g3).trans g4, rfl, i4, fun l hl => ?_⟩
  rw [m4, m3, m2, m1]
  interval_cases l <;> rfl

/-- Bit 120 of chain-like values 128 to 132, in `s5`: digit 14 shifted up by two, and bits 6, 7 of byte 2,509 (those of values 128, 129, after the stream). -/
theorem bit_load {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} {N : Nat} (s : MachineState) (h : MidI s0 sp sig N s)
    (hpc : s.pc = PU 65) : ∃ t, Go 6 s t ∧ t.pc = PU 71 ∧ MidI s0 sp sig N t ∧ t.getReg .x21 = BitVec.ofNat 64 (bitT sig N) ∧ ∀ a, t.getMem a = s.getMem a := by
  have v := h.at 14 (by decide)
  have e1 : s.getByte (BitVec.ofNat 64 2589) = extractByte (s.getMem 2584#64) 5 := by
    have := getByte_aligned_eq s 2584#64 (by decide) 0 5 (by decide) (by decide)
    simpa using this
  have e2 : (readBuffer s (80 + 2509) 1).toNat = (s.getByte (BitVec.ofNat 64 2589)).toNat := by
    rw [readBuffer_toNat]; simp
  have hB : (extractByte (s.getMem 2584#64) 5).toNat = byt sig 2509 1 := by
    rw [byt, ← e1, ← e2, rb_num h.fr.raw 2509 1 (by decide)]
  have hb : byt sig 2509 1 < 256 := byt_lt sig 2509 1
  have hz : (extractByte (s.getMem 2584#64) 5).zeroExtend 64 >>> 6 = BitVec.ofNat 64 (byt sig 2509 1 / 2 ^ 6) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow, hB]
    simp only [BitVec.toNat_ofNat]; omega
  have g1 := go_sym eP 6 (by decide) (by decide) s hpc (by
    simp only [Result.obligs, eP.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h.s3, and_true]; decide)
  have i1 := h.next hsp (SymState.regsPreserved (clob := [.x5, .x6, .x21]) (by decide) s _) (by decide) (t := eP.res.toState s) (rs := []) (fun a _ => rfl) (by simp)
  refine ⟨_, g1, rfl, i1, ?_, fun a => rfl⟩
  have e : (eP.res.toState s).getReg .x21 = s.getMem (s.getReg .x19 + BitVec.ofNat 64 (8 * 14)) <<< 2 ||| (extractByte (s.getMem 2584#64) 5).zeroExtend 64 >>> 6 := rfl
  rw [e, v, hz, BitVec.or_comm, or_glue (show byt sig 2509 1 / 2 ^ 6 < 2 ^ 2 by omega) (by decide), bitT]
  exact congrArg _ (by omega)

/-- One `load_le_bytes` call seen from the caller. -/
theorem MidI.llb {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} {N : Nat} {s : MachineState} (h : MidI s0 sp sig N s)
    (hpc : s.pc = VF_PC_load_le_bytes) (p n k : Nat) (hn : 1 ≤ n ∧ n ≤ 8) (hj : 80 ≤ p ∧ p + n ≤ 2836) (h1 : s.getReg .x1 = PU k) (hk : PU k &&& ~~~1#64 = PU k)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 p) (h11 : s.getReg .x11 = BitVec.ofNat 64 n) :
    ∃ t, Go 53 s t ∧ t.pc = PU k ∧ t.getReg .x10 = BitVec.ofNat 64 (byt sig (p - 80) n) ∧ MidI s0 sp sig N t ∧ RegsPreserved loadLeBytesClob s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨t, g, p1, v, k1, m⟩ := call_llb s hpc sig h.fr.raw p n hn.1 hn.2 hj h10 h11
  exact ⟨t, g.mono (by omega), by rw [p1, h1, hk], v, h.next hsp k1 (by decide) (rs := []) (fun a _ => m a) (by simp), k1, m⟩

theorem mid_run {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} {N : Nat} (s : MachineState) (h : MidI s0 sp sig N s)
    (hpc : s.pc = PU 55) : ∃ t, Go 258 s t ∧ ChainI s0 sp sig N 0 t := by
  obtain ⟨t00, g00, p00, i00, hc0⟩ := ctr_copy hsp s h hpc
  obtain ⟨t0, g01, p0, i0, a0, m0⟩ := bit_load hsp t00 i00 p00
  have g0 := g00.trans g01
  have hc : ∀ l < 4, t0.getMem (BitVec.ofNat 64 (0x1070 + 8 * l)) = BitVec.ofNat 64 (dig N l) := fun l hl => (m0 _).trans (hc0 l hl)
  -- first 8 bytes of the salt
  have g1 := go_sym eE 5 (by decide) (by decide) t0 p0 (by
    simp [Result.obligs, eE.res, Oblig.all])
  have k1 : RegsPreserved [.x1, .x8, .x10, .x11] t0 (eE.res.toState t0) := SymState.regsPreserved (by decide) t0 _
  have m1 : ∀ a, (eE.res.toState t0).getMem a = t0.getMem a := fun a => rfl
  have i1 := i0.next hsp k1 (by decide) (rs := []) (fun a _ => m1 a) (by simp)
  have a21 : (eE.res.toState t0).getReg .x21 = BitVec.ofNat 64 (bitT sig N) := (k1 _ (by decide)).trans a0
  have a8 : (eE.res.toState t0).getReg .x8 = 2652#64 := rfl
  obtain ⟨t2, g2, p2, v2, i2, k2, m2⟩ := i1.llb hsp rfl 2652 8 76 (by decide) (by decide) rfl (by decide) rfl rfl
  generalize eE.res.toState t0 = t1 at *
  have b21 := (k2 .x21 (by decide)).trans a21
  have b8 := (k2 .x8 (by decide)).trans a8
  -- next 3 bytes
  have g3 := go_sym eF 6 (by decide) (by decide) t2 p2 (by simp [Result.obligs, eF.res, Oblig.all])
  have k3 : RegsPreserved [.x1, .x5, .x10, .x11] t2 (eF.res.toState t2) := SymState.regsPreserved (by decide) t2 _
  have m3 : ∀ x, (eF.res.toState t2).getMem x = if x = BitVec.ofNat 64 0x1060 then BitVec.ofNat 64 (byt sig 2572 8) else t2.getMem x := fun x => by
    simp only [Result.toState_getMem, eF.res, memEval, Addr.eval, E.eval, v2]
  have i3 := i2.next hsp k3 (by decide) (store_frame m3 (by decide)) (by simp)
  have c10 : (eF.res.toState t2).getReg .x10 = BitVec.ofNat 64 2660 := by
    simp only [Result.toState_getReg, eF.res, RegFile.get, E.eval, BinOp.eval, b8]; rfl
  obtain ⟨t4, g4, p4, v4, i4, k4, m4⟩ := i3.llb hsp rfl 2660 3 82 (by decide) (by decide) rfl (by decide) c10 rfl
  have c21 := (k4 .x21 (by decide)).trans ((k3 .x21 (by decide)).trans b21)
  have c8 := (k4 .x8 (by decide)).trans ((k3 .x8 (by decide)).trans b8)
  clear c10
  generalize eF.res.toState t2 = t3 at *
  -- Bits 2 through 5 of byte 2509 carry the four high salt bits.
  have eByte : t4.getByte (BitVec.ofNat 64 2589) = extractByte (t4.getMem 2584#64) 5 := by
    simpa using getByte_aligned_eq t4 2584#64 (by decide) 0 5 (by decide) (by decide)
  have eRead : (readBuffer t4 (80 + 2509) 1).toNat = (t4.getByte (BitVec.ofNat 64 2589)).toNat := by
    rw [readBuffer_toNat]; simp
  have hByte : (extractByte (t4.getMem 2584#64) 5).toNat = byt sig 2509 1 := by
    rw [byt, ← eByte, ← eRead, rb_num i4.fr.raw 2509 1 (by decide)]
  have hext : (sig.extractLsb' 20074 4).toNat = byt sig 2509 1 / 2 ^ 2 % 2 ^ 4 := by
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, byt,
      show 20074 = 8 * 2509 + 2 from rfl, pow_add, ← Nat.div_div_eq_div_mul]
    generalize sig.toNat / 2 ^ (8 * 2509) = z
    omega
  have nib : ((extractByte (t4.getMem 2584#64) 5).zeroExtend 64 >>> 2 &&& 15#64) =
      BitVec.ofNat 64 (sig.extractLsb' 20074 4).toNat := by
    rw [show (15#64 : Word) = BitVec.ofNat 64 (2 ^ 4 - 1) from rfl, bv_and_mask_eq _ 4 (by decide),
      BitVec.toNat_ushiftRight, BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow,
      hByte, hext, Nat.mod_eq_of_lt ((byt_lt sig 2509 1).trans (by decide : 2 ^ (8 * 1) < 2 ^ 64))]
  have e1 := or_glue (b := (sig.extractLsb' 20074 4).toNat) (byt_lt sig 2580 3) (by decide)
  have g5 := go_sym eG 10 (by decide) (by decide) t4 p4 (by
    simp only [Result.obligs, eG.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, and_true])
  have k5 : RegsPreserved [.x1, .x5, .x6, .x10, .x11] t4 (eG.res.toState t4) := SymState.regsPreserved (by decide) t4 _
  have m5 : ∀ x, (eG.res.toState t4).getMem x = if x = BitVec.ofNat 64 0x1068 then BitVec.ofNat 64 (byt sig 2580 3 + (sig.extractLsb' 20074 4).toNat * 2 ^ 24) else t4.getMem x := fun x => by
    rw [← e1, ← nib, ← v4]
    rfl
  have i5 := i4.next hsp k5 (by decide) (store_frame m5 (by decide)) (by simp)
  have d10 : (eG.res.toState t4).getReg .x10 = BitVec.ofNat 64 2663 := by
    simp only [Result.toState_getReg, eG.res, RegFile.get, E.eval, BinOp.eval, c8]; rfl
  obtain ⟨t6, g6, p6, v6, i6, k6, m6⟩ := i5.llb hsp rfl 2663 8 92 (by decide) (by decide) rfl (by decide) d10 rfl
  have d21 := (k6 .x21 (by decide)).trans ((k5 .x21 (by decide)).trans c21)
  have d8 := (k6 .x8 (by decide)).trans ((k5 .x8 (by decide)).trans c8)
  clear d10
  generalize eG.res.toState t4 = t5 at *
  -- the two words of bits
  have g7 := go_sym eH 4 (by decide) (by decide) t6 p6 (by simp [Result.obligs, eH.res, Oblig.all])
  have k7 : RegsPreserved [.x1, .x10, .x11, .x22] t6 (eH.res.toState t6) := SymState.regsPreserved (by decide) t6 _
  have m7 : ∀ a, (eH.res.toState t6).getMem a = t6.getMem a := fun a => rfl
  have i7 := i6.next hsp k7 (by decide) (rs := []) (fun a _ => m7 a) (by simp)
  have e10 : (eH.res.toState t6).getReg .x10 = BitVec.ofNat 64 2671 := by
    simp only [Result.toState_getReg, eH.res, RegFile.get, E.eval, BinOp.eval, d8]; rfl
  have e22 : (eH.res.toState t6).getReg .x22 = BitVec.ofNat 64 (byt sig 2583 8) := by
    simp only [Result.toState_getReg, eH.res, RegFile.get, E.eval, BinOp.eval, v6]
  obtain ⟨t8, g8, p8, v8, i8, k8, m8⟩ := i7.llb hsp rfl 2671 8 96 (by decide) (by decide) rfl (by decide) e10 rfl
  have e21 := (k8 .x21 (by decide)).trans ((k7 .x21 (by decide)).trans d21)
  have f22 := (k8 .x22 (by decide)).trans e22
  clear e10 e22
  generalize eH.res.toState t6 = t7 at *
  have g9 := go_sym eI 5 (by decide) (by decide) t8 p8 (by simp [Result.obligs, eI.res, Oblig.all])
  have k9 : RegsPreserved [.x8, .x9, .x18, .x20, .x23] t8 (eI.res.toState t8) := SymState.regsPreserved (by decide) t8 _
  have m9 : ∀ a, (eI.res.toState t8).getMem a = t8.getMem a := fun a => rfl
  have i9 := i8.next hsp k9 (by decide) (rs := []) (fun a _ => m9 a) (by simp)
  have hm : ∀ x, (eI.res.toState t8).getMem x = if x = BitVec.ofNat 64 0x1068 then BitVec.ofNat 64 (byt sig 2580 3 + (sig.extractLsb' 20074 4).toNat * 2 ^ 24) else
      if x = BitVec.ofNat 64 0x1060 then BitVec.ofNat 64 (byt sig 2572 8) else t0.getMem x := fun x => by
    rw [m9, m8, m7, m6, m5, m4, m3, m2, m1]
  refine ⟨_, ((((((((g0.trans g1).trans g2).trans g3).trans g4).trans g5).trans g6).trans g7).trans g8 |>.trans g9).mono (by decide),
    ⟨i9.fr, rfl, i9.s3, rfl, i9.digs, fun i hi => absurd hi (by omega), ⟨?_, ?_, fun l hl => ?_⟩⟩, rfl, rfl, rfl, (k9 _ (by decide)).trans e21,
    (k9 _ (by decide)).trans f22, ?_⟩
  · rw [hm, if_neg (by decide), if_pos rfl]
  · rw [hm, if_pos rfl]
  · rw [hm, if_neg (by rw [onat_inj] <;> omega), if_neg (by rw [onat_inj] <;> omega), hc l hl]
  · simp only [Result.toState_getReg, eI.res, RegFile.get, E.eval, BinOp.eval, v8]

/-! ### Carried remainders: 132 to 155 -/

shrincs_block rA := symRun {} ((CODE_unpack_sig.drop 132).take 6) (PU 132) 29
shrincs_block rB := symRun {} ((CODE_unpack_sig.drop 138).take 3) (PU 138) 29
shrincs_block rC := symRun {} ((CODE_unpack_sig.drop 141).take 4) (PU 141) 29
shrincs_block rD := symRun {} ((CODE_unpack_sig.drop 145).take 11) (PU 145) 29

/-- Remainders `0 .. k - 1` are in memory. -/
def Cars (t : MachineState) (sig : Sig) (N k : Nat) : Prop := ∀ c < k,
  t.getMem (BitVec.ofNat 64 (0x10a0 + 16 * c)) = BitVec.ofNat 64 (byt sig (2510 + 13 * c) 8) ∧
  t.getMem (BitVec.ofNat 64 (0x10a0 + 16 * c + 8)) = BitVec.ofNat 64 (byt sig (2510 + 13 * c + 8) 5 + dig N (10 + c) * 2 ^ 40)

structure CarI (s0 : MachineState) (sp : Nat) (sig : Sig) (N k : Nat) (t : MachineState) : Prop extends MidI s0 sp sig N t where
  slots : Slots t sig N 133
  hd : Hd t sig N
  pc : t.pc = PU (if k < 4 then 138 else 156)
  s0 : t.getReg .x8 = BitVec.ofNat 64 (2590 + 13 * k)
  s1 : t.getReg .x9 = BitVec.ofNat 64 k
  s2 : t.getReg .x18 = 4#64
  s4 : t.getReg .x20 = BitVec.ofNat 64 (0x10a0 + 16 * k)
  cars : Cars t sig N k

theorem car_start {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} {N : Nat} (s : MachineState)
    (h : ChainI s0 sp sig N 133 s) : ∃ t, Go 6 s t ∧ CarI s0 sp sig N 0 t := by
  have g := go_sym rA 6 (by decide) (by decide) s h.pc (by simp [Result.obligs, rA.res, Oblig.all])
  have k1 : RegsPreserved [.x8, .x9, .x18, .x20] s (rA.res.toState s) := SymState.regsPreserved (by decide) s _
  exact ⟨_, g, ⟨h.fr.next hsp k1 (by decide) (rs := []) (fun a _ => rfl) (by simp), h.s3, h.digs⟩, h.slots, ⟨h.hd.r0, h.hd.r1, h.hd.ctr⟩, rfl, rfl, rfl, rfl, rfl,
    fun c hc => absurd hc (by omega)⟩

theorem car_step {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} {N k : Nat} (hk : k < 4) (s : MachineState)
    (h : CarI s0 sp sig N k s) : ∃ t, Go 124 s t ∧ CarI s0 sp sig N (k + 1) t := by
  have hpc := h.pc
  rw [if_pos hk] at hpc
  have g1 := go_sym rB 3 (by decide) (by decide) s hpc (by simp [Result.obligs, rB.res, Oblig.all])
  have k1 : RegsPreserved [.x1, .x10, .x11] s (rB.res.toState s) := SymState.regsPreserved (by decide) s _
  have m1 : ∀ a, (rB.res.toState s).getMem a = s.getMem a := fun a => rfl
  have i1 := h.toMidI.next hsp k1 (by decide) (rs := []) (fun a _ => m1 a) (by simp)
  obtain ⟨t2, g2, p2, v2, i2, k2, m2⟩ := i1.llb hsp rfl (2590 + 13 * k) 8 141 (by decide) (by omega) rfl (by decide) h.s0 rfl
  generalize rB.res.toState s = t1 at *
  rw [show 2590 + 13 * k - 80 = 2510 + 13 * k by omega] at v2
  have k12 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x28] s t2 := k1.trans k2 (by decide) (by decide)
  have b8 := (k12 .x8 (by decide)).trans h.s0
  have b20 := (k12 .x20 (by decide)).trans h.s4
  have g3 := go_sym rC 4 (by decide) (by decide) t2 p2 (by
    simp only [Result.obligs, rC.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, b20, BitVec.add_zero, and_true]
    exact valid8 (by omega) (by omega))
  have k3 : RegsPreserved [.x1, .x10, .x11] t2 (rC.res.toState t2) := SymState.regsPreserved (by decide) t2 _
  have m3 : ∀ x, (rC.res.toState t2).getMem x = if x = BitVec.ofNat 64 (0x10a0 + 16 * k) then BitVec.ofNat 64 (byt sig (2510 + 13 * k) 8) else t2.getMem x := fun x => by
    simp only [Result.toState_getMem, rC.res, memEval, Addr.eval, E.eval, b20, v2, BitVec.add_zero]
  have i3 := i2.next hsp k3 (by decide) (store_frame m3 (by omega)) (by simp only [List.mem_singleton, forall_eq]; omega)
  have c10 : (rC.res.toState t2).getReg .x10 = BitVec.ofNat 64 (2590 + 13 * k + 8) := by
    simp only [Result.toState_getReg, rC.res, RegFile.get, E.eval, BinOp.eval, b8, bv_ofNat_add]
  obtain ⟨t4, g4, p4, v4, i4, k4, m4⟩ := i3.llb hsp rfl (2590 + 13 * k + 8) 5 145 (by decide) (by omega) rfl (by decide) c10 rfl
  clear c10
  generalize rC.res.toState t2 = t3 at *
  rw [show 2590 + 13 * k + 8 - 80 = 2510 + 13 * k + 8 by omega] at v4
  have k14 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x28] s t4 := (k12.trans k3 (fun _ h => h) (by decide)).trans k4 (fun _ h => h) (by decide)
  have h8 := (k14 .x8 (by decide)).trans h.s0
  have h9 := (k14 .x9 (by decide)).trans h.s1
  have h18 := (k14 .x18 (by decide)).trans h.s2
  have h20 := (k14 .x20 (by decide)).trans h.s4
  have a1 : t4.getReg .x19 + (t4.getReg .x9 + 10#64) <<< ((3#64 : Word).toNat % 64) = BitVec.ofNat 64 (0x1a00 + 8 * (10 + k)) := by
    rw [h9, i4.s3, bv_ofNat_add, shl3, bv_ofNat_add, Nat.add_comm k 10]
  have hd := i4.digs (10 + k) (by omega)
  have g5 := go_sym rD 11 (by decide) (by decide) t4 p4 (by
    simp only [Result.obligs, rD.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, a1, h20, bv_ofNat_add, BitVec.add_zero, and_true]
    refine ⟨valid8 ?_ ?_, valid8 ?_ ?_⟩ <;> omega)
  have e2 : BitVec.ofNat 64 (byt sig (2510 + 13 * k + 8) 5) ||| BitVec.ofNat 64 (dig N (10 + k)) <<< 40 =
      BitVec.ofNat 64 (byt sig (2510 + 13 * k + 8) 5 + dig N (10 + k) * 2 ^ 40) := or_glue (byt_lt sig _ 5) (by decide)
  have m5 : ∀ x, (rD.res.toState t4).getMem x = if x = BitVec.ofNat 64 (0x10a0 + 16 * k + 8) then
      BitVec.ofNat 64 (byt sig (2510 + 13 * k + 8) 5 + dig N (10 + k) * 2 ^ 40) else t4.getMem x := fun x => by
    rw [← e2]
    simp only [Result.toState_getMem, rD.res, memEval, Addr.eval, E.eval, BinOp.eval, a1, h20, hd, v4, bv_ofNat_add]
    rfl
  have k5 : RegsPreserved [.x7, .x8, .x9, .x10, .x20, .x28] t4 (rD.res.toState t4) := SymState.regsPreserved (by decide) t4 _
  have i5 := i4.next hsp k5 (by decide) (store_frame m5 (by omega)) (by simp only [List.mem_singleton, forall_eq]; omega)
  have hm : ∀ x, (rD.res.toState t4).getMem x = if x = BitVec.ofNat 64 (0x10a0 + 16 * k + 8) then
      BitVec.ofNat 64 (byt sig (2510 + 13 * k + 8) 5 + dig N (10 + k) * 2 ^ 40) else
      if x = BitVec.ofNat 64 (0x10a0 + 16 * k) then BitVec.ofNat 64 (byt sig (2510 + 13 * k) 8) else s.getMem x := fun x => by
    rw [m5, m4, m3, m2, m1]
  have hf : MemEqOutside [(0x10a0 + 16 * k, 0x10a0 + 16 * k + 16)] s (rD.res.toState t4) := fun x hx => by
    have := hx _ List.mem_cons_self
    have hne : ∀ j < 16, x ≠ BitVec.ofNat 64 (0x10a0 + 16 * k + j) := by
      rintro j hj rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega
    rw [hm, if_neg (hne 8 (by decide)), if_neg (by simpa using hne 0 (by decide))]
  have hu : (BitVec.ofNat 64 (k + 1)).ult 4#64 = decide (k + 1 < 4) := onat_ult (by omega) (by decide)
  refine ⟨_, ((((g1.trans g2).trans g3).trans g4).trans g5).mono (by decide), i5, h.slots.keep le_rfl hf (by simp only [List.mem_singleton, forall_eq]; omega),
    h.hd.keep hf (by simp only [List.mem_singleton, forall_eq]; omega), ?_, ?_, ?_, (k5 _ (by decide)).trans h18, ?_, fun c hc => ?_⟩
  · simp only [Result.toState_pc, rD.res, E.eval, CmpOp.eval, BinOp.eval, h9, h18, bv_ofNat_add, hu]
    by_cases h : k + 1 < 4 <;> simp only [h] <;> rfl
  · simp only [Result.toState_getReg, rD.res, RegFile.get, E.eval, BinOp.eval, h8, bv_ofNat_add]; congr 1
  · simp only [Result.toState_getReg, rD.res, RegFile.get, E.eval, BinOp.eval, h9, bv_ofNat_add]
  · simp only [Result.toState_getReg, rD.res, RegFile.get, E.eval, BinOp.eval, h20, bv_ofNat_add]; congr 1
  · rw [hm, hm]
    by_cases hck : c = k
    · subst hck
      exact ⟨by rw [if_neg (by rw [onat_inj] <;> omega), if_pos rfl], by rw [if_pos rfl]⟩
    · rw [if_neg (by rw [onat_inj] <;> omega), if_neg (by rw [onat_inj] <;> omega), if_neg (by rw [onat_inj] <;> omega), if_neg (by rw [onat_inj] <;> omega)]
      exact h.cars c (by omega)

/-! ### Top remainder: 156 to 168 -/

shrincs_block uA := symRun {} ((CODE_unpack_sig.drop 156).take 3) (PU 156) 29
shrincs_block uB := symRun {} ((CODE_unpack_sig.drop 159).take 4) (PU 159) 29
shrincs_block uC := symRun {} ((CODE_unpack_sig.drop 163).take 6) (PU 163) 29

theorem top_run {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} {N : Nat} (s : MachineState)
    (h : CarI s0 sp sig N 4 s) : ∃ t, Go 119 s t ∧ t.pc = PU 170 ∧ t.getReg .x10 = 1#64 ∧ MidI s0 sp sig N t ∧ Slots t sig N 133 ∧ Hd t sig N ∧ Cars t sig N 4 ∧
      t.getMem (BitVec.ofNat 64 0x1090) = BitVec.ofNat 64 (byt sig 2562 8) ∧ t.getMem (BitVec.ofNat 64 0x1098) = BitVec.ofNat 64 (byt sig 2570 2 + dig N 9 * 2 ^ 16) := by
  have g1 := go_sym uA 3 (by decide) (by decide) s h.pc (by simp [Result.obligs, uA.res, Oblig.all])
  have k1 : RegsPreserved [.x1, .x10, .x11] s (uA.res.toState s) := SymState.regsPreserved (by decide) s _
  have m1 : ∀ a, (uA.res.toState s).getMem a = s.getMem a := fun a => rfl
  have i1 := h.toMidI.next hsp k1 (by decide) (rs := []) (fun a _ => m1 a) (by simp)
  obtain ⟨t2, g2, p2, v2, i2, k2, m2⟩ := i1.llb hsp rfl 2642 8 159 (by decide) (by decide) rfl (by decide) h.s0 rfl
  generalize uA.res.toState s = t1 at *
  have b8 : t2.getReg .x8 = 2642#64 := (k2 .x8 (by decide)).trans ((k1 .x8 (by decide)).trans h.s0)
  have b20 : t2.getReg .x20 = 0x10e0#64 := (k2 .x20 (by decide)).trans ((k1 .x20 (by decide)).trans h.s4)
  have g3 := go_sym uB 4 (by decide) (by decide) t2 p2 (by
    simp only [Result.obligs, uB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, b20, and_true]; decide)
  have k3 : RegsPreserved [.x1, .x10, .x11] t2 (uB.res.toState t2) := SymState.regsPreserved (by decide) t2 _
  have m3 : ∀ x, (uB.res.toState t2).getMem x = if x = BitVec.ofNat 64 0x1090 then BitVec.ofNat 64 (byt sig 2562 8) else t2.getMem x := fun x => by
    simp only [Result.toState_getMem, uB.res, memEval, Addr.eval, E.eval, b20, v2]; rfl
  have i3 := i2.next hsp k3 (by decide) (store_frame m3 (by decide)) (by simp)
  have c10 : (uB.res.toState t2).getReg .x10 = BitVec.ofNat 64 2650 := by
    simp only [Result.toState_getReg, uB.res, RegFile.get, E.eval, BinOp.eval, b8]; rfl
  obtain ⟨t4, g4, p4, v4, i4, k4, m4⟩ := i3.llb hsp rfl 2650 2 163 (by decide) (by decide) rfl (by decide) c10 rfl
  have c20 := (k4 .x20 (by decide)).trans ((k3 .x20 (by decide)).trans b20)
  clear c10
  generalize uB.res.toState t2 = t3 at *
  have v9 := i4.at 9 (by decide)
  have g5 := go_sym uC 6 (by decide) (by decide) t4 p4 (by
    simp only [Result.obligs, uC.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, i4.s3, c20, and_true]; decide)
  have e1 : BitVec.ofNat 64 (byt sig 2570 2) ||| BitVec.ofNat 64 (dig N 9) <<< 16 = BitVec.ofNat 64 (byt sig 2570 2 + dig N 9 * 2 ^ 16) := or_glue (byt_lt sig _ 2) (by decide)
  have m5 : ∀ x, (uC.res.toState t4).getMem x = if x = BitVec.ofNat 64 0x1098 then BitVec.ofNat 64 (byt sig 2570 2 + dig N 9 * 2 ^ 16) else t4.getMem x := fun x => by
    rw [← e1, ← v9]
    simp only [Result.toState_getMem, uC.res, memEval, Addr.eval, E.eval, BinOp.eval, c20, v4]; rfl
  have k5 : RegsPreserved [.x10, .x28] t4 (uC.res.toState t4) := SymState.regsPreserved (by decide) t4 _
  have i5 := i4.next hsp k5 (by decide) (store_frame m5 (by decide)) (by simp)
  have hm : ∀ x, (uC.res.toState t4).getMem x = if x = BitVec.ofNat 64 0x1098 then BitVec.ofNat 64 (byt sig 2570 2 + dig N 9 * 2 ^ 16) else
      if x = BitVec.ofNat 64 0x1090 then BitVec.ofNat 64 (byt sig 2562 8) else s.getMem x := fun x => by
    rw [m5, m4, m3, m2, m1]
  have hf : MemEqOutside [(0x1090, 0x10a0)] s (uC.res.toState t4) := fun x hx => by
    have := hx _ List.mem_cons_self
    rw [hm, if_neg (by rintro rfl; revert this; decide), if_neg (by rintro rfl; revert this; decide)]
  refine ⟨_, ((((g1.trans g2).trans g3).trans g4).trans g5).mono (by decide), rfl, rfl, i5, h.slots.keep le_rfl hf (by simp), h.hd.keep hf (by simp), fun c hc => ?_, ?_, ?_⟩
  · rw [hm, hm, if_neg (by rw [onat_inj] <;> omega), if_neg (by rw [onat_inj] <;> omega), if_neg (by rw [onat_inj] <;> omega), if_neg (by rw [onat_inj] <;> omega)]
    exact h.cars c hc
  · rw [hm, if_neg (by decide), if_pos rfl]
  · rw [hm, if_pos rfl]

/-! ### Test and epilogue -/

shrincs_block zA := symRun {} ((CODE_unpack_sig.drop 52).take 3) (PU 52) 29
shrincs_block zC := symRun {} ((CODE_unpack_sig.drop 169).take 1) (PU 169) 29
shrincs_block zD := symRun {} ((CODE_unpack_sig.drop 170).take 3) (PU 170) 29

/-- The test reads limb 0, which is 0 exactly when the number is below the product of the radices. -/
theorem test_run {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} (s : MachineState) (h : TriI s0 sp sig (smallN sig) 56 s) :
    ∃ t, Go 3 s t ∧ t.pc = PU (if smallN sig < smallRad.prod then 55 else 169) ∧ MidI s0 sp sig (smallN sig) t := by
  have g := go_sym zA 3 (by decide) (by decide) s h.pc (by simp [Result.obligs, zA.res, Oblig.all])
  have k1 : RegsPreserved [.x5, .x6] s (zA.res.toState s) := SymState.regsPreserved (by decide) s _
  have hl : s.getMem 0x1800#64 = BitVec.ofNat 64 (smallN sig / preRad 185 % 2 ^ 32) := by simpa using h.limbs.2 0 (by decide)
  refine ⟨_, g, ?_, h.fr.next hsp k1 (by decide) (rs := []) (fun a _ => rfl) (by simp), (k1 _ (by decide)).trans h.s3, h.digs⟩
  simp only [Result.toState_pc, zA.res, E.eval, CmpOp.eval, hl]
  have hz : (BitVec.ofNat 64 (smallN sig / preRad 185 % 2 ^ 32) = 0#64) ↔ smallN sig < smallRad.prod := by
    rw [← reject_iff (smallN_lt sig)]
    exact onat_inj (lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (by decide)
  by_cases hc : smallN sig < smallRad.prod
  · rw [if_pos hc, hz.2 hc]; rfl
  · rw [if_neg hc, if_pos (by simpa [bne_iff_ne] using fun e => hc (hz.1 e))]

/-- Epilogue. -/
theorem ret_run {s : MachineState} (hsp : StackOK s 80) (hhi : (s.getReg .x2).toNat ≤ RODATA_LO) {sig : Sig} (t : MachineState)
    (h : Fr s ((s.getReg .x2).toNat - 80) sig t) (hpc : t.pc = PU 170) :
    ∃ u, Go 3 t u ∧ u.getReg .x10 = t.getReg .x10 ∧ (∀ a, u.getMem a = t.getMem a) ∧
      Ret s u allClob [(0x1060, 0x10e0), (0x1800, 0x1fc8), (0x2000, 0x30a0), stk s 80] := by
  obtain ⟨h8, hlo, -⟩ := hsp
  have hhi' : (s.getReg .x2).toNat ≤ 0xfffa70 := hhi
  have g := go_sym zD 3 (by decide) (by decide) t hpc (by
    simp only [Result.obligs, zD.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h.spv, BitVec.add_zero, and_true]
    exact valid8 (by omega) (by omega))
  refine ⟨_, g, rfl, fun a => rfl, ?_, fun r hr => ?_, fun a ha => ?_⟩
  · simp only [Result.toState_pc, zD.res, E.eval, BinOp.eval, h.spv, h.ra]; rfl
  · have e2 : (zD.res.toState t).getReg .x2 = s.getReg .x2 := by
      simp only [Result.toState_getReg, zD.res, RegFile.get, E.eval, BinOp.eval, h.spv]
      exact bv_sub_add_cancel_nat (by omega)
    cases r <;> first | exact absurd (by decide) hr | exact e2 | exact h.gp | exact h.tp | rfl
  · refine h.mem a fun r hr => ?_
    simp only [wrk, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ha _ (by simp)
    · exact ha _ (by simp)
    · exact ha _ (by simp)
    · have := ha (stk s 80) (by simp)
      simp only [stk] at this
      show _ < (s.getReg .x2).toNat - 80 ∨ (s.getReg .x2).toNat - 80 + 80 ≤ _; omega

end ShrincsGolfCandidate.S2769.Machine.UnpackU

end E1UnpackTail

section E1UnpackSig

/-! # Lane U: the words in memory are the decoded signature -/

namespace ShrincsGolfCandidate.S2769.Machine.UnpackU

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2795 (FracCodec.decode FracCodec.decode_cons FracCodec.decodeChecked)
open ShrincsGolfCandidate.S2769.Bind2 (offs off_bit chainN bitN carryN topN saltN asm chainLike_succ asm_carried)
open ShrincsGolfCandidate.S2795.Machine.Img (ADDR_CARRY)
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafByteSpecs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.DivLimbs

set_option maxRecDepth 8000

/-! ### Fields as runs of bytes -/

theorem ext_num (sig : Sig) (s w : Nat) : (sig.extractLsb' s w).toNat = sig.toNat / 2 ^ s % 2 ^ w := by
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

theorem small_ext (sig : Sig) : (sig.extractLsb' OFF_SMALL (8 * SMALL_BYTES)).toNat = smallN sig := ext_num _ _ _
theorem lo_ext (sig : Sig) (i : Nat) : (sig.extractLsb' (120 * i) 120).toNat = byt sig (15 * i) 15 := by
  rw [ext_num, byt, show 8 * (15 * i) = 120 * i by ring]
theorem carry_ext (sig : Sig) (c : Nat) : (sig.extractLsb' (OFF_CARRY + 104 * c) 104).toNat = byt sig (2510 + 13 * c) 13 := by
  rw [ext_num, byt, show OFF_CARRY + 104 * c = 8 * (2510 + 13 * c) by rw [offs.2.2.1]; ring]
theorem top_ext (sig : Sig) : (sig.extractLsb' OFF_TOP 80).toNat = byt sig 2562 10 := ext_num _ _ _
theorem salt_ext (sig : Sig) : (sig.extractLsb' OFF_SALT 88).toNat = byt sig 2572 11 := ext_num _ _ _

/-- A signature bit in a run of bytes. -/
theorem byt_bit (sig : Sig) (j n i : Nat) (hi : i < 8 * n) : (byt sig j n).testBit i = sig.getLsbD (8 * j + i) := by
  rw [byt, Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and, Nat.testBit_div_two_pow, ← BitVec.testBit_toNat, Nat.add_comm]

theorem bit_ext (sig : Sig) (N i : Nat) (hi : i < 133) : bitN sig (FracCodec.decode smallRad N) i = decide (bitW sig N i % 2 = 1) := by
  have o := offs.2.2.2.2.2.1
  unfold bitN bitW
  by_cases h1 : i < 64
  · rw [if_pos (by omega), if_pos h1, ← Nat.testBit_eq_decide_div_mod_eq, byt_bit _ _ _ _ (by omega), o]
  by_cases h2 : i < 128
  · rw [if_pos h2, if_neg h1, if_pos h2, ← Nat.testBit_eq_decide_div_mod_eq, byt_bit _ _ _ _ (by omega), o]
    congr 1; omega
  rw [if_neg h2, if_neg h1, if_neg h2, ← Nat.testBit_eq_decide_div_mod_eq, bitT, dig_eq N (by decide)]
  have hx : byt sig 2509 1 / 2 ^ 6 < 4 := by have := byt_lt sig 2509 1; omega
  by_cases h3 : i < 130
  · have hm : ∀ j < 2, (dig N 14 * 4 + byt sig 2509 1 / 2 ^ 6).testBit j = (byt sig 2509 1 / 2 ^ 6).testBit j := by
      intro j hj
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      interval_cases j <;> exact decide_eq_decide.2 ⟨fun _ => by omega, fun _ => by omega⟩
    rw [if_pos h3, hm _ (by omega), Nat.testBit_div_two_pow, byt_bit _ _ _ _ (by omega)]
    have := off_bit
    congr 1; omega
  · rw [if_neg h3, show i - 128 = (i - 130) + 2 by omega, ← Nat.testBit_div_two_pow,
      show (dig N 14 * 4 + byt sig 2509 1 / 2 ^ 6) / 2 ^ 2 = dig N 14 by omega]

/-! ### Nodes -/

theorem node_words {x : Nat} (hx : x < 2 ^ 129) : nodeLo0 (BitVec.ofNat 129 x) = BitVec.ofNat 64 (x % 2 ^ 64) ∧
    nodeLo1 (BitVec.ofNat 129 x) = BitVec.ofNat 64 (x / 2 ^ 64) ∧ nodeHiBit (BitVec.ofNat 129 x) = x / 2 ^ 128 := by
  have e : (BitVec.ofNat 129 x).toNat = x := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [nodeLo0, BitVec.extractLsb'_toNat, e, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
  · apply BitVec.eq_of_toNat_eq
    rw [nodeLo1, BitVec.extractLsb'_toNat, e, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  · rw [nodeHiBit, ← BitVec.testBit_toNat, e, Nat.testBit_eq_decide_div_mod_eq]
    simp only [decide_eq_true_eq]
    split <;> omega

theorem slot_addr (i : Nat) : BitVec.ofNat 64 (slotA i) = BitVec.ofNat 64 (0x2000 + 32 * i) := rfl

/-- Slot `i` holds the number `x`. -/
theorem node_of_slot {t : MachineState} {sig : Sig} {N i x : Nat} (h : Slots t sig N 133) (hi : i < 133) (hx : x < 2 ^ 129)
    (h0 : x % 2 ^ 64 = byt sig (15 * i) 15 % 2 ^ 64) (h1 : x / 2 ^ 64 % 2 ^ 64 = slot1 sig N i % 2 ^ 64) (h2 : x / 2 ^ 128 = slot2 N i) :
    NodeAt t (BitVec.ofNat 64 (0x2000 + 32 * i)) (BitVec.ofNat 129 x) := by
  obtain ⟨w0, w1, w2⟩ := h i hi
  obtain ⟨n0, n1, n2⟩ := node_words hx
  refine ⟨by rw [w0, n0, h0], ?_, ?_⟩
  · rw [bv_ofNat_add, w1, n1]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, h1]
  · rw [bv_ofNat_add, w2, n2, h2]

theorem chain_at {t : MachineState} {sig : Sig} {N i : Nat} (h : Slots t sig N 133) (hi : i < 133) :
    NodeAt t (BitVec.ofNat 64 (slotA i)) (chainN sig (FracCodec.decode smallRad N) i) := by
  have hD := dig_lt N (i := 16 + i) (by omega)
  have hD' := (smallRad_le (16 + i) (by omega)).2.2.1 (by omega)
  have hL := byt_lt sig (15 * i) 15
  have e : (if bitN sig (FracCodec.decode smallRad N) i then 2 ^ 120 else 0) = bitW sig N i % 2 * 2 ^ 120 := by
    rw [bit_ext sig N i hi]
    simp only [decide_eq_true_eq]
    split <;> omega
  rw [chainN, e, lo_ext, dig_eq N (by omega)]
  have hB : bitW sig N i % 2 < 2 := Nat.mod_lt _ (by decide)
  refine node_of_slot h (by omega) ?_ ?_ ?_ ?_
  all_goals try simp only [slot1, slot2]
  all_goals generalize bitW sig N i % 2 = B at *
  all_goals omega

/-! ### The parsed signature -/

theorem asm_chain (sig : Sig) (ds : List Nat) {i : Nat} (h : i < 133) : (asm sig ds).chainLike i = chainN sig ds i := by
  rcases i with _ | i
  · rfl
  · have := chainLike_succ (asm sig ds) ⟨i, by show i < 132; omega⟩
    rw [Nat.add_comm i 1]; exact this

theorem sig_in_mem {t : MachineState} {sig : Sig} {N : Nat} (hd : Digs t N 185) (hs : Slots t sig N 133) (hh : Hd t sig N) (hc : Cars t sig N 4)
    (u0 : t.getMem (BitVec.ofNat 64 0x1090) = BitVec.ofNat 64 (byt sig 2562 8))
    (u1 : t.getMem (BitVec.ofNat 64 0x1098) = BitVec.ofNat 64 (byt sig 2570 2 + dig N 9 * 2 ^ 16)) : SigInMem t (asm sig (FracCodec.decode smallRad N)) := by
  have b88 := byt_lt sig 2572 11
  have d10 := (sig.extractLsb' 20074 4).isLt
  have er : (asm sig (FracCodec.decode smallRad N)).r.toNat = byt sig 2572 11 + (sig.extractLsb' 20074 4).toNat * 2 ^ 88 := by
    show (saltN sig (FracCodec.decode smallRad N)).toNat = _
    rw [saltN, salt_ext, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    show _ < 2 ^ SALT_BITS; simp only [SALT_BITS, SALT_LO] at *; omega
  have s0 := byt_sub sig 2572 11 0 8 (by decide)
  have s1 := byt_sub sig 2572 11 8 3 (by decide)
  refine ⟨?_, ?_, fun l => ?_, ?_, fun c hc4 => ?_, fun i hi => ?_, fun i hi => ?_, fun j => ?_⟩
  · refine hh.r0.trans (BitVec.eq_of_toNat_eq ?_)
    rw [BitVec.extractLsb'_toNat, er, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, s0]; omega
  · refine hh.r1.trans (BitVec.eq_of_toNat_eq ?_)
    conv_rhs => rw [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, er, Nat.shiftRight_eq_div_pow]
    rw [BitVec.toNat_ofNat, s1]
    simp only [SALT_BITS, SALT_HI] at *
    omega
  · have e : (asm sig (FracCodec.decode smallRad N)).ctr l = dig N l.val := dig_eq N (by omega)
    rw [e, ← hh.ctr l.val l.isLt]; congr 1; exact bv_ofNat_add _ _
  · have b := byt_lt sig 2562 10
    have t0 := byt_sub sig 2562 10 0 8 (by decide)
    have t1 := byt_sub sig 2562 10 8 2 (by decide)
    have e : (asm sig (FracCodec.decode smallRad N)).authTopRem = byt sig 2562 10 + dig N 9 * 2 ^ 80 := by
      show topN sig (FracCodec.decode smallRad N) = _
      rw [topN, top_ext, dig_eq N (by decide)]
    rw [e]
    refine ⟨u0.trans (BitVec.eq_of_toNat_eq ?_), u1.trans ?_⟩
    · rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, t0]; omega
    · rw [t1]; congr 1; omega
  · have e : ADDR_CARRY + BitVec.ofNat 64 (16 * (c + 1)) = BitVec.ofNat 64 (0x10a0 + 16 * c) := by
      rw [show ADDR_CARRY = BitVec.ofNat 64 0x1090 from rfl, bv_ofNat_add]; congr 1; omega
    obtain ⟨h0, h1⟩ := hc c hc4
    have b := byt_lt sig (2510 + 13 * c) 13
    have t0 := byt_sub sig (2510 + 13 * c) 13 0 8 (by decide)
    have t1 := byt_sub sig (2510 + 13 * c) 13 8 5 (by decide)
    rw [Nat.add_zero] at t0
    rw [asm_carried hc4, carryN, carry_ext, dig_eq N (by omega), e]
    refine ⟨h0.trans (BitVec.eq_of_toNat_eq ?_), ?_⟩
    · rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, t0]; omega
    · rw [bv_ofNat_add, h1, t1]; congr 1; omega
  · rw [asm_chain _ _ hi]; exact chain_at hs hi
  · have e : (asm sig (FracCodec.decode smallRad N)).non i = dig N (4 + i) := (dif_pos hi).trans (dig_eq N (by omega))
    rw [e, ← hd _ (by omega)]; congr 1; exact bv_ofNat_add _ _
  · have hj : j.val < 36 := j.isLt
    have e : (asm sig (FracCodec.decode smallRad N)).hi j = dig N (149 + j.val) := dig_eq N (i := 149 + j.val) (by omega)
    rw [e, ← hd _ (by omega)]; congr 1; exact bv_ofNat_add _ _

end ShrincsGolfCandidate.S2769.Machine.UnpackU

end E1UnpackSig

section E1Unpack

/-! # Lane U: `unpack_sig` (verify) -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2795 (FracCodec.decode FracCodec.decode_cons FracCodec.decodeChecked)
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafByteSpecs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.DivLimbs

set_option maxRecDepth 8000

theorem unpackSig_spec (s : MachineState) (hpc : s.pc = VF_PC_unpack_sig) (sig : Sig) (hro : RodataAt s) (hsig : readBuffer s 80 S_BYTES = sig)
    (hsp : StackOK s 80) (hhi : (s.getReg .x2).toNat ≤ RODATA_LO) :
    ∃ t k cyc, k ≤ 58000 ∧ cyc ≤ 58000 ∧ Steps verifyImage s k cyc t ∧
      Ret s t allClob [(0x1060, 0x10e0), (0x1800, 0x1fc8), (0x2000, 0x30a0), stk s 80] ∧
      match decodeSig sig with
      | none => t.getReg .x10 = 0#64
      | some p => t.getReg .x10 = 1#64 ∧ SigInMem t p := by
  have hsp' : 0x200000 ≤ (s.getReg .x2).toNat - 80 ∧ (s.getReg .x2).toNat - 80 < 2 ^ 64 := by
    have := hsp.2.1; have := (s.getReg .x2).isLt; omega
  obtain ⟨t1, g1, i1⟩ := UnpackU.digits_run s hpc sig hro hsig hsp hhi
  obtain ⟨t2, g2, p2, i2⟩ := UnpackU.test_run hsp' t1 i1
  rw [Bind2.decodeSig_eq, UnpackU.small_ext, FracCodec.decodeChecked]
  by_cases hN : UnpackU.smallN sig < smallRad.prod
  · rw [if_pos hN] at p2 ⊢
    obtain ⟨t3, g3, i3⟩ := UnpackU.mid_run hsp' t2 i2 p2
    obtain ⟨t4, g4, i4⟩ := UnpackU.slots_run hsp' t3 i3
    obtain ⟨t5, g5, i5⟩ := UnpackU.car_start hsp' t4 i4
    obtain ⟨t6, g6, i6⟩ := UnpackU.Go.loop (n := 4) (a := 124) (fun _ hi s hs => UnpackU.car_step hsp' hi s hs) i5
    obtain ⟨t7, g7, p7, v7, i7, q1, q2, q3, q4, q5⟩ := UnpackU.top_run hsp' t6 i6
    obtain ⟨t8, g8, v8, m8, hret⟩ := UnpackU.ret_run hsp hhi _ i7.fr p7
    obtain ⟨k, c, hk, hc, hst⟩ := (((((((g1.trans g2).trans g3).trans g4).trans g5).trans g6).trans g7).trans g8).mono (b := 58000) (by decide)
    have e : MemEqOutside [] t7 t8 := fun a _ => m8 a
    exact ⟨t8, k, c, hk, hc, hst, hret, v8.trans v7, UnpackU.sig_in_mem (i7.digs.keep le_rfl e (by simp)) (q1.keep le_rfl e (by simp)) (q2.keep e (by simp))
      (fun c hc => by rw [m8, m8]; exact q3 c hc) ((m8 _).trans q4) ((m8 _).trans q5)⟩
  · rw [if_neg hN] at p2 ⊢
    have g3 := UnpackU.go_sym UnpackU.zC 1 (by decide) (by decide) t2 p2 (by simp [Result.obligs, UnpackU.zC.res, Oblig.all])
    have i3 := i2.fr.next hsp' (SymState.regsPreserved (clob := [.x10]) (by decide) t2 _) (by decide) (u := UnpackU.zC.res.toState t2) (rs := []) (fun a _ => rfl) (by simp)
    obtain ⟨t4, g4, v4, -, hret⟩ := UnpackU.ret_run hsp hhi _ i3 rfl
    obtain ⟨k, c, hk, hc, hst⟩ := (((g1.trans g2).trans g3).trans g4).mono (b := 58000) (by decide)
    exact ⟨t4, k, c, hk, hc, hst, hret, v4⟩

/-- The form that `VerifyTop` uses, with one written range instead of two. -/
theorem unpack_spec : UnpackSpec := fun s sig hpc hro hsig hsp hhi => by
  obtain ⟨t, k, c, hk, hc, hst, ⟨r1, r2, r3⟩, h⟩ := unpackSig_spec s hpc sig hro hsig hsp hhi
  refine ⟨t, k, c, hk, hc, hst, ⟨r1, r2, fun a ha => r3 a fun r hr => ?_⟩, h⟩
  have h2 : a.toNat < 0x1800 ∨ 0x30a0 ≤ a.toNat := ha (0x1800, 0x30a0) (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact ha _ (by simp)
  · show a.toNat < 0x1800 ∨ 0x1fc8 ≤ a.toNat; omega
  · show a.toNat < 0x2000 ∨ 0x30a0 ≤ a.toNat; omega
  · exact ha _ (by simp)

end ShrincsGolfCandidate.S2769.Machine

end E1Unpack
