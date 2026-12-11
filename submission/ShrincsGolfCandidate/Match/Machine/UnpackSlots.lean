import ShrincsGolfCandidate.Match.Machine.UnpackHead

/-! # Lane U: chain values (instructions 101 to 131)

S=2,758 constants (HI_A 135, HMSG_T 108,200, sig layout) follow altantosun's submission dc167b73 (PR #790). -/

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

/-- Bit 120 of slots 128 to 132: all five bits in digit 14. -/
def bitT (_sig : Sig) (N : Nat) : Nat := dig N 14
theorem bitT_lt (sig : Sig) (N : Nat) : bitT sig N < 2 ^ 64 := by
  have h2 := dig_lt N (i := 14) (by decide)
  have h3 := (smallRad_le 14 (by decide)).2.1 (by decide)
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
  r0 : t.getMem 0xc08#64 = BitVec.ofNat 64 (byt sig 2572 8)
  r1 : t.getMem 0xc10#64 = BitVec.ofNat 64 (byt sig 2580 3 + dig N 15 * 2 ^ 24)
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

/-! ### Chain values: 88 to 121 -/

shrincs_block cA1 := symRun {} ((CODE_unpack_sig.drop (uw 86)).take 3) (PU 86) 29
shrincs_block cA2 := symRun {} ((CODE_unpack_sig.drop (uw 89)).take 4) (PU 89) 29
shrincs_block cB := symRun {} ((CODE_unpack_sig.drop (uw 93)).take 2) (PU 93) 29
shrincs_block cC := symRun {} ((CODE_unpack_sig.drop (uw 95)).take 2) (PU 95) 29
shrincs_block cD := symRun {} ((CODE_unpack_sig.drop (uw 97)).take 2) (PU 97) 29
shrincs_block cE := symRun {} ((CODE_unpack_sig.drop (uw 99)).take 3) (PU 99) 29
shrincs_block cF := symRun {} ((CODE_unpack_sig.drop (uw 102)).take 2) (PU 102) 29
shrincs_block cG := symRun {} ((CODE_unpack_sig.drop (uw 104)).take 16) (PU 104) 29

structure ChainI (s0 : MachineState) (sp : Nat) (sig : Sig) (N k : Nat) (t : MachineState) : Prop extends SlotI s0 sp sig N k t where
  pc : t.pc = PU (if k < 133 then 86 else 120)
  s1 : t.getReg .x9 = BitVec.ofNat 64 k
  s2 : t.getReg .x18 = 133#64
  s5 : t.getReg .x21 = BitVec.ofNat 64 (bitT sig N)
  s6 : t.getReg .x22 = BitVec.ofNat 64 (byt sig 2583 8)
  s7 : t.getReg .x23 = BitVec.ofNat 64 (byt sig 2591 8)

theorem sub_imm (a k : Nat) (hk : k ≤ a) (ha : a < 2 ^ 64) : BitVec.ofNat 64 a + BitVec.ofNat 64 (2 ^ 64 - k) = BitVec.ofNat 64 (a - k) := by
  rw [bv_add_neg_imm (by rw [bv_ofNat_toNat_of_lt ha]; exact hk), bv_ofNat_toNat_of_lt ha]

theorem srl_num (x k : Nat) (hx : x < 2 ^ 64) (hk : k < 64) : BitVec.ofNat 64 x >>> ((BitVec.ofNat 64 k).toNat % 64) = BitVec.ofNat 64 (x / 2 ^ k) := by
  rw [bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt hk, bv_shr_ofNat_eq _ _ hx]

theorem byt15_lo (sig : Sig) (j : Nat) : byt sig j 8 = byt sig j 15 % 2 ^ 64 := by
  unfold byt; rw [Nat.mod_mod_of_dvd _ (by decide)]

theorem byt15_hi (sig : Sig) (j : Nat) : byt sig (j + 8) 7 = byt sig j 15 / 2 ^ 64 := by
  unfold byt
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow]
  by_cases hi : i < 56
  · rw [decide_eq_true hi, decide_eq_true (by omega), show i + 8 * (j + 8) = i + 64 + 8 * j by omega]
  · rw [decide_eq_false hi, decide_eq_false (by omega)]; rfl

/-- Choice of the word with bit 120. -/
theorem bit_sel (sig : Sig) (N k : Nat) (hk : k < 133) (s : MachineState) (hpc : s.pc = PU 93)
    (h9 : s.getReg .x9 = BitVec.ofNat 64 k)
    (h21 : s.getReg .x21 = BitVec.ofNat 64 (bitT sig N)) (h22 : s.getReg .x22 = BitVec.ofNat 64 (byt sig 2583 8)) (h23 : s.getReg .x23 = BitVec.ofNat 64 (byt sig 2591 8)) :
    ∃ t, Go 7 s t ∧ t.pc = PU 104 ∧ t.getReg .x6 = BitVec.ofNat 64 (bitW sig N k) ∧ RegsPreserved [.x5, .x6, .x7] s t ∧
      ∀ x, t.getMem x = s.getMem x := by
  have b6 := byt_lt sig 2583 8
  have b7 := byt_lt sig 2591 8
  have b5 := bitT_lt sig N
  have g1 := go_sym cB 2 (by decide) (by decide) s hpc (by simp [Result.obligs, cB.res, Oblig.all])
  have hm : ∀ x, (cB.res.toState s).getMem x = s.getMem x := fun _ => rfl
  have k1 : RegsPreserved [.x5, .x6, .x7] s (cB.res.toState s) := SymState.regsPreserved (by decide) s _
  have hu : (BitVec.ofNat 64 k).ult 64#64 = decide (k < 64) := onat_ult (by omega) (by decide)
  have p1 : (cB.res.toState s).pc = PU (if k < 64 then 95 else 97) := by
    simp only [Result.toState_pc, cB.res, E.eval, CmpOp.eval, h9, hu]
    by_cases h : k < 64 <;> simp only [h] <;> rfl
  generalize cB.res.toState s = t1 at *
  have e9 := (k1 .x9 (by decide)).trans h9
  by_cases c1 : k < 64
  · rw [if_pos c1] at p1
    have g2 := go_sym cC 2 (by decide) (by decide) t1 p1 (by simp [Result.obligs, cC.res, Oblig.all])
    have k2 : RegsPreserved [.x5, .x6, .x7] t1 (cC.res.toState t1) := SymState.regsPreserved (by decide) t1 _
    refine ⟨_, (g1.trans g2).mono (by decide), rfl, ?_, k1.trans k2 (fun _ h => h) (fun _ h => h), hm⟩
    simp only [Result.toState_getReg, cC.res, RegFile.get, E.eval, BinOp.eval, e9, k1 .x22 (by decide), h22]
    rw [srl_num _ _ b6 c1, bitW, if_pos c1]
  · rw [if_neg c1] at p1
    have g2 := go_sym cD 2 (by decide) (by decide) t1 p1 (by simp [Result.obligs, cD.res, Oblig.all])
    have k2 : RegsPreserved [.x5, .x6, .x7] t1 (cD.res.toState t1) := SymState.regsPreserved (by decide) t1 _
    have m2 : ∀ x, (cD.res.toState t1).getMem x = t1.getMem x := fun _ => rfl
    have hu : (BitVec.ofNat 64 k).ult 128#64 = decide (k < 128) := onat_ult (by omega) (by decide)
    have p2 : (cD.res.toState t1).pc = PU (if k < 128 then 99 else 102) := by
      simp only [Result.toState_pc, cD.res, E.eval, CmpOp.eval, e9, hu]
      by_cases h : k < 128 <;> simp only [h] <;> rfl
    generalize cD.res.toState t1 = t2 at *
    have f9 := (k2 .x9 (by decide)).trans e9
    by_cases c2 : k < 128
    · rw [if_pos c2] at p2
      have g3 := go_sym cE 3 (by decide) (by decide) t2 p2 (by simp [Result.obligs, cE.res, Oblig.all])
      have k3 : RegsPreserved [.x5, .x6, .x7] t2 (cE.res.toState t2) := SymState.regsPreserved (by decide) t2 _
      refine ⟨_, ((g1.trans g2).trans g3).mono (by decide), rfl, ?_,
        (k1.trans k2 (fun _ h => h) (fun _ h => h)).trans k3 (fun _ h => h) (fun _ h => h), fun x => (m2 x).trans (hm x)⟩
      have e := sub_imm k 64 (by omega) (by omega)
      simp only [Result.toState_getReg, cE.res, RegFile.get, E.eval, BinOp.eval, f9, k2 .x23 (by decide), k1 .x23 (by decide), h23]
      rw [show (18446744073709551552#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 64) from rfl, e, srl_num _ _ b7 (by omega), bitW, if_neg c1, if_pos c2]
    · rw [if_neg c2] at p2
      have g3 := go_sym cF 2 (by decide) (by decide) t2 p2 (by simp [Result.obligs, cF.res, Oblig.all])
      have k3 : RegsPreserved [.x5, .x6, .x7] t2 (cF.res.toState t2) := SymState.regsPreserved (by decide) t2 _
      refine ⟨_, ((g1.trans g2).trans g3).mono (by decide), rfl, ?_,
        (k1.trans k2 (fun _ h => h) (fun _ h => h)).trans k3 (fun _ h => h) (fun _ h => h), fun x => (m2 x).trans (hm x)⟩
      have e := sub_imm k 128 (by omega) (by omega)
      simp only [Result.toState_getReg, cF.res, RegFile.get, E.eval, BinOp.eval, f9, k2 .x21 (by decide), k1 .x21 (by decide), h21]
      rw [show (18446744073709551488#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 128) from rfl, e, srl_num _ _ (by omega) (by omega), bitW, if_neg c1, if_neg c2]

theorem chain_step {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} {N k : Nat} (hk : k < 133) (s : MachineState)
    (h : ChainI s0 sp sig N k s) : ∃ t, Go 130 s t ∧ ChainI s0 sp sig N (k + 1) t := by
  have hpc := h.pc
  rw [if_pos hk] at hpc
  have g1 := go_sym cA1 3 (by decide) (by decide) s hpc (by simp [Result.obligs, cA1.res, Oblig.all])
  have k1 : RegsPreserved [.x1, .x10, .x11] s (cA1.res.toState s) := SymState.regsPreserved (by decide) s _
  have m1 : ∀ a, (cA1.res.toState s).getMem a = s.getMem a := fun _ => rfl
  have f1 := h.fr.next hsp k1 (by decide) (rs := []) (fun a _ => m1 a) (by simp)
  have e1 : (cA1.res.toState s).getReg .x1 = PU 89 := rfl
  have e10 : (cA1.res.toState s).getReg .x10 = BitVec.ofNat 64 (80 + 15 * k) := h.s0
  have e11 : (cA1.res.toState s).getReg .x11 = BitVec.ofNat 64 8 := rfl
  have p1 : (cA1.res.toState s).pc = VF_PC_load_le_bytes := rfl
  generalize cA1.res.toState s = t1 at *
  obtain ⟨t2, g2, p2, v2, k2, m2⟩ := call_llb t1 p1 sig f1.raw (80 + 15 * k) 8 (by decide) (by decide) (by omega) e10 e11
  rw [e1, show PU 89 &&& ~~~1#64 = PU 89 from by decide] at p2
  rw [show 80 + 15 * k - 80 = 15 * k by omega, byt15_lo] at v2
  have k12 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x28] s t2 := k1.trans k2 (by decide) (by decide)
  have b8 := (k12 .x8 (by decide)).trans h.s0
  have b20 := (k12 .x20 (by decide)).trans h.s4
  have f2 := f1.next hsp k2 (by decide) (rs := []) (fun a _ => m2 a) (by simp)
  have g2a := go_sym cA2 4 (by decide) (by decide) t2 p2 (by
    simp only [Result.obligs, cA2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, b20, BitVec.add_zero, and_true]
    exact valid8 (by omega) (by omega))
  have k2a : RegsPreserved [.x1, .x10, .x11] t2 (cA2.res.toState t2) := SymState.regsPreserved (by decide) t2 _
  have m2a : ∀ x, (cA2.res.toState t2).getMem x = if x = BitVec.ofNat 64 (0x2000 + 32 * k) then BitVec.ofNat 64 (byt sig (15 * k) 15 % 2 ^ 64) else t2.getMem x := fun x => by
    simp only [Result.toState_getMem, cA2.res, memEval, Addr.eval, E.eval, b20, v2, BitVec.add_zero]
  have f2a := f2.next hsp k2a (by decide) (store_frame m2a (by omega)) (by simp only [List.mem_singleton, forall_eq]; omega)
  have d1 : (cA2.res.toState t2).getReg .x1 = PU 93 := rfl
  have d10 : (cA2.res.toState t2).getReg .x10 = BitVec.ofNat 64 (80 + 15 * k + 8) := by
    simp only [Result.toState_getReg, cA2.res, RegFile.get, E.eval, BinOp.eval, b8, bv_ofNat_add]
  have d11 : (cA2.res.toState t2).getReg .x11 = BitVec.ofNat 64 7 := rfl
  have p2a : (cA2.res.toState t2).pc = VF_PC_load_le_bytes := rfl
  generalize cA2.res.toState t2 = t2a at *
  obtain ⟨t2b, g2b, p2b, v2b, k2b, m2b⟩ := call_llb t2a p2a sig f2a.raw (80 + 15 * k + 8) 7 (by decide) (by decide) (by omega) d10 d11
  rw [d1, show PU 93 &&& ~~~1#64 = PU 93 from by decide] at p2b
  rw [show 80 + 15 * k + 8 - 80 = 15 * k + 8 by omega, byt15_hi] at v2b
  have k12b : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x28] s t2b := (k12.trans k2a (fun _ h => h) (by decide)).trans k2b (fun _ h => h) (by decide)
  obtain ⟨t3, g3, p3, v6, k3, m3⟩ := bit_sel sig N k hk t2b p2b ((k12b _ (by decide)).trans h.s1)
    ((k12b _ (by decide)).trans h.s5) ((k12b _ (by decide)).trans h.s6) ((k12b _ (by decide)).trans h.s7)
  have v10 : t3.getReg .x10 = BitVec.ofNat 64 (byt sig (15 * k) 15 / 2 ^ 64) := (k3 .x10 (by decide)).trans v2b
  have k13 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x28] s t3 := k12b.trans k3 (by decide) (by decide)
  have h8 := (k13 .x8 (by decide)).trans h.s0
  have h9 := (k13 .x9 (by decide)).trans h.s1
  have h18 := (k13 .x18 (by decide)).trans h.s2
  have h19 := (k13 .x19 (by decide)).trans h.s3
  have h20 := (k13 .x20 (by decide)).trans h.s4
  have a1 : t3.getReg .x19 + (t3.getReg .x9 + 16#64) <<< ((3#64 : Word).toNat % 64) = BitVec.ofNat 64 (0x1a00 + 8 * (16 + k)) := by
    rw [h9, h19, bv_ofNat_add, shl3, bv_ofNat_add, Nat.add_comm k 16]
  have hd : t3.getMem (BitVec.ofNat 64 (0x1a00 + 8 * (16 + k))) = BitVec.ofNat 64 (dig N (16 + k)) := by
    rw [m3, m2b, m2a, if_neg (by rw [onat_inj] <;> omega), m2, m1, h.digs _ (by omega)]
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
    rw [← m1 x, ← m2 x, ← m2a x, ← m2b x, ← m3 x, ← e2, ← e3, ← eb]
    simp only [Result.toState_getMem, cG.res, memEval, Addr.eval, E.eval, BinOp.eval, a1, h20, hd, v6, v10, bv_ofNat_add]
    rfl
  obtain ⟨m, q0, q1, q2⟩ := slot_stores (by omega) m4
  have k4 : RegsPreserved [.x6, .x7, .x8, .x9, .x10, .x20, .x28, .x29] t3 (cG.res.toState t3) := SymState.regsPreserved (by decide) t3 _
  have k14 : RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x20, .x28, .x29] s (cG.res.toState t3) := k13.trans k4 (by decide) (by decide)
  have hu : (BitVec.ofNat 64 (k + 1)).ult 133#64 = decide (k + 1 < 133) := onat_ult (by omega) (by decide)
  refine ⟨_, (((((g1.trans g2).trans g2a).trans g2b).trans g3).trans g4).mono (by decide), h.toSlotI.next hsp (by omega) k14 (by decide) ?_ ?_ m q0 q1 q2, ?_, ?_,
    (k14 _ (by decide)).trans h.s2, (k14 _ (by decide)).trans h.s5, (k14 _ (by decide)).trans h.s6, (k14 _ (by decide)).trans h.s7⟩
  · simp only [Result.toState_getReg, cG.res, RegFile.get, E.eval, BinOp.eval, h8, bv_ofNat_add]
  · simp only [Result.toState_getReg, cG.res, RegFile.get, E.eval, BinOp.eval, h20, bv_ofNat_add]
  · simp only [Result.toState_pc, cG.res, E.eval, CmpOp.eval, BinOp.eval, h9, h18, bv_ofNat_add, hu]
    by_cases h : k + 1 < 133 <;> simp only [h] <;> rfl
  · simp only [Result.toState_getReg, cG.res, RegFile.get, E.eval, BinOp.eval, h9, bv_ofNat_add]

/-- The loop. -/
theorem slots_run {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} {N : Nat} (s : MachineState)
    (h : ChainI s0 sp sig N 0 s) : ∃ t, Go 17290 s t ∧ ChainI s0 sp sig N 133 t :=
  Go.loop (n := 133) (a := 130) (fun _ hi s hs => chain_step hsp hi s hs) h

end ShrincsGolfCandidate.S2769.Machine.UnpackU
