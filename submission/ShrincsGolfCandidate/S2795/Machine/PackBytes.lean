import ShrincsGolfCandidate.S2795.Machine.PackBase

/-! # `pack_sig`: frame, digits, and the stores into the signature -/

namespace ShrincsGolfCandidate.S2795.Machine.PackSig

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.CodecBits ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.LeafByteSpecs
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Frame of the body -/

/-- Registers that the body after `s3` is set may change. -/
def bodyClob : List Reg := callerClob ++ [.x8, .x9, .x18, .x20, .x21, .x22, .x23]
def bodyRange : List (Nat × Nat) := [(80, 2872), (0x1800, 0x1fa0)]
def Fr (s t : MachineState) : Prop := RegsPreserved bodyClob s t ∧ MemEqOutside bodyRange s t

theorem Fr.refl (s : MachineState) : Fr s s := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
theorem Fr.trans {s t u : MachineState} (h : Fr s t) (h' : Fr t u) : Fr s u := ⟨h.1.pkComp h'.1, h.2.trans h'.2⟩
/-- A run that changes no memory. -/
theorem Fr.mk' {c : List Reg} {s t : MachineState} (h : RegsPreserved c s t) (hc : ∀ r ∈ c, r ∈ bodyClob) (hm : ∀ a, t.getMem a = s.getMem a) : Fr s t :=
  ⟨h.pkWeaken hc, fun a _ => hm a⟩

theorem Fr.sig {s t : MachineState} {p : ParsedSig} (h : Fr s t) (hs : SigInMem s p) : SigInMem t p :=
  sigInMem_of_memEqOutside hs h.2 (by decide) (by decide)
theorem Fr.ro {s t : MachineState} (h : Fr s t) (hs : RodataAt s) : RodataAt t := rodataAt_of_memEqOutside hs h.2 (by decide)
theorem Fr.x19 {s t : MachineState} (h : Fr s t) : t.getReg .x19 = s.getReg .x19 := h.1 .x19 (by decide)

/-! ### Digits already written -/

/-- Digits `a` to `b - 1` of the mixed-radix part are in place. -/
def Digs (s : MachineState) (p : ParsedSig) (a b : Nat) : Prop :=
  ∀ k, a ≤ k → k < b → s.getMem (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * k)) = BitVec.ofNat 64 ((smallDigits p).getD k 0)

theorem digA {k : Nat} (h : k < 180) : (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * k)).toNat = 0x1a00 + 8 * k := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SMALL_DIGS]; omega

theorem Digs.keep {s t : MachineState} {p : ParsedSig} {a b : Nat} {rs : List (Nat × Nat)} (h : Digs s p a b) (hb : b ≤ 180) (hm : MemEqOutside rs s t)
    (hd : ∀ r ∈ rs, r.2 ≤ 0x1a00 + 8 * a ∨ 0x1a00 + 8 * b ≤ r.1) : Digs t p a b := fun k h1 h2 => by
  rw [hm _ fun r hr => by rw [digA (by omega)]; have := hd r hr; omega]
  exact h k h1 h2

theorem Digs.memEq {s t : MachineState} {p : ParsedSig} {a b : Nat} (h : Digs s p a b) (hm : ∀ x, t.getMem x = s.getMem x) : Digs t p a b :=
  fun k h1 h2 => (hm _).trans (h k h1 h2)

theorem Digs.snoc {s : MachineState} {p : ParsedSig} {a b : Nat} (h : Digs s p a b)
    (h' : s.getMem (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * b)) = BitVec.ofNat 64 ((smallDigits p).getD b 0)) : Digs s p a (b + 1) := fun k h1 h2 => by
  rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h3 | rfl
  · exact h k h1 h3
  · exact h'

theorem SigBytesAt.memEq {s t : MachineState} {p : ParsedSig} {n : Nat} (h : SigBytesAt s p n) (hm : ∀ x, t.getMem x = s.getMem x) : SigBytesAt t p n :=
  fun k hk => by unfold MachineState.getByte; rw [hm]; exact h k hk

/-! ### A store that extends the signature -/

theorem bufA {n : Nat} (h : n ≤ 2792) : (0x50#64 + BitVec.ofNat 64 n).toNat = 0x50 + n := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem ps_store (p : ParsedSig) (idx : Nat) (w : BitVec 32) (imm : BitVec 21)
    (hw : CODE_pack_sig[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x1 imm)))
    (htgt : SG_PC_pack_sig + BitVec.ofNat 64 (4 * idx) + signExtend21 imm = SG_PC_store_le_bytes)
    (s : MachineState) (hpc : s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * idx)) (n m : Nat) (val : Word) (hm1 : 1 ≤ m) (hm8 : m ≤ 8) (hn : n + m ≤ 2790)
    (ha0 : s.getReg .x10 = 0x50#64 + BitVec.ofNat 64 n) (ha1 : s.getReg .x11 = val) (ha2 : s.getReg .x12 = BitVec.ofNat 64 m)
    (hsig : SigBytesAt s p n) (hbits : ∀ k < 8 * m, (encodeSig p).getLsbD (8 * n + k) = val.getLsbD k) :
    ∃ t, Steps signImage s (3 + 4 * m) (3 + 4 * m) t ∧ t.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * (idx + 1)) ∧
      RegsPreserved callerClob s t ∧ MemEqOutside [(0x50, 0xb38)] s t ∧ SigBytesAt t p (n + m) := by
  have hN := bufA (n := n) (by omega)
  obtain ⟨t, st, tp, tr, tm, tb, tz⟩ := ps_call_store_le_bytes idx w imm hw hdec htgt s hpc _ val m hm1 hm8 (by rw [hN]; omega) (by rw [hN]; omega) ha0 ha1 ha2
  refine ⟨t, st, tp, tr.pkWeaken (by decide), tm, fun k hk => ?_⟩
  by_cases h : k < n
  · rw [tz _ fun b hb he => ?_]
    · exact hsig k h
    · have := congrArg BitVec.toNat he; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega
  · obtain ⟨b, rfl⟩ : ∃ b, k = n + b := ⟨k - n, by omega⟩
    rw [← bv_ofNat_add, ← BitVec.add_assoc, tb b (by omega)]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', ← hbits (8 * b + i) (by omega), show 8 * n + (8 * b + i) = 8 * (n + b) + i by omega]

/-! ### Two stores: the low and the high word at `s4` -/

private def pA : List (BitVec 32) := [0x00040513#32, 0x000a3583#32, 0x00800613#32]
private def pB : List (BitVec 32) := [0x00840513#32, 0x008a3583#32]
shrincs_block pASym := symRun {} pA 0x1000#64 10
shrincs_block pBSym := symRun {} pB 0x1000#64 10
shrincs_block li7Sym := symRun {} [0x00700613#32] 0x1000#64 10
shrincs_block li5Sym := symRun {} [0x00500613#32] 0x1000#64 10
shrincs_block li3Sym := symRun {} [0x00300613#32] 0x1000#64 10
private theorem pAi : allPcIndep pA = true := rfl
private theorem pBi : allPcIndep pB = true := rfl
def liW (m : Nat) : BitVec 32 := if m = 7 then 0x00700613#32 else if m = 5 then 0x00500613#32 else 0x00300613#32

/-- `li a2, m`. -/
private theorem li_run (m : Nat) (hm : m = 7 ∨ m = 5 ∨ m = 3) {b : Word} (hc : CodeAt signImage b [liW m]) (s : MachineState) (hpc : s.pc = b) :
    ∃ t, Steps signImage s 1 1 t ∧ t.pc = b + 4#64 ∧ t.getReg .x12 = BitVec.ofNat 64 m ∧ RegsPreserved [.x12] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  rcases hm with rfl | rfl | rfl
  · exact ⟨_, symRun_reloc li7Sym rfl hc s hpc (by trivial), bv_reloc_eq b _ _ rfl, rfl, regsPreserved_of_sym rfl s _, SymState.memEq_of_nil rfl s _⟩
  · exact ⟨_, symRun_reloc li5Sym rfl hc s hpc (by trivial), bv_reloc_eq b _ _ rfl, rfl, regsPreserved_of_sym rfl s _, SymState.memEq_of_nil rfl s _⟩
  · exact ⟨_, symRun_reloc li3Sym rfl hc s hpc (by trivial), bv_reloc_eq b _ _ rfl, rfl, regsPreserved_of_sym rfl s _, SymState.memEq_of_nil rfl s _⟩

theorem ps_pair (p : ParsedSig) (idx m : Nat) (hm : m = 7 ∨ m = 5 ∨ m = 3) (hcA : (CODE_pack_sig.drop idx).take 3 = pA)
    (hcB : (CODE_pack_sig.drop (idx + 4)).take 2 = pB) (hcL : (CODE_pack_sig.drop (idx + 6)).take 1 = [liW m]) (w1 w2 : BitVec 32) (i1 i2 : BitVec 21)
    (hw1 : CODE_pack_sig[idx + 3]? = some w1) (hd1 : decodeInstruction w1 = some (.base (.JAL .x1 i1)))
    (ht1 : SG_PC_pack_sig + BitVec.ofNat 64 (4 * (idx + 3)) + signExtend21 i1 = SG_PC_store_le_bytes)
    (hw2 : CODE_pack_sig[idx + 7]? = some w2) (hd2 : decodeInstruction w2 = some (.base (.JAL .x1 i2)))
    (ht2 : SG_PC_pack_sig + BitVec.ofNat 64 (4 * (idx + 7)) + signExtend21 i2 = SG_PC_store_le_bytes) (hlen : idx + 8 ≤ CODE_pack_sig.length)
    (s : MachineState) (hpc : s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * idx)) (n : Nat) (hn : n + (8 + m) ≤ 2790) (src : Nat) (hs8 : src % 8 = 0)
    (hs1 : 0xb38 ≤ src) (hs2 : src ≤ 0x4000) (h8 : s.getReg .x8 = 0x50#64 + BitVec.ofNat 64 n) (h20 : s.getReg .x20 = BitVec.ofNat 64 src)
    (hsig : SigBytesAt s p n) (hlo : ∀ k < 64, (encodeSig p).getLsbD (8 * n + k) = (s.getMem (BitVec.ofNat 64 src)).getLsbD k)
    (hhi : ∀ k < 8 * m, (encodeSig p).getLsbD (8 * n + 64 + k) = (s.getMem (BitVec.ofNat 64 src + 8#64)).getLsbD k) :
    ∃ t, Steps signImage s (44 + 4 * m) (44 + 4 * m) t ∧ t.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * (idx + 8)) ∧
      RegsPreserved callerClob s t ∧ MemEqOutside [(0x50, 0xb38)] s t ∧ SigBytesAt t p (n + (8 + m)) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hN : (BitVec.ofNat 64 src).toNat = src := bv_ofNat_toNat_of_lt (by omega)
  have hN8 : (BitVec.ofNat 64 src + 8#64).toNat = src + 8 := by rw [BitVec.toNat_add, hN]; simp only [BitVec.toNat_ofNat]; omega
  have hpcn : ∀ a b : Nat, SG_PC_pack_sig + BitVec.ofNat 64 (4 * a) + BitVec.ofNat 64 (4 * b) = SG_PC_pack_sig + BitVec.ofNat 64 (4 * (a + b)) :=
    fun a b => by rw [BitVec.add_assoc, bv_ofNat_add, ← Nat.mul_add]
  have hca := CodeAt.sub codeAt_SG_pack_sig idx 3 (by omega); rw [hcA] at hca
  have r1 := symRun_reloc pASym pAi hca s hpc
    (by dsimp only [Result.obligs, Oblig.all, pASym.res, Oblig.holds, Addr.eval, E.eval]
        rw [h20, BitVec.add_zero]; exact pkAcc (by rw [hN]; omega) (by rw [hN]; omega))
  set s1 := pASym.res.st.toState s _ with e1
  have p1 : s1.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * (idx + 3)) := by
    rw [← hpcn]; exact bv_reloc_eq _ _ _ rfl
  have g1 : RegsPreserved [.x10, .x11, .x12] s s1 := regsPreserved_of_sym rfl s _
  have m1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  obtain ⟨s2, r2, p2, g2, m2, b2⟩ := ps_store p (idx + 3) w1 i1 hw1 hd1 ht1 s1 p1 n 8 (s.getMem (BitVec.ofNat 64 src)) (by omega) (by omega) (by omega)
    (by rw [e1, SymState.toState_getReg]; exact h8)
    (by rw [e1, SymState.toState_getReg]; dsimp only [pASym.res, RegFile.get, E.eval, Addr.eval]; rw [h20]) rfl (hsig.memEq m1) hlo
  have g2' : RegsPreserved callerClob s s2 := (g1.pkWeaken (by decide)).pkComp g2
  have m2' : MemEqOutside [(0x50, 0xb38)] s s2 := fun a ha => (m2 a ha).trans (m1 a)
  have hr1 : s2.getMem (BitVec.ofNat 64 src + 8#64) = s.getMem (BitVec.ofNat 64 src + 8#64) :=
    m2' _ (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; right; rw [hN8]; show 0xb38 ≤ _; omega)
  have hcb := CodeAt.sub codeAt_SG_pack_sig (idx + 4) 2 (by omega); rw [hcB] at hcb
  have r3 := symRun_reloc pBSym pBi hcb s2 p2
    (by dsimp only [Result.obligs, Oblig.all, pBSym.res, Oblig.holds, Addr.eval, E.eval]
        rw [g2' .x20 (by decide), h20]; exact pkAcc (by rw [hN8]; omega) (by rw [hN8]; omega))
  set s3 := pBSym.res.st.toState s2 _ with e3
  have p3 : s3.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * (idx + 6)) := by
    rw [show idx + 6 = idx + 4 + 2 from rfl, ← hpcn]; exact bv_reloc_eq _ _ _ rfl
  have g3 : RegsPreserved [.x10, .x11] s2 s3 := regsPreserved_of_sym rfl s2 _
  have m3 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil rfl s2 _
  have hcl := CodeAt.sub codeAt_SG_pack_sig (idx + 6) 1 (by omega); rw [hcL] at hcl
  obtain ⟨s4, r4, p4, v4, g4, m4⟩ := li_run m hm hcl s3 p3
  obtain ⟨s5, r5, p5, g5, m5, b5⟩ := ps_store p (idx + 7) w2 i2 hw2 hd2 ht2 s4 (by rw [p4]; exact hpcn (idx + 6) 1) (n + 8) m
    (s.getMem (BitVec.ofNat 64 src + 8#64)) (by omega) (by omega) (by omega)
    (by rw [g4 .x10 (by decide), e3, SymState.toState_getReg]; dsimp only [pBSym.res, RegFile.get, E.eval, BinOp.eval]
        rw [g2' .x8 (by decide), h8, BitVec.add_assoc]; exact congrArg (0x50#64 + ·) (bv_ofNat_add n 8))
    (by rw [g4 .x11 (by decide), e3, SymState.toState_getReg]; dsimp only [pBSym.res, RegFile.get, E.eval, Addr.eval]
        rw [g2' .x20 (by decide), h20]; exact hr1)
    v4 ((b2.memEq m3).memEq m4) (fun k hk => by rw [← hhi k hk, show 8 * (n + 8) + k = 8 * n + 64 + k by omega])
  refine ⟨s5, Steps.of_eq ((((r1.trans r2).trans r3).trans r4).trans r5) ?_ ?_, p5,
    ((g2'.pkComp (g3.pkWeaken (by decide))).pkComp (g4.pkWeaken (by decide))).pkComp g5,
    m2'.trans (fun a ha => (m5 a ha).trans ((m4 a).trans (m3 a))), by rw [← Nat.add_assoc]; exact b5⟩
  · dsimp only [pASym.res, pBSym.res]; omega
  · dsimp only [pASym.res, pBSym.res]; omega

/-! ### Loops -/

/-- A loop of `N` passes of at most `K` steps, each a frame step. -/
theorem loop_run {Inv : Nat → MachineState → Prop} (N K : Nat)
    (step : ∀ i < N, ∀ s, Inv i s → ∃ t k, k ≤ K ∧ Steps signImage s k k t ∧ Inv (i + 1) t ∧ Fr s t) (s : MachineState) (h0 : Inv 0 s) :
    ∃ t k, k ≤ K * N ∧ Steps signImage s k k t ∧ Inv N t ∧ Fr s t := by
  suffices h : ∀ n ≤ N, ∃ t k, k ≤ K * n ∧ Steps signImage s k k t ∧ Inv n t ∧ Fr s t from h N le_rfl
  intro n
  induction n with
  | zero => exact fun _ => ⟨s, 0, by omega, Steps.refl .., h0, Fr.refl s⟩
  | succ n ih =>
    intro hn
    obtain ⟨t, k, hk, st, hi, hf⟩ := ih (by omega)
    obtain ⟨u, k', hk', st', hi', hf'⟩ := step n (by omega) t hi
    exact ⟨u, k + k', by rw [Nat.mul_succ]; omega, st.trans st', hi', hf.trans hf'⟩

end ShrincsGolfCandidate.S2795.Machine.PackSig
