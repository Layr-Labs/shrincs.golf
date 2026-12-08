import ShrincsGolfCandidate.S2795.CodecProof
import ShrincsGolfCandidate.S2795.Machine.LeafByteSpecs
import ShrincsGolfCandidate.S2795.Machine.Rod

/-! # `pack_sig`: tools, `muladd_limbs32`, calls -/

namespace ShrincsGolfCandidate.S2795.Machine.PackSig

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.CodecBits ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.LeafByteSpecs
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Symbolic-state helpers -/

theorem _root_.ShrincsGolfCandidate.S2795.Machine.Base.RegsPreserved.pkComp {c : List Reg} {s t u : MachineState}
    (h1 : RegsPreserved c s t) (h2 : RegsPreserved c t u) : RegsPreserved c s u := h1.trans h2 (fun _ h => h) (fun _ h => h)
theorem _root_.ShrincsGolfCandidate.S2795.Machine.Base.RegsPreserved.pkWeaken {c1 c2 : List Reg} {s t : MachineState}
    (h : RegsPreserved c1 s t) (hsub : ∀ r ∈ c1, r ∈ c2) : RegsPreserved c2 s t := h.mono hsub
theorem _root_.ShrincsGolfCandidate.S2795.Machine.Base.MemEqOutside.pkWeaken {r1 r2 : List (Nat × Nat)} {s t : MachineState}
    (h : MemEqOutside r1 s t) (hsub : ∀ rng1 ∈ r1, ∃ rng2 ∈ r2, rng2.1 ≤ rng1.1 ∧ rng1.2 ≤ rng2.2) : MemEqOutside r2 s t := by
  refine h.mono fun a ha rng1 hrng1 => ?_
  obtain ⟨rng2, hrng2, hlo, hhi⟩ := hsub rng1 hrng1
  rcases ha rng2 hrng2 with hlt | hge
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)
theorem regsPreserved_of_sym {clob : List Reg} {st : SymState} (h : regFilePreserved clob st.regs = true) (s : MachineState) (pc : Word) :
    RegsPreserved clob s (st.toState s pc) := SymState.regsPreserved h s pc
theorem pkMem_cons_eq {s : MachineState} {a : Word} {k : Addr} {v : E} {m : SymMem} (h : a = k.eval s) :
    memEval s ((k, v) :: m) a = v.eval s := by simp [memEval, h]
theorem pkMem_cons_ne {s : MachineState} {a : Word} {k : Addr} {v : E} {m : SymMem} (h : a ≠ k.eval s) :
    memEval s ((k, v) :: m) a = memEval s m a := by simp [memEval, h]
theorem pkIte_true {s : MachineState} {op : CmpOp} {x y a b : E} (h : op.eval (x.eval s) (y.eval s) = true) :
    (E.ite op x y a b).eval s = a.eval s := by simp [E.eval, h]
theorem pkIte_false {s : MachineState} {op : CmpOp} {x y a b : E} (h : op.eval (x.eval s) (y.eval s) = false) :
    (E.ite op x y a b).eval s = b.eval s := by simp [E.eval, h]
theorem pkAcc {a : Word} (hhi : a.toNat + 8 ≤ MEMORY_BYTES) (hal : a.toNat % 8 = 0) : accessValid a 8 = true := accessValid_of_nat a 8 hhi hal
theorem bv_slli32_srli32 (x : Word) : (x <<< (32 : Nat)) >>> (32 : Nat) = BitVec.ofNat 64 (x.toNat % 2 ^ 32) := by
  have hx := x.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
    bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ (by decide : 0 < 2 ^ 32)) (by decide))]
  omega
theorem bv_srli_toNat (x : Word) (sh : Nat) : x >>> sh = BitVec.ofNat 64 (x.toNat / 2 ^ sh) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, bv_ofNat_toNat_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt)]
theorem bv_not_slt_zero {n : Nat} (hn : n < 2 ^ 63) : (!(BitVec.ofNat 64 n).slt 0#64) = true := by
  simp only [BitVec.slt, BitVec.toInt_eq_toNat_cond, bv_ofNat_toNat_of_lt (by omega : n < 2 ^ 64),
    show (0#64 : Word).toNat = 0 from rfl, Bool.not_eq_true', decide_eq_false_iff_not]
  split_ifs <;> omega
theorem bv_dec (j : Nat) : BitVec.ofNat 64 (j + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 j := by
  rw [show BitVec.ofNat 64 (j + 1) = BitVec.ofNat 64 j + 1#64 from (bv_ofNat_add j 1).symm,
    BitVec.add_assoc, show (1#64 + 0xffffffffffffffff#64 : Word) = 0#64 from by decide, BitVec.add_zero]

/-! ### Memory -/

/-- Output bytes: the first `n` bytes of the signature buffer. -/
def SigBytesAt (s : MachineState) (p : ParsedSig) (n : Nat) : Prop :=
  ∀ k < n, s.getByte (0x50#64 + BitVec.ofNat 64 k) = (encodeSig p).extractLsb' (8 * k) 8

/-- 44 limbs of 32 bits. -/
def LimbsAt (s : MachineState) (ls : List Nat) : Prop :=
  ls.length = 44 ∧ FracCodec.LimbsOK ls ∧
  ∀ i < 44, s.getMem (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 (ls.getD i 0)

/-- The digits of the mixed-radix part. -/
def SmallDigsAt (s : MachineState) (p : ParsedSig) : Prop :=
  ∀ k < 180, s.getMem (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * k)) = BitVec.ofNat 64 ((smallDigits p).getD k 0)

theorem LimbsAt.of_memEq {s t : MachineState} {ls : List Nat} (h : LimbsAt s ls) (hm : ∀ a, t.getMem a = s.getMem a) : LimbsAt t ls :=
  ⟨h.1, h.2.1, fun i hi => (hm _).trans (h.2.2 i hi)⟩

/-- `r` is outside the memory that `pack_sig` reads and does not own. -/
theorem sigInMem_of_memEqOutside {s t : MachineState} {p : ParsedSig} {rs : List (Nat × Nat)} (h : SigInMem s p) (hm : MemEqOutside rs s t)
    (hf : ∀ r ∈ rs, 0x10e0 ≤ r.1 ∨ r.2 ≤ 0x1060) (hn : ∀ r ∈ rs, 0x3540 ≤ r.1 ∨ r.2 ≤ 0x2000) : SigInMem t p where
  r0 := (hm _ fun r hr => by rcases hf r hr with h1 | h2 <;> simp [ADDR_R97] <;> omega).trans h.r0
  r1 := (hm _ fun r hr => by rcases hf r hr with h1 | h2 <;> simp [ADDR_R97] <;> omega).trans h.r1
  ctr l := (hm _ fun r hr => by
    have hl := l.isLt; rcases hf r hr with h1 | h2 <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_CTRS]; omega)).trans (h.ctr l)
  carried c hc :=
    ⟨(hm _ fun r hr => by rcases hf r hr with h1 | h2 <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_CARRY]; omega)).trans (h.carried c hc).1,
     (hm _ fun r hr => by rcases hf r hr with h1 | h2 <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_CARRY]; omega)).trans (h.carried c hc).2⟩
  chains i hi := (h.chains i hi).of_memEqOutside hm
    (fun r hr => by rcases hn r hr with h1 | h2 <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, slotA]; omega))
    (fun r hr => by rcases hn r hr with h1 | h2 <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, slotA]; omega))
    (fun r hr => by rcases hn r hr with h1 | h2 <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, slotA]; omega))
  nodes i hi := (h.nodes i hi).of_memEqOutside hm
    (fun r hr => by rcases hn r hr with h1 | h2 <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, mnodeA]; omega))
    (fun r hr => by rcases hn r hr with h1 | h2 <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, mnodeA]; omega))
    (fun r hr => by rcases hn r hr with h1 | h2 <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, mnodeA]; omega))

theorem rodataAt_of_memEqOutside {s t : MachineState} {rs : List (Nat × Nat)} (h : RodataAt s) (hm : MemEqOutside rs s t)
    (hd : ∀ r ∈ rs, r.2 ≤ RODATA_LO) : RodataAt t := fun i hi => by
  rw [hm _ (fun r hr => by
    have := hd r hr; right; rw [bv_ofNat_toNat_of_lt (by simp only [RODATA_LO]; omega)]; simp only [RODATA_LO] at *; omega)]
  exact h i hi

theorem SigBytesAt.of_memEqOutside {s t : MachineState} {p : ParsedSig} {n : Nat} {rs : List (Nat × Nat)}
    (hn : n ≤ 2790) (h : SigBytesAt s p n) (hm : MemEqOutside rs s t)
    (hdisj : ∀ r ∈ rs, 0xb38 ≤ r.1 ∨ r.2 ≤ 0x50) : SigBytesAt t p n := by
  intro k hk
  unfold MachineState.getByte
  have hka : (0x50#64 + BitVec.ofNat 64 k).toNat = 0x50 + k := by
    rw [BitVec.toNat_add, show (0x50#64 : Word).toNat = 0x50 from rfl,
      bv_ofNat_toNat_of_lt (by omega)]; omega
  have hal : (alignToDword (0x50#64 + BitVec.ofNat 64 k)).toNat = ((0x50 + k) / 8) * 8 := by
    rw [alignToDword_toNat, hka]; omega
  rw [hm _ (fun r hr => by rcases hdisj r hr with h1 | h2 <;> (rw [hal]; omega))]
  exact h k hk

theorem SmallDigsAt.of_memEqOutside {s t : MachineState} {p : ParsedSig} {rs : List (Nat × Nat)}
    (h : SmallDigsAt s p) (hm : MemEqOutside rs s t)
    (hdisj : ∀ r ∈ rs, 0x1fa0 ≤ r.1 ∨ r.2 ≤ 0x1a00) : SmallDigsAt t p := by
  intro k hk
  rw [hm _ (fun r hr => by rcases hdisj r hr with h1 | h2 <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SMALL_DIGS]; omega))]
  exact h k hk

/-! ### Calls -/

/-- A `jal ra` of `pack_sig` to `tgt`. -/
theorem pk_call {image : Image} {code : List (BitVec 32)} {base : Word} (hc : CodeAt image base code) (idx : Nat) (w : BitVec 32) (imm : BitVec 21) (tgt : Word)
    (hw : code[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x1 imm)))
    (htgt : base + BitVec.ofNat 64 (4 * idx) + signExtend21 imm = tgt) (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * idx)) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = tgt ∧ (∀ r, r ≠ .x1 → t.getReg r = s.getReg r) ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x1 &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * (idx + 1)) := by
  refine ⟨(s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 imm), Steps.of_jal_ra (by rw [CodeAt.fetch_at hc idx w hw s hpc, hdec]), ?_, ?_, ?_, ?_⟩
  · dsimp only [MachineState.setPC]; rw [hpc, htgt]
  · intro r hr; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
  · intro a; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
  · rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc]
    have h4 : base + BitVec.ofNat 64 (4 * idx) + 4#64 = base + BitVec.ofNat 64 (4 * (idx + 1)) := by
      rw [BitVec.add_assoc, show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add, show 4 * idx + 4 = 4 * (idx + 1) by omega]
    rw [h4]; exact bv_ret_align hc (idx + 1)

theorem ps_call_store_le_bytes
    (idx : Nat) (w : BitVec 32) (imm : BitVec 21)
    (hw : CODE_pack_sig[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x1 imm)))
    (htgt : SG_PC_pack_sig + BitVec.ofNat 64 (4 * idx) + signExtend21 imm = SG_PC_store_le_bytes)
    (s : MachineState) (hpc : s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * idx))
    (ptr val : Word) (n : Nat) (hn1 : 1 ≤ n) (hn8 : n ≤ 8)
    (hlo : 0x50 ≤ ptr.toNat) (hhi : ptr.toNat + n ≤ 0xb38)
    (ha0 : s.getReg .x10 = ptr) (ha1 : s.getReg .x11 = val) (ha2 : s.getReg .x12 = BitVec.ofNat 64 n) :
    ∃ t : MachineState,
      Steps signImage s (3 + 4 * n) (3 + 4 * n) t ∧
      t.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * (idx + 1)) ∧
      RegsPreserved (.x1 :: storeLeBytesClob) s t ∧
      MemEqOutside [(0x50, 0xb38)] s t ∧
      (∀ i < n, t.getByte (ptr + BitVec.ofNat 64 i) = val.extractLsb' (8 * i) 8) ∧
      (∀ a : Word, (∀ i < n, a ≠ ptr + BitVec.ofNat 64 i) → t.getByte a = s.getByte a) := by
  obtain ⟨s1, hjal, hs1pc, hs1r, hs1m, hra⟩ := pk_call codeAt_SG_pack_sig idx w imm _ hw hdec htgt s hpc
  obtain ⟨t, hst, htpc, htpr, hbyt, hbytOut, hmemOut⟩ :=
    storeLeBytes_spec codeAt_SG_store_le_bytes s1 hs1pc ptr val n hn1 hn8 (by omega)
      ((hs1r .x10 (by decide)).trans ha0) ((hs1r .x11 (by decide)).trans ha1) ((hs1r .x12 (by decide)).trans ha2)
  refine ⟨t, Steps.of_eq (hjal.trans hst) (by omega) (by omega), htpc.trans hra, ?_, ?_, hbyt, fun a ha => ?_⟩
  · intro r hr
    rw [htpr r (fun h => hr (List.mem_cons_of_mem _ h)), hs1r r (fun h => hr (h ▸ List.mem_cons_self ..))]
  · intro wa hwa
    have hwa' := hwa (0x50, 0xb38) (List.mem_cons_self ..)
    dsimp only at hwa'
    rw [hmemOut wa (fun i hi heq => by
      have hn := congrArg BitVec.toNat heq
      rw [alignToDword_toNat, BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at hn
      omega), hs1m]
  · rw [hbytOut a ha]; unfold MachineState.getByte; rw [hs1m]

private def malPre  : List (BitVec 32) := CODE_muladd_limbs32.take 5
private def malIter : List (BitVec 32) := (CODE_muladd_limbs32.drop 5).take 9

shrincs_block malPreSym  := symRun {} malPre  0x1000#64 8
shrincs_block malIterSym := symRun {} malIter 0x1000#64 12

private theorem malIndepPre  : allPcIndep malPre  = true := rfl
private theorem malIndepIter : allPcIndep malIter = true := rfl

private theorem malPresPre  : regFilePreserved [.x5, .x6, .x7] malPreSym.res.st.regs = true := rfl
private theorem malPresIter : regFilePreserved [.x5, .x7, .x28, .x29] malIterSym.res.st.regs = true := rfl
private theorem malMemPre   : malPreSym.res.st.mem = [] := rfl

private theorem mulAddLimbs32_drop (D : Nat) (ls : List Nat) (k c : Nat) (hk : k < ls.length) :
    let l := ls.getD k 0
    let v := l * D + c
    FracCodec.mulAddLimbs32 D (ls.drop k) c =
      (v % 2 ^ 32 :: (FracCodec.mulAddLimbs32 D (ls.drop (k + 1)) (v / 2 ^ 32)).1,
       (FracCodec.mulAddLimbs32 D (ls.drop (k + 1)) (v / 2 ^ 32)).2) := by
  have hcons : ls.drop k = ls[k] :: ls.drop (k + 1) := List.drop_eq_getElem_cons hk
  have hget : ls.getD k 0 = ls[k] := by simp [List.getD_eq_getElem?_getD, hk]
  dsimp only; rw [hcons, hget, FracCodec.mulAddLimbs32]

private theorem muladd_loop {image : Image} (hc : CodeAt image SG_PC_muladd_limbs32 CODE_muladd_limbs32)
    (D : Nat) (hD : D ≤ 2 ^ 32) (ls : List Nat) (hlen : ls.length = 44) (hok : FracCodec.LimbsOK ls) :
    ∀ (rem k c : Nat), k + rem = 44 → rem > 0 → c < 2 ^ 32 →
    ∀ (s : MachineState),
      s.pc = SG_PC_muladd_limbs32 + 0x14#64 →
      s.getReg .x10 = BitVec.ofNat 64 D →
      s.getReg .x5 = ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * k) →
      s.getReg .x6 = ADDR_SMALL_LIMBS + 352#64 →
      s.getReg .x7 = BitVec.ofNat 64 c →
      (∀ i, k ≤ i → i < 44 → s.getMem (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 (ls.getD i 0)) →
      ∃ t : MachineState,
        Steps image s (9 * rem) (12 * rem) t ∧
        t.pc = SG_PC_muladd_limbs32 + 0x38#64 ∧
        RegsPreserved [.x5, .x7, .x28, .x29] s t ∧
        MemEqOutside [(0x1800 + 8 * k, 0x1960)] s t ∧
        (∀ i < rem, t.getMem (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * (k + i))) =
          BitVec.ofNat 64 ((FracCodec.mulAddLimbs32 D (ls.drop k) c).1.getD i 0)) := by
  intro rem; induction rem with
  | zero => intro _ _ _ hpos; omega
  | succ rem' ih =>
    intro k c hkrem _ hcLt s hpc ha0 h5 h6 h7 hmem
    have hms : MEMORY_BYTES = 0x1000000 := rfl
    set base := SG_PC_muladd_limbs32
    have hptrN : (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * k)).toNat = 0x1800 + 8 * k := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SMALL_LIMBS]; omega
    have hst := symRun_reloc malIterSym malIndepIter (CodeAt.sub hc 5 9 (by decide)) s hpc
      (by dsimp only [Result.obligs, Oblig.all, malIterSym.res, Oblig.holds, Addr.eval, E.eval]
          rw [h5, BitVec.add_zero]
          exact pkAcc (by rw [hptrN]; omega) (by rw [hptrN]; omega))
    set s1 := malIterSym.res.st.toState s (malIterSym.res.pc.eval s + ((base + 0x14#64) - 0x1000#64))
    have hs1pr : RegsPreserved [.x5, .x7, .x28, .x29] s s1 := regsPreserved_of_sym malPresIter s _
    have hs1m : MemEqOutside [(0x1800 + 8 * k, 0x1800 + 8 * k + 8)] s s1 := by
      apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [malIterSym.res] at hkv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
      dsimp only [Addr.eval, E.eval]; rw [h5, BitVec.add_zero]; intro heq; subst heq
      rcases ha _ (List.mem_cons_self ..) with h | h <;> (dsimp only at h; rw [hptrN] at h; omega)
    have hl_lt : ls.getD k 0 < 2 ^ 32 := by
      have hk44 : k < ls.length := by omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk44, Option.getD_some]
      exact hok ls[k] (List.getElem_mem hk44)
    have hno := FracCodec.mulAddStep_noOverflow hD hl_lt hcLt
    set l := ls.getD k 0
    set v := l * D + c
    have hv_eq : s.getMem (s.getReg .x5) * s.getReg .x10 + s.getReg .x7 = BitVec.ofNat 64 v := by
      rw [h5, hmem k le_rfl (by omega), ha0, h7]
      apply BitVec.eq_of_toNat_eq
      have hlD : l * D < 2 ^ 64 := by omega
      rw [BitVec.toNat_add, BitVec.toNat_mul, bv_ofNat_toNat_of_lt (by omega : l < 2 ^ 64),
        bv_ofNat_toNat_of_lt (by omega : D < 2 ^ 64), bv_ofNat_toNat_of_lt (by omega : c < 2 ^ 64),
        bv_ofNat_toNat_of_lt hno.1, Nat.mod_eq_of_lt hlD, Nat.mod_eq_of_lt hno.1]
    have hs1_5 : s1.getReg .x5 = ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * (k + 1)) := by
      rw [SymState.toState_getReg]; dsimp only [malIterSym.res, RegFile.get, E.eval, BinOp.eval]
      rw [h5, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hs1_7 : s1.getReg .x7 = BitVec.ofNat 64 (v / 2 ^ 32) := by
      rw [SymState.toState_getReg]; dsimp only [malIterSym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
      rw [hv_eq, show (32#64 : Word).toNat % 64 = 32 from rfl, bv_srli_toNat, bv_ofNat_toNat_of_lt hno.1]
    have hs1_cur : s1.getMem (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * k)) = BitVec.ofNat 64 (v % 2 ^ 32) := by
      rw [SymState.toState_getMem]; dsimp only [malIterSym.res]
      rw [pkMem_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [h5, BitVec.add_zero])]
      dsimp only [E.eval, BinOp.eval, Addr.eval]
      rw [hv_eq, show (32#64 : Word).toNat % 64 = 32 from rfl, bv_slli32_srli32, bv_ofNat_toNat_of_lt hno.1]
    have hdrop := mulAddLimbs32_drop D ls k c (by omega)
    cases rem' with
    | zero =>
      have hk43 : k = 43 := by omega
      have hs1pc : s1.pc = base + 0x38#64 := by
        rw [SymState.toState_pc]; dsimp only [malIterSym.res]
        rw [pkIte_false (by
          dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [h5, h6]
          simp [BitVec.ult, ADDR_SMALL_LIMBS]; omega)]
        dsimp only [E.eval]; exact bv_reloc_off base 0x14#64 0x1024#64 0x38#64 (by decide)
      refine ⟨s1, Steps.of_eq hst (by dsimp only [malIterSym.res]) (by dsimp only [malIterSym.res]),
        hs1pc, hs1pr, hs1m.pkWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., le_rfl, by omega⟩), ?_⟩
      intro i hi; have hi0 : i = 0 := by omega
      subst hi0; rw [Nat.add_zero, hs1_cur, hdrop]; rfl
    | succ rem'' =>
      have hs1pc : s1.pc = base + 0x14#64 := by
        rw [SymState.toState_pc]; dsimp only [malIterSym.res]
        rw [pkIte_true (by
          dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [h5, h6]
          simp [BitVec.ult, ADDR_SMALL_LIMBS]; omega)]
        dsimp only [E.eval]; exact bv_reloc_off base 0x14#64 0x1000#64 0x14#64 (by decide)
      obtain ⟨t, hst2, htpc, htpr, htm2, htmem⟩ := ih (k + 1) (v / 2 ^ 32) (by omega) (by omega) hno.2 s1 hs1pc
        ((hs1pr .x10 (by simp)).trans ha0) hs1_5 ((hs1pr .x6 (by simp)).trans h6) hs1_7
        (fun i hi1 hi2 => (hs1m _ (fun r hr => by
          simp at hr; subst hr; right; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SMALL_LIMBS]; omega)).trans
          (hmem i (by omega) hi2))
      refine ⟨t, Steps.of_eq (hst.trans hst2) (by dsimp only [malIterSym.res]; omega) (by dsimp only [malIterSym.res]; omega),
        htpc, hs1pr.pkComp htpr,
        (hs1m.pkWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., le_rfl, by omega⟩)).trans
          (htm2.pkWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., by omega, le_rfl⟩)), ?_⟩
      intro i hi
      cases i with
      | zero =>
        rw [Nat.add_zero, htm2 _ (fun r hr => by simp at hr; subst hr; left; rw [hptrN]; omega), hs1_cur, hdrop]; rfl
      | succ i' =>
        rw [show k + (i' + 1) = (k + 1) + i' by omega, htmem i' (by omega), hdrop]; rfl

theorem muladdLimbs32_spec {image : Image} (hc : CodeAt image SG_PC_muladd_limbs32 CODE_muladd_limbs32)
    (D carry : Nat) (ls : List Nat) (hD : D ≤ 2 ^ 32) (hcarry : carry < 2 ^ 32)
    (s : MachineState) (hpc : s.pc = SG_PC_muladd_limbs32)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 D) (ha1 : s.getReg .x11 = BitVec.ofNat 64 carry)
    (hls : LimbsAt s ls) :
    ∃ t : MachineState,
      Steps image s 402 534 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved [.x5, .x6, .x7, .x28, .x29] s t ∧
      MemEqOutside [(0x1800, 0x1960)] s t ∧
      LimbsAt t (FracCodec.mulAddLimbs32 D ls carry).1 := by
  set base := SG_PC_muladd_limbs32
  have hstPre := symRun_reloc malPreSym malIndepPre (CodeAt.sub hc 0 5 (by decide)) s hpc (by trivial)
  set s1 := malPreSym.res.st.toState s (malPreSym.res.pc.eval s + ((base + 0#64) - 0x1000#64))
  have hs1pc : s1.pc = base + 0x14#64 := by
    rw [SymState.toState_pc]; dsimp only [malPreSym.res, E.eval]; exact bv_reloc_off base 0#64 0x1014#64 0x14#64 (by decide)
  have hs1pr : RegsPreserved [.x5, .x6, .x7] s s1 := regsPreserved_of_sym malPresPre s _
  have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil malMemPre s _
  obtain ⟨s2, hstL, hs2pc, hs2pr, hs2m, hs2limbs⟩ := muladd_loop hc D hD ls hls.1 hls.2.1 44 0 carry rfl (by decide) hcarry s1 hs1pc
    ((hs1pr .x10 (by simp)).trans ha0)
    (by rw [SymState.toState_getReg]; dsimp only [malPreSym.res, RegFile.get, E.eval, BinOp.eval]; decide)
    (by rw [SymState.toState_getReg]; dsimp only [malPreSym.res, RegFile.get, E.eval, BinOp.eval]; decide)
    (by rw [SymState.toState_getReg]; dsimp only [malPreSym.res, RegFile.get, E.eval, BinOp.eval]; exact ha1)
    (fun i _ hi => (hs1m _).trans (hls.2.2 i hi))
  have hret := Steps.of_ret hc 14 rfl s2 hs2pc
  set t := s2.setPC (s2.getReg .x1 &&& ~~~1#64)
  have hok' := (FracCodec.mulAddLimbs32_ok hD hls.2.1 hcarry).1
  refine ⟨t, Steps.of_eq ((hstPre.trans hstL).trans hret) (by dsimp only [malPreSym.res]) (by dsimp only [malPreSym.res]),
    by dsimp only [t, MachineState.setPC]; rw [hs2pr .x1 (by simp), hs1pr .x1 (by simp)],
    fun r hr => by
      dsimp only [t]; rw [MachineState.getReg_setPC, hs2pr r (fun h => hr (by revert h; cases r <;> decide)),
        hs1pr r (fun h => hr (by revert h; cases r <;> decide))],
    fun a ha => by dsimp only [t]; rw [MachineState.getMem_setPC, hs2m a ha, hs1m a],
    ⟨by rw [FracCodec.length_mulAddLimbs32, hls.1], hok', fun i hi => by
      dsimp only [t]; rw [MachineState.getMem_setPC]; simpa using hs2limbs i hi⟩⟩

/-- A call of `muladd_limbs32` when the result fits. -/
theorem ps_call_muladd
    (idx : Nat) (w : BitVec 32) (imm : BitVec 21)
    (hw : CODE_pack_sig[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x1 imm)))
    (htgt : SG_PC_pack_sig + BitVec.ofNat 64 (4 * idx) + signExtend21 imm = SG_PC_muladd_limbs32)
    (D carry : Nat) (ls : List Nat) (hD : D ≤ 2 ^ 32) (hcarry : carry < 2 ^ 32)
    (hfit : FracCodec.ofLimbs ls * D + carry < 2 ^ (32 * 44))
    (s : MachineState) (hpc : s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * idx))
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 D) (ha1 : s.getReg .x11 = BitVec.ofNat 64 carry)
    (hls : LimbsAt s ls) :
    ∃ (ls' : List Nat) (t : MachineState),
      Steps signImage s 403 535 t ∧
      t.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * (idx + 1)) ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x28, .x29] s t ∧
      MemEqOutside [(0x1800, 0x1960)] s t ∧
      LimbsAt t ls' ∧
      FracCodec.ofLimbs ls' = FracCodec.ofLimbs ls * D + carry := by
  obtain ⟨s1, hjal, hs1pc, hs1r, hs1m, hra⟩ := pk_call codeAt_SG_pack_sig idx w imm _ hw hdec htgt s hpc
  obtain ⟨t, hst, htpc, htpr, htm, htls⟩ := muladdLimbs32_spec codeAt_SG_muladd_limbs32 D carry ls hD hcarry s1 hs1pc
    ((hs1r .x10 (by decide)).trans ha0) ((hs1r .x11 (by decide)).trans ha1) (hls.of_memEq hs1m)
  have hsp := FracCodec.mulAddLimbs32_spec D ls carry
  rw [hls.1] at hsp
  have hc0 : (FracCodec.mulAddLimbs32 D ls carry).2 = 0 := by
    by_contra hne
    have hge : 2 ^ (32 * 44) ≤ 2 ^ (32 * 44) * (FracCodec.mulAddLimbs32 D ls carry).2 :=
      Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hne)
    omega
  rw [hc0, Nat.mul_zero, Nat.add_zero] at hsp
  refine ⟨(FracCodec.mulAddLimbs32 D ls carry).1, t,
    Steps.of_eq (hjal.trans hst) (by decide) (by decide), htpc.trans hra, fun r hr => ?_, fun a ha => (htm a ha).trans (hs1m a), htls, hsp⟩
  rw [htpr r (fun h => hr (List.mem_cons_of_mem _ h)), hs1r r (fun h => hr (h ▸ List.mem_cons_self ..))]

end ShrincsGolfCandidate.S2795.Machine.PackSig
