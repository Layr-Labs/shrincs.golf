import ShrincsGolfCandidate.Bgs4.Machine.SignStart
import ShrincsGolfCandidate.Bgs4.Machine.BuildTreeSign
import ShrincsGolfCandidate.Bgs4.Machine.BuildTreeSkip

/-!
# `S = 2,883 B` signer: the hypertree phase of `_start` (`SignHt.lean`)

`signCode[227..304)` (`0x138c..0x14c0`):

- word `227` `li gp, 0`;
- `sign_ht_loop` (word `228`): `HT_PARAMS[gp]` (`s3 = h`, `s10 = L`, `s11 = w - 1`, `s5 = radix`), `s4 = leaf`,
  `s2 = tree`, `HBUF w1..w7 ← tree, lo128(CHILD[0]), lo128(CHILD[1]), 0, 0`, `s1 = w0` base, `s0 = 0`;
- `sign_hwots_loop` (word `267`): `w0 ← s1 | s0 << 24`, `ecall` (`H_wots`), `call decode_wots`, `bnez a0, ok`,
  `s0 += 1`, `blt s0, s5, loop`, `j memo_reject`;
- `sign_hwots_ok` (word `283..299`): `CTRS[6] ← step1Idx`, `CTRS[1 + gp] ← ctr mod 0x4a000` (inline
  `lui t1, 0x4a; remu s0, s0, t1; sd s0, 0(t0)`, so the stored counter is the transmitted digit
  `ctr % htWireRadix l`), `s5 = OB`, `s0 = AB`, `s1 = gp`, `call ht_build_tree`, `tp ← s2`, `gp += 1`,
  `blt gp, 4, sign_ht_loop`; falls through to `call pack_sig` (word `304`).

Main result: `ht_spec` (lockstep against `Scheme.signHtLoopE … 4 pos cur [] [] [] []`).
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.SignHt

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs
open ShrincsGolfCandidate.Bgs4.Machine.CodebookHelpers
open ShrincsGolfCandidate.Bgs4.Machine.SignStart
open ShrincsGolfCandidate.Bgs4.Machine.BgsTree (Steps.of_jal_ra_code)

set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false

/-! ### 1. Code slices and blocks -/

/-- `signCode[i, i + n)`. -/
def hb (i n : Nat) : List (BitVec 32) := (signCode.drop i).take n

shrincs_block tSymLi := symRun {} (hb 227 1) 0x1000#64 4
shrincs_block tSymPre := symRun {} (hb 228 39) 0x1000#64 50
shrincs_block tSymW := symRun {} (hb 267 9) 0x1000#64 14
shrincs_block tSymMv := symRun {} (hb 277 1) 0x1000#64 4
shrincs_block tSymBr := symRun {} (hb 279 1) 0x1000#64 4
shrincs_block tSymNx := symRun {} (hb 280 2) 0x1000#64 6
shrincs_block tSymJ := symRun {} (hb 282 1) 0x1000#64 4
shrincs_block tSymOk1 := symRun {} (hb 283 9) 0x1000#64 16
shrincs_block tSymOk2 := symRun {} (hb 292 7) 0x1000#64 16
shrincs_block tSymPost := symRun {} (hb 300 4) 0x1000#64 8

theorem tIndepLi : allPcIndep (hb 227 1) = true := rfl
theorem tIndepPre : allPcIndep (hb 228 39) = true := rfl
theorem tIndepW : allPcIndep (hb 267 9) = true := rfl
theorem tIndepMv : allPcIndep (hb 277 1) = true := rfl
theorem tIndepBr : allPcIndep (hb 279 1) = true := rfl
theorem tIndepNx : allPcIndep (hb 280 2) = true := rfl
theorem tIndepJ : allPcIndep (hb 282 1) = true := rfl
theorem tIndepOk1 : allPcIndep (hb 283 9) = true := rfl
theorem tIndepOk2 : allPcIndep (hb 292 7) = true := rfl
theorem tIndepPost : allPcIndep (hb 300 4) = true := rfl

theorem tPresLi : regFilePreserved [.x3] tSymLi.res.st.regs = true := rfl
theorem tPresPre : regFilePreserved [.x5, .x6, .x7, .x8, .x9, .x18, .x19, .x20, .x21, .x26, .x27, .x28]
    tSymPre.res.st.regs = true := rfl
theorem tPresW : regFilePreserved [.x5, .x6, .x10, .x11, .x12] tSymW.res.st.regs = true := rfl
theorem tPresMv : regFilePreserved [.x10] tSymMv.res.st.regs = true := rfl
theorem tPresBr : regFilePreserved [] tSymBr.res.st.regs = true := rfl
theorem tPresNx : regFilePreserved [.x8] tSymNx.res.st.regs = true := rfl
theorem tPresJ : regFilePreserved [] tSymJ.res.st.regs = true := rfl
theorem tPresOk1 : regFilePreserved [.x5, .x6, .x8] tSymOk1.res.st.regs = true := rfl
theorem tPresOk2 : regFilePreserved [.x5, .x6, .x8, .x9, .x21] tSymOk2.res.st.regs = true := rfl
theorem tPresPost : regFilePreserved [.x3, .x4, .x5] tSymPost.res.st.regs = true := rfl

theorem tMemNilLi : tSymLi.res.st.mem = [] := rfl
theorem tMemNilMv : tSymMv.res.st.mem = [] := rfl
theorem tMemNilBr : tSymBr.res.st.mem = [] := rfl
theorem tMemNilNx : tSymNx.res.st.mem = [] := rfl
theorem tMemNilJ : tSymJ.res.st.mem = [] := rfl
theorem tMemNilOk2 : tSymOk2.res.st.mem = [] := rfl
theorem tMemNilPost : tSymPost.res.st.mem = [] := rfl

theorem tcLi : CodeAt signImage 0x138c#64 (hb 227 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcPre : CodeAt signImage 0x1390#64 (hb 228 39) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcW : CodeAt signImage 0x142c#64 (hb 267 9) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcEcall : CodeAt signImage 0x1450#64 (hb 276 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcMv : CodeAt signImage 0x1454#64 (hb 277 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcCdw : CodeAt signImage 0x1458#64 (hb 278 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcBr : CodeAt signImage 0x145c#64 (hb 279 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcNx : CodeAt signImage 0x1460#64 (hb 280 2) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcJ : CodeAt signImage 0x1468#64 (hb 282 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcOk1 : CodeAt signImage 0x146c#64 (hb 283 9) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcOk2 : CodeAt signImage 0x1490#64 (hb 292 7) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcCbt : CodeAt signImage 0x14ac#64 (hb 299 1) := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem tcPost : CodeAt signImage 0x14b0#64 (hb 300 4) := CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem pc_htLoop : AutoLayout.SG_PC_sign_ht_loop = 0x1390#64 := rfl
theorem pc_hwLoop : AutoLayout.SG_PC_sign_hwots_loop = 0x142c#64 := rfl
theorem pc_hwOk : AutoLayout.SG_PC_sign_hwots_ok = 0x146c#64 := rfl
theorem pc_memoReject : AutoLayout.SG_PC_memo_reject = 0x2710#64 := rfl

/-! ### 2. Helpers -/

theorem sh1 : (1#64 : Word).toNat % 64 = 1 := rfl
theorem sh3 : (3#64 : Word).toNat % 64 = 3 := rfl
theorem sh7 : (7#64 : Word).toNat % 64 = 7 := rfl
theorem sh8 : (8#64 : Word).toNat % 64 = 8 := rfl
theorem sh12 : (12#64 : Word).toNat % 64 = 12 := rfl
theorem sh24 : (24#64 : Word).toNat % 64 = 24 := rfl
theorem sh48 : (48#64 : Word).toNat % 64 = 48 := rfl

theorem htp_addr (l k : Nat) (_hl : l < 4) (_hk : k < 128) :
    (BitVec.ofNat 64 l <<< 7) + BitVec.ofNat 64 (11264 + k) =
      ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    show ADDR_HT_PARAMS.toNat = 11264 from rfl]
  omega

theorem htp_toNat (l k : Nat) (hl : l < 4) (hk : k < 128) :
    ((BitVec.ofNat 64 l <<< 7) + BitVec.ofNat 64 (11264 + k)).toNat = 11264 + 128 * l + k := by
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega

theorem htp_valid (l k : Nat) (hl : l < 4) (hk : k < 128) (hk8 : k % 8 = 0) :
    accessValid ((BitVec.ofNat 64 l <<< 7) + BitVec.ofNat 64 (11264 + k)) 8 = true :=
  accessValid_of_nat _ 8 (by rw [htp_toNat l k hl hk]; unfold MEMORY_BYTES; omega)
    (by rw [htp_toNat l k hl hk]; omega)

/-- The `HT_PARAMS[l]` cells read by `_start`, in the symbolic executor's address form. -/
theorem htp_mem (s : MachineState) (l : Nat) (hl : l < 4) (ht : HtParamsTableAt s) :
    s.getMem (BitVec.ofNat 64 l <<< 7 + 11264#64) = BitVec.ofNat 64 (htHeight l) ∧
    s.getMem (BitVec.ofNat 64 l <<< 7 + 11272#64) = BitVec.ofNat 64 (htL l) ∧
    s.getMem (BitVec.ofNat 64 l <<< 7 + 11280#64) = BitVec.ofNat 64 (htW l) ∧
    s.getMem (BitVec.ofNat 64 l <<< 7 + 11328#64) = BitVec.ofNat 64 (htMaxCtr l) ∧
    s.getMem (BitVec.ofNat 64 l <<< 7 + 11336#64) = BitVec.ofNat 64 (14 + htOthBase l) ∧
    s.getMem (BitVec.ofNat 64 l <<< 7 + 11368#64) = BitVec.ofNat 64 (139 + htAuthBase l) := by
  have h := ht l hl
  simp only at h
  obtain ⟨h0, h1, h2, _, _, _, _, _, h8, h9, _, h11⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show (11264#64 : Word) = BitVec.ofNat 64 (11264 + 0) from rfl, htp_addr l 0 hl (by omega),
      show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact h0
  · rw [show (11272#64 : Word) = BitVec.ofNat 64 (11264 + 8) from rfl, htp_addr l 8 hl (by omega)]; exact h1
  · rw [show (11280#64 : Word) = BitVec.ofNat 64 (11264 + 16) from rfl, htp_addr l 16 hl (by omega)]; exact h2
  · rw [show (11328#64 : Word) = BitVec.ofNat 64 (11264 + 64) from rfl, htp_addr l 64 hl (by omega)]; exact h8
  · rw [show (11336#64 : Word) = BitVec.ofNat 64 (11264 + 72) from rfl, htp_addr l 72 hl (by omega)]; exact h9
  · rw [show (11368#64 : Word) = BitVec.ofNat 64 (11264 + 104) from rfl, htp_addr l 104 hl (by omega)]; exact h11

theorem bv_mask_eq (a h : Nat) (ha : a < 2 ^ 64) (hh : h < 64) :
    BitVec.ofNat 64 a &&& (1#64 <<< ((BitVec.ofNat 64 h).toNat % 64) + 0xffffffffffffffff#64) =
      BitVec.ofNat 64 (a % 2 ^ h) := by
  have h2 : 2 ^ h < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hh
  have h1 : 1 ≤ 2 ^ h := Nat.one_le_two_pow
  have hm : (1#64 <<< ((BitVec.ofNat 64 h).toNat % 64) + 0xffffffffffffffff#64) = BitVec.ofNat 64 (2 ^ h - 1) := by
    rw [bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt hh,
      show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_shl, Nat.one_mul,
      show (0xffffffffffffffff#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 1) from rfl, bv_ofNat_add_neg_nat h1 h2]
  rw [hm]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt (by omega),
    bv_ofNat_toNat_of_lt (lt_of_le_of_lt (Nat.mod_le _ _) ha), Nat.and_two_pow_sub_one_eq_mod]

theorem bv_shr_eq (a h : Nat) (ha : a < 2 ^ 64) (hh : h < 64) :
    BitVec.ofNat 64 a >>> ((BitVec.ofNat 64 h).toNat % 64) = BitVec.ofNat 64 (a / 2 ^ h) := by
  rw [bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt hh, bv_ofNat_shr ha]

theorem nodeHiBit_lt2 (nd : Node) : nodeHiBit nd < 2 := by unfold nodeHiBit; split <;> decide

/-- `s1` (`w0` without the counter) as `sign_ht_loop` computes it. -/
def hwBase (l leaf : Nat) (cur : Node × Node) : Word :=
  (((((BitVec.ofNat 64 (nodeHiBit cur.1) ||| (BitVec.ofNat 64 (nodeHiBit cur.2) <<< 1)) <<< 48) ||| 4#64) |||
    (BitVec.ofNat 64 l <<< 8)) ||| (BitVec.ofNat 64 leaf <<< 12))

theorem or5_perm (X Y Z W V : Word) :
    ((((X ||| Y) ||| Z) ||| W) ||| V) = ((((Y ||| Z) ||| W) ||| V) ||| X) := by ac_rfl

theorem hw_w0 (l leaf ctr : Nat) (cur : Node × Node) (hl : l < 16) (hlf : leaf < 4096) (hc : ctr < 2 ^ 24) :
    hwBase l leaf cur ||| (BitVec.ofNat 64 ctr <<< 24) =
      BitVec.ofNat 64 (TAG_H_WOTS + (l % 16) * 2 ^ 8 + (leaf % 4096) * 2 ^ 12 + (ctr % 2 ^ 24) * 2 ^ 24 +
        nodeHiBit cur.1 * 2 ^ 48 + nodeHiBit cur.2 * 2 ^ 49) := by
  have hn1 := nodeHiBit_lt2 cur.1
  have hn2 := nodeHiBit_lt2 cur.2
  unfold hwBase
  rw [or5_perm, bv_or_shift_eq_add (k := 1) hn1 (by decide) (by omega),
    show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_or_shift_eq_add (k := 8) (by decide) (by decide) (by omega),
    bv_or_shift_eq_add (k := 12) (by omega) (by decide) (by omega),
    bv_or_shift_eq_add (k := 24) (by omega) (by decide) (by omega),
    bv_or_shift_eq_add (k := 48) (by omega) (by decide) (by omega)]
  congr 1
  rw [Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hlf, Nat.mod_eq_of_lt hc]
  unfold TAG_H_WOTS; ring

theorem ctrs_addr (l : Nat) (hl : l < 4) :
    (BitVec.ofNat 64 l + 1#64) <<< 3 + 4944#64 = BitVec.ofNat 64 (0x1350 + 8 * (1 + l)) := by
  interval_cases l <;> decide

theorem searchLoop_succ' {β : Type} (inputs : Nat → Query) (decode : BitVec 256 → Option β)
    (fuel ctr : Nat) :
    searchLoop inputs decode (fuel + 1) ctr =
      (hQuery (inputs ctr) >>= fun ans =>
        match decode ans with
        | some v => pure (some (ctr, v))
        | none => searchLoop inputs decode fuel (ctr + 1)) := rfl

/-! ### 3. The ideal layer body -/

/-- One HT layer of `signHtLoopE` (counter search, then the layer tree), without the recursive call. -/
def htLayerM (skSeed : BitVec 128) (l remPos : Nat) (cur : Node × Node) :
    OracleComp HashSpec (Option (Nat × WotsDigits × ((Node × Node) × List Node × List Node))) := do
  let found ← searchLoop (fun c => wireHWots l (remPos / 2 ^ htHeight l) (remPos % 2 ^ htHeight l) c cur.1 cur.2)
    (decodeHWots l) (htMaxCtr l) 0
  match found with
  | none => pure none
  | some (ctrL, vHt) => do
      let r ← htLayerSignM skSeed l (remPos / 2 ^ htHeight l) (remPos % 2 ^ htHeight l) (htVf vHt)
      pure (some (ctrL, vHt, r))

theorem signHtLoopE_succ (skSeed : BitVec 128) (rem remPos : Nat) (cur : Node × Node)
    (s1s oths auths : List Node) (ctrs : List Nat) :
    signHtLoopE skSeed (rem + 1) remPos cur s1s oths auths ctrs =
      (htLayerM skSeed (D_LAYERS - (rem + 1)) remPos cur >>= fun o =>
        match o with
        | none => pure (Sum.inl (D_LAYERS - (rem + 1)))
        | some (ctrL, vHt, r) =>
            signHtLoopE skSeed rem (remPos / 2 ^ htHeight (D_LAYERS - (rem + 1))) r.1
              (s1s ++ [r.2.2.getD (step1Idx (D_LAYERS - (rem + 1)) vHt) 0])
              (oths ++ removeAt (step1Idx (D_LAYERS - (rem + 1)) vHt) r.2.2)
              (auths ++ r.2.1) (ctrL :: ctrs)) := by
  simp only [signHtLoopE, htLayerM, bind_assoc]
  congr 1
  funext found
  rcases found with _ | ⟨ctrL, vHt⟩
  · simp
  · simp only [bind_assoc, pure_bind]

/-! ### 4. One `H_wots` trial (`sign_hwots_loop` → `bnez a0`) -/

def hwClobT : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]
def hwClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]
def hwMem : List (Nat × Nat) := [(0x1000, 0x1008), (0x1200, 0x1220), (0x1300, 0x1318)]

/-- `HBUF w1..w7` of the merged `H_wots` query. -/
def HbufTail (s : MachineState) (tree : Nat) (cur : Node × Node) : Prop :=
  s.getMem 4104#64 = BitVec.ofNat 64 tree ∧ s.getMem 4112#64 = nodeLo0 cur.1 ∧
  s.getMem 4120#64 = nodeLo1 cur.1 ∧ s.getMem 4128#64 = nodeLo0 cur.2 ∧
  s.getMem 4136#64 = nodeLo1 cur.2 ∧ s.getMem 4144#64 = 0#64 ∧ s.getMem 4152#64 = 0#64

theorem HbufTail.of_memEq {s t : MachineState} {tree : Nat} {cur : Node × Node} (h : HbufTail s tree cur)
    (hm : MemEqOutside hwMem s t) : HbufTail t tree cur := by
  have k : ∀ a : Word, 0x1008 ≤ a.toNat → a.toNat < 0x1200 → t.getMem a = s.getMem a := by
    intro a h1 h2
    apply hm a
    intro r hr
    simp only [hwMem, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> (dsimp only; omega)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨(k _ (by decide) (by decide)).trans h1, (k _ (by decide) (by decide)).trans h2,
    (k _ (by decide) (by decide)).trans h3, (k _ (by decide) (by decide)).trans h4,
    (k _ (by decide) (by decide)).trans h5, (k _ (by decide) (by decide)).trans h6,
    (k _ (by decide) (by decide)).trans h7⟩

theorem staticFree_hwMem : ∀ r ∈ hwMem, StaticFree r := by
  intro r hr; simp only [hwMem, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> simp [StaticFree, SEL_LO]

theorem hwTrial (sk : SecretKey) (msg : Message) (l tree leaf ctr : Nat) (cur : Node × Node)
    (hl : l < 4) (hlf : leaf < 4096) (hc : ctr < 2 ^ 24) (s : MachineState)
    (hpc : s.pc = 0x142c#64) (hstat : SignStatic sk msg s) (hx3 : s.getReg .x3 = BitVec.ofNat 64 l)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 ctr) (hx9 : s.getReg .x9 = hwBase l leaf cur)
    (htail : HbufTail s tree cur) :
    SimRun signImage s (hQuery (wireHWots l tree leaf ctr cur.1 cur.2)) 473
      (fun t ans c =>
        c.steps ≤ 473 ∧ c.cycles ≤ 558 + ORACLE_QUERY_RISCV_CYCLES ∧
        RegsPreserved hwClobT s t ∧ MemEqOutside hwMem s t ∧
        (∀ v, decodeHWots l ans = some v → t.pc = 0x146c#64 ∧
          t.getReg .x11 = BitVec.ofNat 64 (step1Idx l v) ∧
          ∀ i < htL l, (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 i)).toNat = wotsNat v i) ∧
        (decodeHWots l ans = none → t.pc = 0x1460#64)) := by
  have hst1 := symRun_reloc tSymW tIndepW tcW s hpc trivial
  set s1 := tSymW.res.st.toState s (tSymW.res.pc.eval s + (0x142c#64 - 0x1000#64))
  have hpc1 : s1.pc = 0x1450#64 := by simp only [s1, SymState.toState_pc, tSymW.res, E.eval]; decide
  have hregs1 : RegsPreserved [.x5, .x6, .x10, .x11, .x12] s s1 := SymState.regsPreserved tPresW s _
  have hmt : ∀ a : Word, a ≠ 4096#64 → s1.getMem a = s.getMem a := fun a ha => by
    simp [s1, tSymW.res, memEval, Addr.eval, ha]
  have hmem1 : MemEqOutside [(0x1000, 0x1008)] s s1 := by
    intro a ha
    have h0 := ha (0x1000, 0x1008) (by simp)
    exact hmt a (by intro heq; rw [heq] at h0; simp at h0)
  have hs1_x5 : s1.getReg .x5 = 0#64 := by simp [s1, tSymW.res, RegFile.get, E.eval]
  have hs1_x10 : s1.getReg .x10 = ADDR_HBUF := by simp [s1, tSymW.res, RegFile.get, E.eval, ADDR_HBUF]
  have hs1_x11 : s1.getReg .x11 = 64#64 := by simp [s1, tSymW.res, RegFile.get, E.eval]
  have hs1_x12 : s1.getReg .x12 = ADDR_HOUT := by simp [s1, tSymW.res, RegFile.get, E.eval, ADDR_HOUT]
  have hw0 : s1.getMem 4096#64 = s.getReg .x9 ||| (s.getReg .x8 <<< 24) := by
    simp [s1, tSymW.res, memEval, Addr.eval, E.eval, BinOp.eval]
  have hfE : fetch signImage s1 = some (.base .ECALL) := by
    rw [CodeAt.fetch_at tcEcall 0 _ rfl s1 (by rw [hpc1]; decide), decode_ecall]
  have hvalid : hashArgumentsValid s1 = true :=
    hashArgumentsValid_of s1 ADDR_HBUF ADDR_HOUT 1 hs1_x10 hs1_x11 hs1_x12 le_rfl
      (by decide) (by decide) (by decide) (by decide)
  have hquery : hashInput s1 = wireHWots l tree leaf ctr cur.1 cur.2 := by
    rw [hashInput_eq_mkQuery s1 ADDR_HBUF 1 le_rfl hs1_x10 hs1_x11 (by decide) (by decide)]
    unfold wireHWots
    apply mkQuery_congr; intro j hj
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 0) = 4096#64 by decide, hw0, hx9, hx8,
        hw_w0 l leaf ctr cur (by omega) hlf hc]; rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 1) = 4104#64 by decide, hmt _ (by decide), htail.1]; rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 2) = 4112#64 by decide, hmt _ (by decide), htail.2.1]; rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 3) = 4120#64 by decide, hmt _ (by decide), htail.2.2.1]; rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 4) = 4128#64 by decide, hmt _ (by decide), htail.2.2.2.1]; rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 5) = 4136#64 by decide, hmt _ (by decide),
        htail.2.2.2.2.1]; rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 6) = 4144#64 by decide, hmt _ (by decide),
        htail.2.2.2.2.2.1]; rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 7) = 4152#64 by decide, hmt _ (by decide),
        htail.2.2.2.2.2.2]; rfl
  have hPreHash := SimRun.steps_then hst1 (SimRun.of_hash hfE hs1_x5 hvalid hquery)
  rw [show tSymW.res.steps = 9 from rfl, show tSymW.res.cycles = 9 from rfl] at hPreHash
  refine (SignHMsg.SimRun.then_steps_var (M := 463) hPreHash ?_).conseq (by omega) (fun _ _ _ h _ => h)
  rintro t ans c ⟨c', ⟨rfl, rfl⟩, _, rfl⟩ _
  set s2 := writeHash s1 ans
  have hpc2 : s2.pc = 0x1454#64 := by rw [writeHash_pc, hpc1]; decide
  have hw := writeHash_getMem_words s1 ans
  rw [hs1_x12] at hw
  -- `mv a0, gp`
  have hst3 := symRun_reloc tSymMv tIndepMv tcMv s2 hpc2 trivial
  set s3 := tSymMv.res.st.toState s2 (tSymMv.res.pc.eval s2 + (0x1454#64 - 0x1000#64))
  have hpc3 : s3.pc = 0x1458#64 := by simp only [s3, SymState.toState_pc, tSymMv.res, E.eval]; decide
  have hregs3 : RegsPreserved [.x10] s2 s3 := SymState.regsPreserved tPresMv s2 _
  have hmem3 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil tMemNilMv s2 _
  have hs3_x10 : s3.getReg .x10 = BitVec.ofNat 64 l := by
    simp [s3, tSymMv.res, RegFile.get, E.eval, s2, hregs1 .x3 (by decide), hx3]
  -- `call decode_wots`
  have hj4 : Steps signImage s3 1 1 ((s3.setReg .x1 0x145c#64).setPC AutoLayout.SG_PC_decode_wots) :=
    Steps.of_jal_ra_code tcCdw 0 _ _ rfl rfl _ _ rfl (by decide) s3 (by rw [hpc3]; rfl)
  set s4 := (s3.setReg .x1 0x145c#64).setPC AutoLayout.SG_PC_decode_wots
  have hs4m : ∀ a, s4.getMem a = s2.getMem a := fun a => by
    simp only [s4, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem3]
  have hs4r : ∀ rg, rg ≠ .x1 → s4.getReg rg = s3.getReg rg := fun rg h => by
    simp only [s4, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne _ .x1 rg _ (Ne.symm h)
  have hm24 : MemEqOutside [(0x1000, 0x1008), (0x1200, 0x1220)] s s4 := by
    intro a ha
    have h0 := ha (0x1000, 0x1008) (by simp)
    have h1 := ha (0x1200, 0x1220) (by simp)
    rw [hs4m, writeHash_getMem_ne s1 ans a
      (by rw [hs1_x12]; intro h; rw [h] at h1; simp [ADDR_HOUT] at h1)
      (by rw [hs1_x12]; intro h; rw [h] at h1; simp [ADDR_HOUT] at h1)
      (by rw [hs1_x12]; intro h; rw [h] at h1; simp [ADDR_HOUT] at h1)
      (by rw [hs1_x12]; intro h; rw [h] at h1; simp [ADDR_HOUT] at h1),
      hmem1 a (fun r hr => by simp at hr; subst hr; exact h0)]
  have hs4_x2 : s4.getReg .x2 = s.getReg .x2 := by
    rw [hs4r .x2 (by decide), hregs3 .x2 (by decide)]
    simp only [s2, writeHash_getReg]; exact hregs1 .x2 (by decide)
  have hstat4 : SignStatic sk msg s4 :=
    hstat.of_memEqOutside hs4_x2 hm24
      (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> simp [StaticFree, SEL_LO])
  obtain ⟨t5, n5, c5, hst5, hn5, hc5, hdw⟩ :=
    decodeWots_spec codeAt_decodeWots_sign l hl ans s4 rfl ((hs4r .x10 (by decide)).trans hs3_x10) hstat4.ht
      ((hs4m _).trans hw.1) ((hs4m _).trans hw.2.1) ((hs4m _).trans hw.2.2.1)
  obtain ⟨hpc5, hfound5, hnone5, hregs5, hmem5⟩ := hdw
  have hpc5' : t5.pc = 0x145c#64 := by
    rw [hpc5]; simp only [s4, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_eq (by decide)]; decide
  -- `bnez a0, sign_hwots_ok`
  have hst6 := symRun_reloc tSymBr tIndepBr tcBr t5 hpc5' trivial
  set t6 := tSymBr.res.st.toState t5 (tSymBr.res.pc.eval t5 + (0x145c#64 - 0x1000#64))
  have hregs6 : RegsPreserved [] t5 t6 := SymState.regsPreserved tPresBr t5 _
  have hmem6 : ∀ a, t6.getMem a = t5.getMem a := SymState.memEq_of_nil tMemNilBr t5 _
  refine ⟨1 + 1 + n5 + 1, 1 + 1 + c5 + 1, t6, by omega,
    Steps.of_eq (hst3.trans (hj4.trans (hst5.trans hst6)))
      (by rw [show tSymMv.res.steps = 1 from rfl, show tSymBr.res.steps = 1 from rfl]; omega)
      (by rw [show tSymMv.res.cycles = 1 from rfl, show tSymBr.res.cycles = 1 from rfl]; omega), ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [ExecCost.add]; omega
  · simp only [ExecCost.add, blocks_wireHWots]; omega
  · have r1 : RegsPreserved [.x5, .x6, .x10, .x11, .x12] s s3 :=
      (hregs1.trans (writeHash_regsPreserved [] s1 ans) (fun _ h => h) (by simp)).trans hregs3
        (fun _ h => h) (by decide)
    have r2 : RegsPreserved [.x1] s3 s4 :=
      (setReg_regsPreserved (by decide) s3 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
    have r12 : RegsPreserved [.x1, .x5, .x6, .x10, .x11, .x12] s s4 := r1.trans r2 (by decide) (by decide)
    have r5 : RegsPreserved hwClobT s t5 := r12.trans hregs5 (by decide) (by decide)
    exact r5.trans hregs6 (fun _ h => h) (by simp)
  · intro a ha
    rw [hmem6, hmem5 a (fun r hr => by simp [decodeWotsMem] at hr; subst hr; exact ha _ (by simp [hwMem])),
      hm24 a (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> exact ha _ (by simp [hwMem]))]
  · intro v hv
    obtain ⟨h10, h11, hdig⟩ := hfound5 v hv
    refine ⟨?_, by rw [hregs6 .x11 (by simp)]; exact h11, fun i hi => ?_⟩
    · simp only [t6, SymState.toState_pc, tSymBr.res, E.eval, CmpOp.eval, h10]; decide
    · rw [getByte_of_getMem (hmem6 _)]; exact hdig i hi
  · intro hv
    have h10 := hnone5 hv
    simp only [t6, SymState.toState_pc, tSymBr.res, E.eval, CmpOp.eval, h10]; decide

/-! ### 5. The counter search `sign_hwots_loop` against `searchLoop` -/

theorem hwSearch (sk : SecretKey) (msg : Message) (l tree leaf : Nat) (cur : Node × Node)
    (hl : l < 4) (hlf : leaf < 4096) :
    ∀ (fuel ctr : Nat) (s : MachineState), 1 ≤ fuel → ctr + fuel = htMaxCtr l →
      s.pc = 0x142c#64 → SignStatic sk msg s → s.getReg .x3 = BitVec.ofNat 64 l →
      s.getReg .x8 = BitVec.ofNat 64 ctr → s.getReg .x9 = hwBase l leaf cur →
      s.getReg .x21 = BitVec.ofNat 64 (htMaxCtr l) → HbufTail s tree cur →
      SimRun signImage s (searchLoop (fun c => wireHWots l tree leaf c cur.1 cur.2) (decodeHWots l) fuel ctr)
        (476 * fuel)
        (fun t res c =>
          c.steps ≤ 476 * fuel ∧ c.cycles ≤ (561 + ORACLE_QUERY_RISCV_CYCLES) * fuel ∧
          RegsPreserved hwClob s t ∧ MemEqOutside hwMem s t ∧
          match res with
          | none => t.pc = 0x2710#64
          | some (ctrL, v) => ctrL < htMaxCtr l ∧ t.pc = 0x146c#64 ∧ t.getReg .x8 = BitVec.ofNat 64 ctrL ∧
              t.getReg .x11 = BitVec.ofNat 64 (step1Idx l v) ∧ wotsValid l v ∧
              ∀ i < htL l, (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 i)).toNat = wotsNat v i) := by
  have hmax : htMaxCtr l ≤ 2 ^ 23 := htMaxCtr_le l
  intro fuel
  induction fuel with
  | zero => intro _ _ h1; omega
  | succ fuel' ih =>
    intro ctr s _ hcf hpc hstat hx3 hx8 hx9 hx21 htail
    have hctr : ctr < htMaxCtr l := by omega
    have hT := hwTrial sk msg l tree leaf ctr cur hl hlf (by omega) s hpc hstat hx3 hx8 hx9 htail
    rw [searchLoop_succ']
    refine (SimRun.bind hT (m₂ := 3 + 476 * fuel')
      (P₂ := fun _ _ _ (t : MachineState) (res : Option (Nat × WotsDigits)) (c : ExecCost) =>
        c.steps ≤ 3 + 476 * fuel' ∧ c.cycles ≤ 3 + (561 + ORACLE_QUERY_RISCV_CYCLES) * fuel' ∧
        RegsPreserved hwClob s t ∧ MemEqOutside hwMem s t ∧
        match res with
        | none => t.pc = 0x2710#64
        | some (ctrL, v) => ctrL < htMaxCtr l ∧ t.pc = 0x146c#64 ∧ t.getReg .x8 = BitVec.ofNat 64 ctrL ∧
            t.getReg .x11 = BitVec.ofNat 64 (step1Idx l v) ∧ wotsValid l v ∧
            ∀ i < htL l, (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 i)).toNat = wotsNat v i)
      (fun t ans c₁ hP _ => ?_)).conseq (by omega) ?_
    · obtain ⟨_, _, hregsT, hmemT, hfound, hnone⟩ := hP
      have htx8 : t.getReg .x8 = BitVec.ofNat 64 ctr := by rw [hregsT .x8 (by decide), hx8]
      have hregsT' : RegsPreserved hwClob s t := hregsT.mono (by decide)
      cases hdw : decodeHWots l ans with
      | some v =>
        obtain ⟨hpcT, hx11T, hdigT⟩ := hfound v hdw
        refine (SimRun.of_steps_val (some (ctr, v)) (Steps.refl t)).conseq (by omega) ?_
        rintro u res c ⟨rfl, rfl, rfl⟩ _
        exact ⟨by simp, by simp, hregsT', hmemT, hctr, hpcT, htx8, hx11T, decodeHWots_valid hdw, hdigT⟩
      | none =>
        have hpcT := hnone hdw
        have hst1 := symRun_reloc tSymNx tIndepNx tcNx t hpcT trivial
        set t1 := tSymNx.res.st.toState t (tSymNx.res.pc.eval t + (0x1460#64 - 0x1000#64))
        have hregs1 : RegsPreserved [.x8] t t1 := SymState.regsPreserved tPresNx t _
        have hmem1 : ∀ a, t1.getMem a = t.getMem a := SymState.memEq_of_nil tMemNilNx t _
        have ht21 : t.getReg .x21 = BitVec.ofNat 64 (htMaxCtr l) := by rw [hregsT .x21 (by decide), hx21]
        have hslt : BitVec.slt (BitVec.ofNat 64 ctr + 1#64) (BitVec.ofNat 64 (htMaxCtr l)) =
            decide (ctr + 1 < htMaxCtr l) := by
          rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
          exact bv_ofNat_slt (by omega) (by omega)
        have ht1x8 : t1.getReg .x8 = BitVec.ofNat 64 (ctr + 1) := by
          simp [t1, tSymNx.res, RegFile.get, E.eval, BinOp.eval, htx8, bv_ofNat_add]
        have hregs_s1 : RegsPreserved hwClob s t1 := hregsT'.trans hregs1 (fun _ h => h) (by decide)
        have hmem_s1 : MemEqOutside hwMem s t1 := fun a ha => (hmem1 a).trans (hmemT a ha)
        cases fuel' with
        | zero =>
          have hge : ¬ (ctr + 1 < htMaxCtr l) := by omega
          have hpc1 : t1.pc = 0x1468#64 := by
            simp only [t1, SymState.toState_pc, tSymNx.res, E.eval, BinOp.eval, CmpOp.eval, htx8, ht21, hslt,
              hge, decide_false, Bool.false_eq_true, ↓reduceIte]
            decide
          have hstJ := symRun_reloc tSymJ tIndepJ tcJ t1 hpc1 trivial
          set t2 := tSymJ.res.st.toState t1 (tSymJ.res.pc.eval t1 + (0x1468#64 - 0x1000#64))
          have hpc2 : t2.pc = 0x2710#64 := by simp only [t2, SymState.toState_pc, tSymJ.res, E.eval]; decide
          refine (SimRun.of_steps_val none (hst1.trans hstJ)).conseq (by simp [tSymNx.res, tSymJ.res]) ?_
          rintro u res c ⟨rfl, rfl, rfl⟩ _
          refine ⟨by simp [tSymNx.res, tSymJ.res], by simp [tSymNx.res, tSymJ.res],
            hregs_s1.trans (SymState.regsPreserved tPresJ t1 _) (fun _ h => h) (by simp),
            fun a ha => (SymState.memEq_of_nil tMemNilJ t1 _ a).trans (hmem_s1 a ha), hpc2⟩
        | succ f'' =>
          have hlt : ctr + 1 < htMaxCtr l := by omega
          have hpc1 : t1.pc = 0x142c#64 := by
            simp only [t1, SymState.toState_pc, tSymNx.res, E.eval, BinOp.eval, CmpOp.eval, htx8, ht21, hslt,
              hlt, decide_true, ↓reduceIte]
            decide
          have hstat1 : SignStatic sk msg t1 :=
            hstat.of_memEqOutside (hregs_s1 .x2 (by decide)) hmem_s1 staticFree_hwMem
          have hrec := ih (ctr + 1) t1 (by omega) (by omega) hpc1 hstat1
            (by rw [hregs_s1 .x3 (by decide), hx3]) ht1x8 (by rw [hregs_s1 .x9 (by decide), hx9])
            (by rw [hregs_s1 .x21 (by decide), hx21]) (htail.of_memEq hmem_s1)
          refine (SimRun.steps_then hst1 hrec).conseq (by rw [show tSymNx.res.steps = 2 from rfl]; omega) ?_
          rintro u res c ⟨c', ⟨hs', hc', hregs', hmem', hm'⟩, _, rfl⟩ _
          refine ⟨by simp [ExecCost.add, tSymNx.res]; omega, by simp [ExecCost.add, tSymNx.res]; omega,
            hregs_s1.trans hregs' (fun _ h => h) (fun _ h => h), hmem_s1.trans hmem', hm'⟩
    · rintro t res c ⟨t₁, a, c₁, c₂, ⟨hs1, hc1, _⟩, _, ⟨hs2, hc2, hregs, hmem, hm⟩, _, rfl⟩ _
      refine ⟨by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; rw [Nat.mul_succ]; omega,
        hregs, hmem, hm⟩

/-! ### 6. Straight-line pieces: `sign_ht_loop` prefix, `sign_hwots_ok`, loop tail -/

theorem htPre (sk : SecretKey) (msg : Message) (l remPos : Nat) (cur : Node × Node) (hl : l < 4)
    (hrp : remPos < 2 ^ 37) (s : MachineState) (hpc : s.pc = 0x1390#64) (hstat : SignStatic sk msg s)
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 l) (hx4 : s.getReg .x4 = BitVec.ofNat 64 remPos)
    (hch : BuildTree.ChildAt s cur.1 cur.2) :
    ∃ u, Steps signImage s 39 39 u ∧ u.pc = 0x142c#64 ∧
      RegsPreserved [.x5, .x6, .x7, .x8, .x9, .x18, .x19, .x20, .x21, .x26, .x27, .x28] s u ∧
      MemEqOutside [(0x1008, 0x1040)] s u ∧
      u.getReg .x8 = 0#64 ∧ u.getReg .x9 = hwBase l (remPos % 2 ^ htHeight l) cur ∧
      u.getReg .x18 = BitVec.ofNat 64 (remPos / 2 ^ htHeight l) ∧
      u.getReg .x19 = BitVec.ofNat 64 (htHeight l) ∧
      u.getReg .x20 = BitVec.ofNat 64 (remPos % 2 ^ htHeight l) ∧
      u.getReg .x21 = BitVec.ofNat 64 (htMaxCtr l) ∧
      u.getReg .x26 = BitVec.ofNat 64 (htL l) ∧ u.getReg .x27 = BitVec.ofNat 64 (htW l - 1) ∧
      HbufTail u (remPos / 2 ^ htHeight l) cur := by
  obtain ⟨m0, mL, mW, mM, _, _⟩ := htp_mem s l hl hstat.ht
  have hh : htHeight l < 64 := by interval_cases l <;> decide
  have hW : 1 ≤ htW l ∧ htW l < 0x10000000 := by interval_cases l <;> decide
  have hobl : tSymPre.res.obligs s := by
    simp only [Result.obligs, tSymPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hx3, sh7]
    exact ⟨htp_valid l 64 hl (by omega) (by omega), htp_valid l 16 hl (by omega) (by omega),
      htp_valid l 8 hl (by omega) (by omega), htp_valid l 0 hl (by omega) (by omega)⟩
  have hst := symRun_reloc tSymPre tIndepPre tcPre s hpc hobl
  set u := tSymPre.res.st.toState s (tSymPre.res.pc.eval s + (0x1390#64 - 0x1000#64))
  have hc16 : s.getMem 10832#64 = BitVec.ofNat 64 (nodeHiBit cur.1) := by
    rw [show (10832#64 : Word) = ADDR_CHILD + 16#64 by decide]; exact hch.2.2.1
  have hc48 : s.getMem 10864#64 = BitVec.ofNat 64 (nodeHiBit cur.2) := by
    rw [show (10864#64 : Word) = ADDR_CHILD + 48#64 by decide]; exact hch.2.2.2.2.2
  have hu20 : u.getReg .x20 = BitVec.ofNat 64 (remPos % 2 ^ htHeight l) := by
    simp only [u, SymState.toState_getReg, tSymPre.res, RegFile.get, E.eval, BinOp.eval, hx3, hx4, sh7, m0]
    exact bv_mask_eq remPos (htHeight l) (by omega) hh
  have hu18 : u.getReg .x18 = BitVec.ofNat 64 (remPos / 2 ^ htHeight l) := by
    simp only [u, SymState.toState_getReg, tSymPre.res, RegFile.get, E.eval, BinOp.eval, hx3, hx4, sh7, m0]
    exact bv_shr_eq remPos (htHeight l) (by omega) hh
  refine ⟨u, hst, ?_, SymState.regsPreserved tPresPre s _, ?_, ?_, ?_, hu18, ?_, hu20, ?_, ?_, ?_, ?_⟩
  · simp only [u, SymState.toState_pc, tSymPre.res, E.eval]; decide
  · apply SymState.memEqOutside s _
    intro kv hkv a ha
    have h0 := ha (0x1008, 0x1040) (by simp)
    simp only [tSymPre.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [Addr.eval]; intro heq; rw [heq] at h0; simp at h0)
  · simp [u, tSymPre.res, RegFile.get, E.eval]
  · have h9 : u.getReg .x9 = ((((s.getMem 10832#64 ||| (s.getMem 10864#64 <<< 1)) <<< 48) ||| 4#64) |||
        (s.getReg .x3 <<< 8)) ||| (u.getReg .x20 <<< 12) := by
      simp only [u, SymState.toState_getReg, tSymPre.res, RegFile.get, E.eval, BinOp.eval, sh1, sh8, sh12, sh48]
    rw [h9, hu20, hc16, hc48, hx3]; rfl
  · simp only [u, SymState.toState_getReg, tSymPre.res, RegFile.get, E.eval, BinOp.eval, hx3, sh7, m0]
  · simp only [u, SymState.toState_getReg, tSymPre.res, RegFile.get, E.eval, BinOp.eval, hx3, sh7, mM]
  · simp only [u, SymState.toState_getReg, tSymPre.res, RegFile.get, E.eval, BinOp.eval, hx3, sh7, mL]
  · simp only [u, SymState.toState_getReg, tSymPre.res, RegFile.get, E.eval, BinOp.eval, hx3, sh7, mW]
    exact BgsOwnerBase.bv_ofNat_sub1_small hW.1 hW.2
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← hu18]; simp [u, tSymPre.res, memEval, Addr.eval, RegFile.get]
    · rw [← hch.1]; simp [u, tSymPre.res, memEval, Addr.eval, E.eval, ADDR_CHILD]
    · rw [← hch.2.1]; simp [u, tSymPre.res, memEval, Addr.eval, E.eval, ADDR_CHILD]
    · rw [← hch.2.2.2.1]; simp [u, tSymPre.res, memEval, Addr.eval, E.eval, ADDR_CHILD]
    · rw [← hch.2.2.2.2.1]; simp [u, tSymPre.res, memEval, Addr.eval, E.eval, ADDR_CHILD]
    · simp [u, tSymPre.res, memEval, Addr.eval, E.eval]
    · simp [u, tSymPre.res, memEval, Addr.eval, E.eval]

/-- The `CTRS` cells written by `sign_hwots_ok` (`CTRS[1 + l]` and `CTRS[6]`). -/
def okMem (l : Nat) : List (Nat × Nat) := [(0x1358 + 8 * l, 0x1360 + 8 * l), (0x1380, 0x1388)]

theorem ctrs48_ne (l : Nat) (hl : l < 4) : (4992#64 : Word) ≠ BitVec.ofNat 64 (0x1350 + 8 * (1 + l)) := by
  interval_cases l <;> decide

/-- `remu` by the wire radix `0x4a000` on a counter value. -/
theorem rv64_remu_radix (ctr : Nat) (hc : ctr < 2 ^ 64) :
    rv64_remu (BitVec.ofNat 64 ctr) 303104#64 = BitVec.ofNat 64 (ctr % 303104) := by
  apply BitVec.eq_of_toNat_eq
  unfold rv64_remu
  have hne : (303104#64 == 0#64) = false := by decide
  rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [BitVec.toNat_umod, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc,
    Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.mod_le _ _) hc)]

/-- `sign_hwots_ok` (words `283..299`): the step-1 index goes to `CTRS[6]`, the found counter is
    stored in `CTRS[1 + l]` modulo the wire radix `htWireRadix l = 0x4a000`, then `s5 = OB`, `s0 = AB`,
    `s1 = gp` and `call ht_build_tree`. -/
theorem hwOk (sk : SecretKey) (msg : Message) (l ctr sI : Nat) (hl : l < 4) (hctr : ctr < 2 ^ 64)
    (s : MachineState)
    (hpc : s.pc = 0x146c#64) (hstat : SignStatic sk msg s) (hx3 : s.getReg .x3 = BitVec.ofNat 64 l)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 ctr) (hx11 : s.getReg .x11 = BitVec.ofNat 64 sI) :
    ∃ u, Steps signImage s 17 20 u ∧ u.pc = AutoLayout.SG_PC_ht_build_tree ∧
      u.getReg .x1 = 0x14b0#64 ∧ u.getReg .x8 = BitVec.ofNat 64 (139 + htAuthBase l) ∧
      u.getReg .x9 = BitVec.ofNat 64 l ∧ u.getReg .x21 = BitVec.ofNat 64 (14 + htOthBase l) ∧
      RegsPreserved [.x1, .x5, .x6, .x8, .x9, .x21] s u ∧ MemEqOutside (okMem l) s u ∧
      u.getMem (ADDR_CTRS + 48#64) = BitVec.ofNat 64 sI ∧
      u.getMem (BitVec.ofNat 64 (0x1350 + 8 * (1 + l))) = BitVec.ofNat 64 (ctr % htWireRadix l) := by
  have hobl : tSymOk1.res.obligs s := by
    rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl <;>
      (simp only [Result.obligs, tSymOk1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hx3, sh3]
       decide)
  have hst1 := symRun_reloc tSymOk1 tIndepOk1 tcOk1 s hpc hobl
  set s1 := tSymOk1.res.st.toState s (tSymOk1.res.pc.eval s + (0x146c#64 - 0x1000#64))
  have hpc1 : s1.pc = 0x1490#64 := by simp only [s1, SymState.toState_pc, tSymOk1.res, E.eval]; decide
  have hregs1 : RegsPreserved [.x5, .x6, .x8] s s1 := SymState.regsPreserved tPresOk1 s _
  have haddr : ((s.getReg .x3 + 1#64) <<< 3 + 4944#64) = BitVec.ofNat 64 (0x1350 + 8 * (1 + l)) := by
    rw [hx3]; exact ctrs_addr l hl
  have hmA : s1.getMem (BitVec.ofNat 64 (0x1350 + 8 * (1 + l))) = BitVec.ofNat 64 (ctr % htWireRadix l) := by
    simp only [s1, SymState.toState_getMem, tSymOk1.res, memEval, Addr.eval, E.eval, BinOp.eval, sh3, haddr,
      ↓reduceIte, hx8]
    exact rv64_remu_radix ctr hctr
  have hmB : s1.getMem 4992#64 = BitVec.ofNat 64 sI := by
    simp only [s1, SymState.toState_getMem, tSymOk1.res, memEval, Addr.eval, E.eval, BinOp.eval, sh3, haddr,
      ctrs48_ne l hl, ↓reduceIte, hx11]
  have hmemS : MemEqOutside (okMem l) s s1 := by
    intro a ha
    have h0 := ha (0x1358 + 8 * l, 0x1360 + 8 * l) (by simp [okMem])
    have h1 := ha (0x1380, 0x1388) (by simp [okMem])
    have hne1 : a ≠ BitVec.ofNat 64 (0x1350 + 8 * (1 + l)) := by
      intro heq; rw [heq, bv_ofNat_toNat_of_lt (by omega)] at h0; omega
    have hne2 : a ≠ 4992#64 := by intro heq; rw [heq] at h1; simp at h1
    simp only [s1, SymState.toState_getMem, tSymOk1.res, memEval, Addr.eval, E.eval, BinOp.eval, sh3, haddr,
      hne1, hne2, ↓reduceIte]
  have hsf : ∀ r ∈ okMem l, StaticFree r := by
    intro r hr
    simp only [okMem, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> (simp only [StaticFree, SEL_LO]; omega)
  have hstat1 : SignStatic sk msg s1 := hstat.of_memEqOutside (hregs1 .x2 (by decide)) hmemS hsf
  have hx3' : s1.getReg .x3 = BitVec.ofNat 64 l := (hregs1 .x3 (by decide)).trans hx3
  obtain ⟨_, _, _, _, mOB, mAB⟩ := htp_mem s1 l hl hstat1.ht
  have hobl2 : tSymOk2.res.obligs s1 := by
    simp only [Result.obligs, tSymOk2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hx3', sh7]
    exact ⟨htp_valid l 104 hl (by omega) (by omega), htp_valid l 72 hl (by omega) (by omega)⟩
  have hst2 := symRun_reloc tSymOk2 tIndepOk2 tcOk2 s1 hpc1 hobl2
  set s2 := tSymOk2.res.st.toState s1 (tSymOk2.res.pc.eval s1 + (0x1490#64 - 0x1000#64))
  have hpc2 : s2.pc = 0x14ac#64 := by simp only [s2, SymState.toState_pc, tSymOk2.res, E.eval]; decide
  have hregs2 : RegsPreserved [.x5, .x6, .x8, .x9, .x21] s1 s2 := SymState.regsPreserved tPresOk2 s1 _
  have hmem2 : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil tMemNilOk2 s1 _
  have hj := Steps.of_jal_ra_code (s := s2) tcCbt 0 _ _ rfl rfl 0x14b0#64 AutoLayout.SG_PC_ht_build_tree rfl
    (by decide) (by rw [hpc2]; rfl)
  set u := (s2.setReg .x1 0x14b0#64).setPC AutoLayout.SG_PC_ht_build_tree
  have hum : ∀ a, u.getMem a = s2.getMem a := fun a => by
    simp only [u, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hur : ∀ rg, rg ≠ .x1 → u.getReg rg = s2.getReg rg := fun rg h => by
    simp only [u, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne _ .x1 rg _ (Ne.symm h)
  refine ⟨u, Steps.of_eq (hst1.trans (hst2.trans hj)) (by simp [tSymOk1.res, tSymOk2.res])
    (by simp [tSymOk1.res, tSymOk2.res]), rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [u, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_eq (by decide)
  · rw [hur .x8 (by decide)]
    simp only [s2, SymState.toState_getReg, tSymOk2.res, RegFile.get, E.eval, BinOp.eval, hx3', sh7, mAB]
  · rw [hur .x9 (by decide)]; simp [s2, tSymOk2.res, RegFile.get, E.eval, hx3']
  · rw [hur .x21 (by decide)]
    simp only [s2, SymState.toState_getReg, tSymOk2.res, RegFile.get, E.eval, BinOp.eval, hx3', sh7, mOB]
  · have r3 : RegsPreserved [.x1] s2 u :=
      (setReg_regsPreserved (by decide) s2 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
    have r12 : RegsPreserved [.x5, .x6, .x8, .x9, .x21] s s2 := hregs1.trans hregs2 (by decide) (by decide)
    exact r12.trans r3 (by decide) (by decide)
  · intro a ha; rw [hum, hmem2, hmemS a ha]
  · rw [hum, hmem2, show ADDR_CTRS + 48#64 = 4992#64 by decide, hmB]
  · rw [hum, hmem2, hmA]

/-- Loop tail (`rel 300..303`): `tp ← s2`, `gp += 1`, `blt gp, 4, sign_ht_loop`. -/
theorem htTail (l : Nat) (hl : l < 4) (u : MachineState) (hpc : u.pc = 0x14b0#64)
    (hx3 : u.getReg .x3 = BitVec.ofNat 64 l) :
    ∃ v, Steps signImage u 4 4 v ∧ v.pc = (if l + 1 < 4 then 0x1390#64 else 0x14c0#64) ∧
      v.getReg .x3 = BitVec.ofNat 64 (l + 1) ∧ v.getReg .x4 = u.getReg .x18 ∧
      RegsPreserved [.x3, .x4, .x5] u v ∧ (∀ a, v.getMem a = u.getMem a) := by
  have hst := symRun_reloc tSymPost tIndepPost tcPost u hpc trivial
  refine ⟨_, hst, ?_, ?_, by simp [tSymPost.res, RegFile.get, E.eval], SymState.regsPreserved tPresPost u _,
    SymState.memEq_of_nil tMemNilPost u _⟩
  · rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl <;>
      (simp only [SymState.toState_pc, tSymPost.res, E.eval, BinOp.eval, CmpOp.eval, hx3]; decide)
  · simp [tSymPost.res, RegFile.get, E.eval, BinOp.eval, hx3, bv_ofNat_add]

/-! ### 7. Layer facts, frames, list helpers -/

theorem ht_cfg (l : Nat) (hl : l < 4) :
    1 ≤ htHeight l ∧ htHeight l ≤ 10 ∧ 2 ≤ htL l ∧ htL l ≤ 24 ∧ 45 ≤ htOthBase l ∧ 4 ≤ htAuthBase l ∧
    9 + l < 14 + htOthBase l ∧ 14 + htOthBase l + htL l - 1 ≤ 139 + htAuthBase l ∧
    139 + htAuthBase l + htHeight l ≤ N_NARR ∧
    htOthBase l + (htL l - 1) = htOthBase (l + 1) ∧ htAuthBase l + htHeight l = htAuthBase (l + 1) ∧
    htBitOffset l + htHeight l = htBitOffset (l + 1) ∧ htOthBase (l + 1) ≤ 125 ∧ htAuthBase (l + 1) ≤ 41 ∧
    2 ^ htHeight l ≤ 1024 := by
  interval_cases l <;> decide

theorem leaf_pres (pos l : Nat) (hl : l < 4) (hpos : pos < POS_LIMIT) :
    (pos / 2 ^ htBitOffset l) % 2 ^ htHeight l < htN l := by
  unfold POS_LIMIT HT_INST at hpos
  interval_cases l <;> simp only [htBitOffset, htHeight, htN] <;> omega

def narrRng (i j : Nat) : Nat × Nat := (0x3000 + 32 * i, 0x3000 + 32 * j + 24)

/-- Footprint of one layer's `ht_build_tree` call (scratch, stack frame, the layer's `NARR` slots). -/
def treeMem (l : Nat) : List (Nat × Nat) :=
  [(0x1000, 0x11c0), (0x1200, 0x1220), (0x1600, 0x1740), (0x2800, 0x2980), (0x2a00, 0x2a80),
   (SEL_LO - 48, SEL_LO), narrRng (9 + l) (9 + l), narrRng (14 + htOthBase l) (14 + htOthBase l + htL l - 2),
   narrRng (139 + htAuthBase l) (139 + htAuthBase l + htHeight l - 1)]

/-- Footprint of one whole layer. -/
def layerMem (l : Nat) : List (Nat × Nat) := hwMem ++ (0x1008, 0x1040) :: okMem l ++ treeMem l

theorem treeMem_gap (l a : Nat) (h1 : 0x1220 ≤ a) (h2 : a < 0x1600) :
    ∀ r ∈ treeMem l, a < r.1 ∨ r.2 ≤ a := by
  intro r hr
  simp only [treeMem, narrRng, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [SEL_LO]; omega)

theorem hbtFrame_memEq {l leaf sI : Nat} (hl : l < 4) (hsI : sI < htL l) {u t : MachineState}
    (hsp : u.getReg .x2 = SEL_BASE)
    (h : BuildTree.HbtMemFrame (u.getReg .x2) (BuildTree.hbtWritten (some leaf) l (14 + htOthBase l)
      (139 + htAuthBase l) sI (htL l) (htHeight l)) u t) :
    MemEqOutside (treeMem l) u t := by
  obtain ⟨hhi, hnarr⟩ := h
  obtain ⟨hh1, _, hL2, _⟩ := ht_cfg l hl
  intro a ha
  have h1 := ha (narrRng (9 + l) (9 + l)) (by simp [treeMem])
  have h2 := ha (narrRng (14 + htOthBase l) (14 + htOthBase l + htL l - 2)) (by simp [treeMem])
  have h3 := ha (narrRng (139 + htAuthBase l) (139 + htAuthBase l + htHeight l - 1)) (by simp [treeMem])
  simp only [narrRng] at h1 h2 h3
  by_cases hN : 0x3000 ≤ a.toNat ∧ a.toNat < 0x46c0
  · apply hnarr a hN.1 hN.2
    rintro j ⟨_, ⟨ci, hci, rfl⟩ | ⟨hh, hhh, rfl⟩⟩
    · unfold chainIdxNat; split_ifs <;> omega
    · omega
  · apply hhi a (by omega)
    intro rng hrng
    rw [hsp] at hrng
    simp only [BuildTree.htBuildTreeMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
    rcases hrng with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ha _ (by simp [treeMem])
    · exact ha _ (by simp [treeMem])
    · exact ha _ (by simp [treeMem])
    · exact ha _ (by simp [treeMem])
    · exact ha _ (by simp [treeMem])
    · rw [show SEL_BASE.toNat = SEL_LO from rfl]; exact ha _ (by simp [treeMem])

theorem getD_removeAt (i j : Nat) (xs : List Node) (hi : i < xs.length) :
    (removeAt i xs).getD j 0 = if j < i then xs.getD j 0 else xs.getD (j + 1) 0 := by
  unfold removeAt
  have htl : (xs.take i).length = i := by simp; omega
  split_ifs with hj
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), List.getElem?_take_of_lt hj,
      ← List.getD_eq_getElem?_getD]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), List.getElem?_drop, htl,
      ← List.getD_eq_getElem?_getD, show i + 1 + (j - i) = j + 1 by omega]

theorem length_removeAt (i : Nat) (xs : List Node) (hi : i < xs.length) :
    (removeAt i xs).length = xs.length - 1 := by
  unfold removeAt; simp; omega

theorem narr_removeAt {t : MachineState} {l ob sI : Nat} {chains : List Node} (hlen : chains.length = htL l)
    (hsI : sI < htL l) (h : ∀ ci < htL l, NarrAt t (chainIdxNat l ob sI ci) (chains.getD ci 0)) :
    ∀ j < htL l - 1, NarrAt t (ob + j) ((removeAt sI chains).getD j 0) := by
  intro j hj
  rw [getD_removeAt sI j chains (by omega)]
  split_ifs with hjs
  · have := h j (by omega)
    unfold chainIdxNat at this
    rwa [if_neg (by omega), if_neg (by omega), Nat.sub_zero] at this
  · have := h (j + 1) (by omega)
    unfold chainIdxNat at this
    rwa [if_neg (by omega), if_pos (by omega), show ob + (j + 1) - 1 = ob + j by omega] at this

theorem narrAt_of_eq {s t : MachineState} {j : Nat} {nd : Node} (hm : ∀ a, t.getMem a = s.getMem a)
    (h : NarrAt s j nd) : NarrAt t j nd :=
  ⟨(hm _).trans h.1, (hm _).trans h.2.1, (hm _).trans h.2.2⟩

theorem getD_app_left' {α : Type} (l l' : List α) (d : α) (n : Nat) (h : n < l.length) :
    (l ++ l').getD n d = l.getD n d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h, ← List.getD_eq_getElem?_getD]

theorem getD_app_right' {α : Type} (l l' : List α) (d : α) (n : Nat) (h : l.length ≤ n) :
    (l ++ l').getD n d = l'.getD (n - l.length) d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right h, ← List.getD_eq_getElem?_getD]

theorem staticFree_okMem (l : Nat) (hl : l < 4) : ∀ r ∈ okMem l, StaticFree r := by
  intro r hr
  simp only [okMem, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> (simp only [StaticFree, SEL_LO]; omega)

theorem digits_toNat (i : Nat) (hi : i < 24) : (ADDR_DIGITS + BitVec.ofNat 64 i).toNat = 0x1300 + i := by
  simp only [ADDR_DIGITS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-! ### 8. The layer tree call -/

/-- Postcondition of the layer's `ht_build_tree` call. -/
def TreePost (l _leaf sI : Nat) (u t : MachineState) (r : (Node × Node) × List Node × List Node)
    (c : ExecCost) : Prop :=
  t.pc = 0x14b0#64 ∧ (l < 3 → BuildTree.ChildAt t r.1.1 r.1.2) ∧
  r.2.1.length = htHeight l ∧ r.2.2.length = htL l ∧
  (∀ ci < htL l, NarrAt t (chainIdxNat l (14 + htOthBase l) sI ci) (r.2.2.getD ci 0)) ∧
  (∀ h < htHeight l, NarrAt t (139 + htAuthBase l + h) (r.2.1.getD h 0)) ∧
  RegsPreserved BuildTree.htBuildTreeClob u t ∧ MemEqOutside (treeMem l) u t ∧
  c.steps ≤ BuildTree.htBuildTreeMaxSteps (htHeight l) ∧ c.cycles ≤ BuildTree.htBuildTreeMaxCycles (htHeight l)

theorem htTree (sk : SecretKey) (msg : Message) (l tree leaf sI : Nat) (v : WotsDigits)
    (hl : l < 4) (hleaf : leaf < 2 ^ htHeight l) (hpres : leaf < htN l) (hsI : sI = step1Idx l v)
    (hv : wotsValid l v) (u : MachineState) (hpc : u.pc = AutoLayout.SG_PC_ht_build_tree)
    (hstat : SignStatic sk msg u) (hx1 : u.getReg .x1 = 0x14b0#64)
    (hx8 : u.getReg .x8 = BitVec.ofNat 64 (139 + htAuthBase l)) (hx9 : u.getReg .x9 = BitVec.ofNat 64 l)
    (hx18 : u.getReg .x18 = BitVec.ofNat 64 tree) (hx19 : u.getReg .x19 = BitVec.ofNat 64 (htHeight l))
    (hx20 : u.getReg .x20 = BitVec.ofNat 64 leaf) (hx21 : u.getReg .x21 = BitVec.ofNat 64 (14 + htOthBase l))
    (hx26 : u.getReg .x26 = BitVec.ofNat 64 (htL l)) (hx27 : u.getReg .x27 = BitVec.ofNat 64 (htW l - 1))
    (hctr : u.getMem (ADDR_CTRS + 48#64) = BitVec.ofNat 64 sI)
    (hdig : ∀ i < htL l, (u.getByte (ADDR_DIGITS + BitVec.ofNat 64 i)).toNat = wotsNat v i) :
    SimRun signImage u (htLayerSignM (skSeedOf sk) l tree leaf (htVf v)) (BuildTree.htBuildTreeMaxSteps (htHeight l))
      (fun t r c => TreePost l leaf sI u t r c) := by
  obtain ⟨hh1, hh2, _, _, _, _, hob, hab, habN, _⟩ := ht_cfg l hl
  have hsp := hstat.sp
  have hsI' : sI < htL l := hsI ▸ step1Idx_lt l v
  have hN : u.getMem (BuildTree.htNAddr l) = BitVec.ofNat 64 (htN l) := by
    have h := hstat.ht l hl
    simp only at h
    rw [← BuildTree.htNAddr_eq_table l hl]; exact h.2.2.2.2.2.2.2.2.2.2.1
  have hsp_al : (u.getReg .x2).toNat % 8 = 0 := by rw [hsp]; decide
  have hsp_lo : 0x6000 ≤ (u.getReg .x2).toNat - 48 := by rw [hsp]; decide
  have hsp_hi : (u.getReg .x2).toNat ≤ MEMORY_BYTES := by rw [hsp]; decide
  have hvf : ∀ ci < htL l, htVf v ci ≤ htW l - 1 ∧
      (u.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = htVf v ci :=
    fun ci hci => ⟨htVf_le hv ci hci, by rw [hdig ci hci]; rfl⟩
  have hpc' : ∀ t : MachineState, t.pc = u.getReg .x1 &&& ~~~1#64 → t.pc = 0x14b0#64 := fun t ht => by
    rw [ht, hx1]; decide
  by_cases hm : l < 3
  · have hmg : htMerged l = true := by unfold htMerged; simp [hm]
    unfold htLayerSignM
    rw [if_pos hmg, BuildTree.treeTopM_eq_treeTopHM]
    refine (BuildTree.htBuildTreeMerged_spec BuildTree.htBuildTreeLayout_sign (skSeedOf sk) l tree (htHeight l)
      (14 + htOthBase l) (139 + htAuthBase l) sI (some leaf) (some (htVf v)) hl (by omega) hh1 hh2
      (fun tl htl => by cases htl; exact hleaf) (fun tl htl => by cases htl; exact hpres) u hpc hsp_al hsp_lo
      hsp_hi hx8 hx9 hx18 hx19 hx20 hx21 hx26 hx27 hstat.seed.1 hstat.seed.2 hN
      (fun tl htl => ⟨hsI', hob, hab, habN, hctr, htVf v, rfl, hvf⟩)).conseq le_rfl ?_
    rintro t r c ⟨⟨hpcT, hch, _, hregs, hframe, htgt⟩, hcs, hcc⟩ _
    obtain ⟨hl1, hl2, hn1, hn2⟩ := htgt leaf rfl
    exact ⟨hpc' t hpcT, fun _ => hch, hl1, hl2, hn1, hn2, hregs, hbtFrame_memEq hl hsI' hsp hframe, hcs, hcc⟩
  · have hl3 : l = 3 := by omega
    have hmg : htMerged l = false := by unfold htMerged; simp [hm]
    unfold htLayerSignM
    rw [if_neg (by simp [hmg])]
    refine (SimRun.bind (BuildTree.htBuildTreeSkip_spec BuildTree.htBuildTreeLayout_sign (skSeedOf sk) l tree
      (htHeight l) (14 + htOthBase l) (139 + htAuthBase l) sI leaf (htVf v) hl3 hh1 hh2 hleaf hpres u hpc hsp_al
      hsp_lo hsp_hi hx8 hx9 hx18 hx19 hx20 hx21 hx26 hx27 hstat.seed.1 hstat.seed.2 hN hsI' hob hab habN hctr hvf)
      (m₂ := 0)
      (P₂ := fun t₀ r₀ _ (t : MachineState) (r : (Node × Node) × List Node × List Node) (c : ExecCost) =>
        t = t₀ ∧ r = ((0, 0), r₀.1, r₀.2) ∧ c = ⟨0, 0, 0, 0⟩)
      (fun t₀ r₀ _ _ _ => by
        obtain ⟨auth, sv⟩ := r₀
        exact (SimRun.of_steps_val ((0, 0), auth, sv) (Steps.refl t₀)).conseq le_rfl
          (fun _ _ _ h _ => h))).conseq (by omega) ?_
    rintro t r c ⟨t₀, r₀, c₁, c₂, ⟨⟨hpcT, _, hregs, hframe, hl1, hl2, hn1, hn2⟩, hcs, hcc⟩, _,
      ⟨rfl, rfl, rfl⟩, _, rfl⟩ _
    exact ⟨hpc' _ hpcT, fun h => absurd h hm, hl1, hl2, hn1, hn2, hregs, hbtFrame_memEq hl hsI' hsp hframe,
      by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega⟩

/-! ### 9. One layer -/

def LAYER_STEPS (l : Nat) : Nat := 60 + 476 * htMaxCtr l + BuildTree.htBuildTreeMaxSteps (htHeight l)
def LAYER_CYCLES (l : Nat) : Nat :=
  63 + (561 + ORACLE_QUERY_RISCV_CYCLES) * htMaxCtr l + BuildTree.htBuildTreeMaxCycles (htHeight l)
def LAYER_FAIL_CYCLES (l : Nat) : Nat :=
  39 + (561 + ORACLE_QUERY_RISCV_CYCLES) * htMaxCtr l

/-- Registers the HT phase may change (`sp`, `s6..s9` are kept). -/
def htClob : List Reg :=
  [.x1, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x18, .x19, .x20, .x21,
   .x26, .x27, .x28, .x29, .x30, .x31]

/-- What an accepted layer leaves behind (state after the loop tail). -/
def LayerOk (l remPos ctr : Nat) (v : WotsDigits) (r : (Node × Node) × List Node × List Node)
    (t : MachineState) : Prop :=
  t.pc = (if l + 1 < 4 then 0x1390#64 else 0x14c0#64) ∧ t.getReg .x3 = BitVec.ofNat 64 (l + 1) ∧
  t.getReg .x4 = BitVec.ofNat 64 (remPos / 2 ^ htHeight l) ∧ (l + 1 < 4 → BuildTree.ChildAt t r.1.1 r.1.2) ∧
  ctr < htMaxCtr l ∧
  t.getMem (BitVec.ofNat 64 (0x1350 + 8 * (1 + l))) = BitVec.ofNat 64 (ctr % htWireRadix l) ∧
  r.2.1.length = htHeight l ∧ r.2.2.length = htL l ∧
  NarrAt t (9 + l) (r.2.2.getD (step1Idx l v) 0) ∧
  (∀ j < htL l - 1, NarrAt t (14 + htOthBase l + j) ((removeAt (step1Idx l v) r.2.2).getD j 0)) ∧
  (∀ h < htHeight l, NarrAt t (139 + htAuthBase l + h) (r.2.1.getD h 0))

theorem memEq_layer {l : Nat} {r : List (Nat × Nat)} {s t : MachineState} (h : MemEqOutside r s t)
    (hsub : ∀ x ∈ r, x ∈ layerMem l) : MemEqOutside (layerMem l) s t :=
  BgsOwnerBase.memEq_sub h fun x hx => ⟨x, hsub x hx, le_rfl, le_rfl⟩

theorem htLayer (sk : SecretKey) (msg : Message) (pos l remPos : Nat) (cur : Node × Node) (hl : l < 4)
    (hpos : pos < POS_LIMIT) (hrp : remPos = pos / 2 ^ htBitOffset l) (s : MachineState)
    (hpc : s.pc = 0x1390#64) (hstat : SignStatic sk msg s) (hx3 : s.getReg .x3 = BitVec.ofNat 64 l)
    (hx4 : s.getReg .x4 = BitVec.ofNat 64 remPos) (hch : BuildTree.ChildAt s cur.1 cur.2) :
    SimRun signImage s (htLayerM (skSeedOf sk) l remPos cur) (LAYER_STEPS l)
      (fun t o c => c.steps ≤ LAYER_STEPS l ∧
        c.cycles ≤ (match o with | none => LAYER_FAIL_CYCLES l | some _ => LAYER_CYCLES l) ∧
        RegsPreserved htClob s t ∧ MemEqOutside (layerMem l) s t ∧
        match o with
        | none => t.pc = 0x2710#64 ∧ t.getReg .x3 = BitVec.ofNat 64 l ∧ t.getReg .x4 = BitVec.ofNat 64 remPos
        | some (ctr, v, r) => LayerOk l remPos ctr v r t) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hpow⟩ := ht_cfg l hl
  have hrp37 : remPos < 2 ^ 37 := by
    rw [hrp]; unfold POS_LIMIT HT_INST at hpos; exact lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  have hpres : remPos % 2 ^ htHeight l < htN l := by rw [hrp]; exact leaf_pres pos l hl hpos
  have hleaf : remPos % 2 ^ htHeight l < 2 ^ htHeight l := Nat.mod_lt _ (by positivity)
  obtain ⟨u1, hst1, hpc1, hregs1, hmem1, h1x8, h1x9, h1x18, h1x19, h1x20, h1x21, h1x26, h1x27, htail1⟩ :=
    htPre sk msg l remPos cur hl hrp37 s hpc hstat hx3 hx4 hch
  have hstat1 : SignStatic sk msg u1 := hstat.of_memEqOutside (hregs1 .x2 (by decide)) hmem1
    (by intro r hr; simp at hr; subst hr; simp [StaticFree, SEL_LO])
  have h1x3 : u1.getReg .x3 = BitVec.ofNat 64 l := (hregs1 .x3 (by decide)).trans hx3
  have h1x4 : u1.getReg .x4 = BitVec.ofNat 64 remPos := (hregs1 .x4 (by decide)).trans hx4
  have hS := hwSearch sk msg l (remPos / 2 ^ htHeight l) (remPos % 2 ^ htHeight l) cur hl (by omega)
    (htMaxCtr l) 0 u1 (htMaxCtr_pos l) (by omega) hpc1 hstat1 h1x3 h1x8 h1x9 h1x21 htail1
  unfold htLayerM
  refine (SimRun.steps_then hst1 (SimRun.bind hS (m₂ := 21 + BuildTree.htBuildTreeMaxSteps (htHeight l))
    (P₂ := fun _ _ _ (t : MachineState) (o : Option (Nat × WotsDigits × ((Node × Node) × List Node × List Node)))
      (c : ExecCost) =>
      c.steps ≤ 21 + BuildTree.htBuildTreeMaxSteps (htHeight l) ∧
      c.cycles ≤ (match o with | none => 0 | some _ => 24 + BuildTree.htBuildTreeMaxCycles (htHeight l)) ∧
      RegsPreserved htClob s t ∧ MemEqOutside (layerMem l) s t ∧
      match o with
      | none => t.pc = 0x2710#64 ∧ t.getReg .x3 = BitVec.ofNat 64 l ∧ t.getReg .x4 = BitVec.ofNat 64 remPos
      | some (ctr, v, r) => LayerOk l remPos ctr v r t)
    (fun t found c₁ hP _ => ?_))).conseq (by unfold LAYER_STEPS; omega) ?_
  · obtain ⟨_, _, hregsT, hmemT, hm⟩ := hP
    have hregs_sT : RegsPreserved htClob s t := hregs1.trans hregsT (by decide) (by decide)
    have hmem_sT : MemEqOutside (layerMem l) s t :=
      (memEq_layer (l := l) hmem1 (by intro x hx; simp at hx; subst hx; simp [layerMem])).trans
        (memEq_layer hmemT (by intro x hx; simp [layerMem, hx]))
    have htx3 : t.getReg .x3 = BitVec.ofNat 64 l := (hregsT .x3 (by decide)).trans h1x3
    rcases found with _ | ⟨ctr, v⟩
    · refine (SimRun.of_steps_val none (Steps.refl t)).conseq (by omega) ?_
      rintro u o c ⟨rfl, rfl, rfl⟩ _
      exact ⟨by simp, by simp, hregs_sT, hmem_sT, hm, htx3, (hregsT .x4 (by decide)).trans h1x4⟩
    · obtain ⟨hctr, hpcT, htx8, htx11, hv, hdig⟩ := hm
      have hstatT : SignStatic sk msg t :=
        hstat1.of_memEqOutside (hregsT .x2 (by decide)) hmemT staticFree_hwMem
      obtain ⟨u2, hst2, hpc2, hu2x1, hu2x8, hu2x9, hu2x21, hregs2, hmem2, hu2c48, hu2ctr⟩ :=
        hwOk sk msg l ctr (step1Idx l v) hl
          (lt_of_lt_of_le hctr (le_trans (htMaxCtr_le l) (by norm_num))) t hpcT hstatT htx3 htx8 htx11
      have hstat2 : SignStatic sk msg u2 :=
        hstatT.of_memEqOutside (hregs2 .x2 (by decide)) hmem2 (staticFree_okMem l hl)
      have hk : ∀ rg, rg ∉ hwClob → rg ∉ [Reg.x1, .x5, .x6, .x8, .x9, .x21] → u2.getReg rg = u1.getReg rg :=
        fun rg h1 h2 => (hregs2 rg h2).trans (hregsT rg h1)
      have hdig2 : ∀ i < htL l, (u2.getByte (ADDR_DIGITS + BitVec.ofNat 64 i)).toNat = wotsNat v i := by
        intro i hi
        have hi24 : i < 24 := lt_of_lt_of_le hi (Codebook.htL_le_24 l)
        rw [getByte_of_getMem (hmem2 _ ?_)]
        · exact hdig i hi
        · intro r hr
          simp only [okMem, List.mem_cons, List.not_mem_nil, or_false] at hr
          rw [alignToDword_toNat, digits_toNat i hi24]
          rcases hr with rfl | rfl <;> (dsimp only; omega)
      have hT := htTree sk msg l (remPos / 2 ^ htHeight l) (remPos % 2 ^ htHeight l) (step1Idx l v) v hl hleaf
        hpres rfl hv u2 hpc2 hstat2 hu2x1 hu2x8 hu2x9 ((hk .x18 (by decide) (by decide)).trans h1x18)
        ((hk .x19 (by decide) (by decide)).trans h1x19) ((hk .x20 (by decide) (by decide)).trans h1x20) hu2x21
        ((hk .x26 (by decide) (by decide)).trans h1x26) ((hk .x27 (by decide) (by decide)).trans h1x27)
        hu2c48 hdig2
      refine (SimRun.steps_then hst2 (SimRun.bind hT (m₂ := 4)
        (P₂ := fun t3 r _ (t4 : MachineState)
          (o : Option (Nat × WotsDigits × ((Node × Node) × List Node × List Node))) (c : ExecCost) =>
          c = ⟨4, 4, 0, 0⟩ ∧ o = some (ctr, v, r) ∧ LayerOk l remPos ctr v r t4 ∧
          RegsPreserved [.x3, .x4, .x5] t3 t4 ∧ (∀ a, t4.getMem a = t3.getMem a))
        (fun t3 r c3 hP3 _ => ?_))).conseq (by omega) ?_
      · obtain ⟨hpc3, hch3, hl1, hl2, hn1, hn2, hregs3, hmem3, _, _⟩ := hP3
        have hx3_3 : t3.getReg .x3 = BitVec.ofNat 64 l := by
          rw [hregs3 .x3 (by decide), hregs2 .x3 (by decide), htx3]
        obtain ⟨t4, hst4, hpc4, hx3_4, hx4_4, hregs4, hmem4⟩ := htTail l hl t3 hpc3 hx3_3
        refine (SimRun.of_steps_val (some (ctr, v, r)) hst4).conseq le_rfl ?_
        rintro t' o' c' ⟨rfl, rfl, rfl⟩ _
        have hsI := step1Idx_lt l v
        refine ⟨rfl, rfl, ⟨hpc4, hx3_4, ?_, fun h => BuildTree.ChildAt.of_eq (hch3 (by omega)) hmem4, hctr, ?_, hl1,
          hl2, ?_, ?_, fun h hh => narrAt_of_eq hmem4 (hn2 h hh)⟩, hregs4, hmem4⟩
        · rw [hx4_4, hregs3 .x18 (by decide), hk .x18 (by decide) (by decide), h1x18]
        · rw [hmem4, hmem3 _ ?_, hu2ctr]
          rw [bv_ofNat_toNat_of_lt (by omega)]
          exact treeMem_gap l _ (by omega) (by omega)
        · have h := hn1 (step1Idx l v) hsI
          unfold chainIdxNat at h
          rw [if_pos rfl] at h
          exact narrAt_of_eq hmem4 h
        · intro j hj
          exact narrAt_of_eq hmem4 (narr_removeAt hl2 hsI hn1 j hj)
      · rintro t4 o c ⟨c', ⟨t3, r, c3, c4, ⟨_, _, _, _, _, _, hregs3, hmem3, hcs3, hcc3⟩, _,
          ⟨rfl, rfl, hok, hregs4, hmem4⟩, _, rfl⟩, _, rfl⟩ _
        refine ⟨by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega, ?_, ?_, hok⟩
        · have r23 : RegsPreserved htClob t t3 := hregs2.trans hregs3 (by decide) (by decide)
          exact (hregs_sT.trans r23 (fun _ h => h) (fun _ h => h)).trans hregs4 (fun _ h => h) (by decide)
        · intro a ha
          rw [hmem4, memEq_layer hmem3 (by intro x hx; simp [layerMem, hx]) a ha,
            memEq_layer hmem2 (by intro x hx; simp [layerMem, hx]) a ha, hmem_sT a ha]
  · rintro t o c ⟨c', ⟨t₁, a, c₁, c₂, ⟨hcs1, hcc1, _⟩, _, ⟨hcs2, hcc2, hregs, hmem, hm⟩, _, rfl⟩, _, rfl⟩ _
    refine ⟨by simp only [ExecCost.add]; unfold LAYER_STEPS; omega, ?_, hregs, hmem, hm⟩
    rcases o with _ | ⟨ctr, v, r⟩
    · simp only [ExecCost.add] at hcc2 ⊢; unfold LAYER_FAIL_CYCLES; omega
    · simp only [ExecCost.add] at hcc2 ⊢; unfold LAYER_CYCLES; omega

/-! ### 10. The layer loop -/

/-- Everything the HT phase may write: scratch, `DIGITS`, `CTRS[1..6]`, the `ht_build_tree` stack frame, and the
    HT `NARR` slots `8..11`, `61..140`, `144..180`. -/
def htMem : List (Nat × Nat) :=
  [(0x1000, 0x11c0), (0x1200, 0x1220), (0x1300, 0x1318), (0x1358, 0x1388), (0x1600, 0x1740), (0x2800, 0x2980),
   (0x2a00, 0x2a80), (SEL_LO - 48, SEL_LO), narrRng 9 12, narrRng 59 138, narrRng 143 179]

theorem staticFree_htMem : ∀ r ∈ htMem, StaticFree r := by
  intro r hr
  simp only [htMem, narrRng, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [StaticFree, SEL_LO]; omega)

theorem layerMem_sub (l : Nat) (hl : l < 4) : ∀ x ∈ layerMem l, ∃ y ∈ htMem, y.1 ≤ x.1 ∧ x.2 ≤ y.2 := by
  interval_cases l <;> decide

theorem layerMem_disj (l : Nat) (hl : l < 4) (k : Nat)
    (hk : k < 9 + l ∨ (59 ≤ k ∧ k < 14 + htOthBase l) ∨ (143 ≤ k ∧ k < 139 + htAuthBase l)) :
    ∀ r ∈ layerMem l, r.2 ≤ 0x3000 + 32 * k ∨ 0x3000 + 32 * k + 24 ≤ r.1 := by
  obtain ⟨hh1, _, hL2, _, hob45, hab4, _, _, habN, hstepO, hstepA, _, hob125, hab41, _⟩ := ht_cfg l hl
  unfold N_NARR at habN
  intro r hr
  simp only [layerMem, hwMem, okMem, treeMem, narrRng, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  rcases hr with ((rfl | rfl | rfl) | rfl | rfl | rfl) | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [SEL_LO]; omega)

theorem layerMem_ctrs (l j : Nat) (hl : l < 4) (hj : j < 4) (hjl : j ≠ l) :
    ∀ r ∈ layerMem l, 0x1350 + 8 * (1 + j) < r.1 ∨ r.2 ≤ 0x1350 + 8 * (1 + j) := by
  intro r hr
  simp only [layerMem, hwMem, okMem, treeMem, narrRng, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  rcases hr with ((rfl | rfl | rfl) | rfl | rfl | rfl) | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [SEL_LO]; omega)

/-- Loop invariant at `sign_ht_loop` (layer `l < 4`) or at `call pack_sig` (`l = 4`). -/
structure HtInv (sk : SecretKey) (msg : Message) (pos l remPos : Nat) (cur : Node × Node)
    (s1s oths auths : List Node) (ctrs : List Nat) (s : MachineState) : Prop where
  pc : s.pc = if l < 4 then 0x1390#64 else 0x14c0#64
  st : SignStatic sk msg s
  gp : s.getReg .x3 = BitVec.ofNat 64 l
  tp : s.getReg .x4 = BitVec.ofNat 64 remPos
  rp : remPos = pos / 2 ^ htBitOffset l
  child : l < 4 → BuildTree.ChildAt s cur.1 cur.2
  len1 : s1s.length = l
  len2 : oths.length = htOthBase l - 45
  len3 : auths.length = htAuthBase l - 4
  len4 : ctrs.length = l
  n1 : ∀ j < l, NarrAt s (9 + j) (s1s.getD j 0)
  n2 : ∀ j < htOthBase l - 45, NarrAt s (59 + j) (oths.getD j 0)
  n3 : ∀ j < htAuthBase l - 4, NarrAt s (143 + j) (auths.getD j 0)
  c : ∀ j < l, s.getMem (BitVec.ofNat 64 (0x1350 + 8 * (1 + j))) =
      BitVec.ofNat 64 (ctrs.reverse.getD j 0 % htWireRadix j) ∧
    ctrs.reverse.getD j 0 < htMaxCtr j

theorem HtInv.step {sk : SecretKey} {msg : Message} {pos l remPos : Nat} {cur : Node × Node}
    {s1s oths auths : List Node} {ctrs : List Nat} {s t : MachineState} (hl : l < 4) (ctr : Nat)
    (v : WotsDigits) (r : (Node × Node) × List Node × List Node)
    (hinv : HtInv sk msg pos l remPos cur s1s oths auths ctrs s) (hstat : SignStatic sk msg t)
    (hmem : MemEqOutside (layerMem l) s t) (hok : LayerOk l remPos ctr v r t) :
    HtInv sk msg pos (l + 1) (remPos / 2 ^ htHeight l) r.1 (s1s ++ [r.2.2.getD (step1Idx l v) 0])
      (oths ++ removeAt (step1Idx l v) r.2.2) (auths ++ r.2.1) (ctr :: ctrs) t := by
  obtain ⟨hpcT, hx3T, hx4T, hchT, hctrT, hctrsT, hl1, hl2, hn8, hnO, hnA⟩ := hok
  obtain ⟨hh1, _, hL2, _, hob45, hab4, _, _, habN, hstepO, hstepA, hstepB, _, _, _⟩ := ht_cfg l hl
  unfold N_NARR at habN
  have hsI := step1Idx_lt l v
  have hrlen : (removeAt (step1Idx l v) r.2.2).length = htL l - 1 := by
    rw [length_removeAt _ _ (by omega), hl2]
  have keep : ∀ k nd, (k < 9 + l ∨ (59 ≤ k ∧ k < 14 + htOthBase l) ∨ (143 ≤ k ∧ k < 139 + htAuthBase l)) →
      NarrAt s k nd → NarrAt t k nd := fun k nd hk h =>
    BgsOwnerBase.narrAt_keep (by unfold N_NARR; omega) hmem (layerMem_disj l hl k hk) h
  refine ⟨hpcT, hstat, hx3T, hx4T, ?_, hchT, by simp [hinv.len1], ?_, ?_, by simp [hinv.len4], ?_, ?_, ?_, ?_⟩
  · rw [hinv.rp, Nat.div_div_eq_div_mul, ← Nat.pow_add, hstepB]
  · rw [List.length_append, hinv.len2, hrlen]; omega
  · rw [List.length_append, hinv.len3, hl1]; omega
  · intro j hj
    by_cases hjl : j < l
    · rw [getD_app_left' _ _ _ _ (by rw [hinv.len1]; exact hjl)]
      exact keep _ _ (by omega) (hinv.n1 j hjl)
    · rw [getD_app_right' _ _ _ _ (by rw [hinv.len1]; omega), hinv.len1, show j - l = 0 by omega,
        show j = l by omega]
      exact hn8
  · intro j hj
    by_cases hjl : j < htOthBase l - 45
    · rw [getD_app_left' _ _ _ _ (by rw [hinv.len2]; exact hjl)]
      exact keep _ _ (by omega) (hinv.n2 j hjl)
    · rw [getD_app_right' _ _ _ _ (by rw [hinv.len2]; omega), hinv.len2]
      have h := hnO (j - (htOthBase l - 45)) (by omega)
      rwa [show 14 + htOthBase l + (j - (htOthBase l - 45)) = 59 + j by omega] at h
  · intro j hj
    by_cases hjl : j < htAuthBase l - 4
    · rw [getD_app_left' _ _ _ _ (by rw [hinv.len3]; exact hjl)]
      exact keep _ _ (by omega) (hinv.n3 j hjl)
    · rw [getD_app_right' _ _ _ _ (by rw [hinv.len3]; omega), hinv.len3]
      have h := hnA (j - (htAuthBase l - 4)) (by omega)
      rwa [show 139 + htAuthBase l + (j - (htAuthBase l - 4)) = 143 + j by omega] at h
  · intro j hj
    have hrl : ctrs.reverse.length = l := by rw [List.length_reverse, hinv.len4]
    rw [List.reverse_cons]
    by_cases hjl : j < l
    · rw [getD_app_left' _ _ _ _ (by rw [hrl]; exact hjl)]
      obtain ⟨hm, hlt⟩ := hinv.c j hjl
      refine ⟨?_, hlt⟩
      rw [← hm]
      apply hmem
      have := layerMem_ctrs l j hl (by omega) (by omega)
      rw [bv_ofNat_toNat_of_lt (by omega)]
      exact this
    · rw [getD_app_right' _ _ _ _ (by rw [hrl]; omega), hrl, show j - l = 0 by omega, show j = l by omega]
      exact ⟨hctrsT, hctrT⟩

/-- Outcome of the HT phase (relative to its entry state `s`). -/
def HtPost (sk : SecretKey) (msg : Message) (pos : Nat) (s t : MachineState)
    (res : Sum Nat (List Node × List Node × List Node × List Nat)) : Prop :=
  SignStatic sk msg t ∧ MemEqOutside htMem s t ∧ RegsPreserved htClob s t ∧
  match res with
  | Sum.inl l => t.pc = AutoLayout.SG_PC_memo_reject ∧ l < 4 ∧ t.getReg .x3 = BitVec.ofNat 64 l ∧
      t.getReg .x4 = BitVec.ofNat 64 (memoIdx l pos)
  | Sum.inr (s1s, oths, auths, ctrs) => t.pc = 0x14c0#64 ∧
      s1s.length = 4 ∧ oths.length = 80 ∧ auths.length = 37 ∧ ctrs.length = 4 ∧
      (∀ l < 4, NarrAt t (9 + l) (s1s.getD l 0)) ∧ (∀ j < 80, NarrAt t (59 + j) (oths.getD j 0)) ∧
      (∀ j < 37, NarrAt t (143 + j) (auths.getD j 0)) ∧
      (∀ l < 4, t.getMem (BitVec.ofNat 64 (0x1350 + 8 * (1 + l))) =
          BitVec.ofNat 64 (ctrs.getD l 0 % htWireRadix l) ∧
        ctrs.getD l 0 < htMaxCtr l)

def htStepsRem : Nat → Nat
  | 0 => 0
  | rem + 1 => LAYER_STEPS (D_LAYERS - (rem + 1)) + htStepsRem rem

def htCyclesRem : Nat → Nat
  | 0 => 0
  | rem + 1 => LAYER_CYCLES (D_LAYERS - (rem + 1)) + htCyclesRem rem

def htFailCyclesRem : Nat → Nat
  | 0 => 0
  | rem + 1 =>
      let l := D_LAYERS - (rem + 1)
      if rem = 0 then LAYER_FAIL_CYCLES l
      else max (LAYER_FAIL_CYCLES l) (LAYER_CYCLES l + htFailCyclesRem rem)

theorem htLoop (sk : SecretKey) (msg : Message) (pos : Nat) (hpos : pos < POS_LIMIT) (s0 : MachineState) :
    ∀ (rem : Nat), rem ≤ D_LAYERS → ∀ (remPos : Nat) (cur : Node × Node) (s1s oths auths : List Node)
      (ctrs : List Nat) (s : MachineState),
      HtInv sk msg pos (D_LAYERS - rem) remPos cur s1s oths auths ctrs s →
      MemEqOutside htMem s0 s → RegsPreserved htClob s0 s →
      SimRun signImage s (signHtLoopE (skSeedOf sk) rem remPos cur s1s oths auths ctrs) (htStepsRem rem)
        (fun t res c => HtPost sk msg pos s0 t res ∧ c.steps ≤ htStepsRem rem ∧
          c.cycles ≤ (match res with | Sum.inl _ => htFailCyclesRem rem | Sum.inr _ => htCyclesRem rem)) := by
  intro rem
  induction rem with
  | zero =>
    intro _ remPos cur s1s oths auths ctrs s hinv hmem hregs
    have h4 : D_LAYERS - 0 = 4 := rfl
    rw [h4] at hinv
    refine (SimRun.of_steps_val (Sum.inr (s1s, oths, auths, ctrs.reverse)) (Steps.refl s)).conseq le_rfl ?_
    rintro t res c ⟨rfl, rfl, rfl⟩ _
    have hpc := hinv.pc
    rw [if_neg (by decide)] at hpc
    refine ⟨⟨hinv.st, hmem, hregs, hpc, hinv.len1, ?_, ?_, by rw [List.length_reverse, hinv.len4], hinv.n1,
      fun j hj => hinv.n2 j (by decide +revert), fun j hj => hinv.n3 j (by decide +revert),
      fun l hl => hinv.c l hl⟩, by simp [htStepsRem], by simp [htCyclesRem]⟩
    · rw [hinv.len2]; rfl
    · rw [hinv.len3]; rfl
  | succ rem ih =>
    intro hrem remPos cur s1s oths auths ctrs s hinv hmem0 hregs0
    rw [signHtLoopE_succ]
    have hl : D_LAYERS - (rem + 1) < 4 := by unfold D_LAYERS; omega
    have hrem' : D_LAYERS - rem = D_LAYERS - (rem + 1) + 1 := by unfold D_LAYERS at hrem ⊢; omega
    have hpc : s.pc = 0x1390#64 := by rw [hinv.pc, if_pos hl]
    have hL := htLayer sk msg pos (D_LAYERS - (rem + 1)) remPos cur hl hpos hinv.rp s hpc hinv.st hinv.gp hinv.tp
      (hinv.child hl)
    refine (SimRun.bind hL (m₂ := htStepsRem rem)
      (P₂ := fun _ o _ t res c => HtPost sk msg pos s0 t res ∧ c.steps ≤ htStepsRem rem ∧
        match o with
        | none => c.cycles = 0 ∧ ∃ l', res = Sum.inl l'
        | some _ => (rem = 0 → ∃ y, res = Sum.inr y) ∧
            c.cycles ≤ (match res with | Sum.inl _ => htFailCyclesRem rem | Sum.inr _ => htCyclesRem rem))
      (fun t o c₁ hP _ => ?_)).conseq (by simp only [htStepsRem]; omega) ?_
    · obtain ⟨_, _, hregsL, hmemL, hm⟩ := hP
      have hmemH : MemEqOutside htMem s t := BgsOwnerBase.memEq_sub hmemL (layerMem_sub _ hl)
      have hmem0t : MemEqOutside htMem s0 t := hmem0.trans hmemH
      have hregs0t : RegsPreserved htClob s0 t := hregs0.trans hregsL (fun _ h => h) (fun _ h => h)
      have hstatT : SignStatic sk msg t :=
        hinv.st.of_memEqOutside (hregsL .x2 (by decide)) hmemH staticFree_htMem
      rcases o with _ | ⟨ctr, v, r⟩
      · refine (SimRun.of_steps_val (Sum.inl (D_LAYERS - (rem + 1))) (Steps.refl t)).conseq (by omega) ?_
        rintro u res c ⟨rfl, rfl, rfl⟩ _
        obtain ⟨hpcT, hx3T, hx4T⟩ := hm
        exact ⟨⟨hstatT, hmem0t, hregs0t, hpcT, hl, hx3T, by rw [hx4T, hinv.rp]; rfl⟩, by simp, rfl, ⟨_, rfl⟩⟩
      · have hinv' := HtInv.step hl ctr v r hinv hstatT hmemL hm
        rw [← hrem'] at hinv'
        by_cases hr0 : rem = 0
        · subst hr0
          have h4 : D_LAYERS - 0 = 4 := rfl
          rw [h4] at hinv'
          refine (SimRun.of_steps_val (Sum.inr (s1s ++ [r.2.2.getD (step1Idx (D_LAYERS - 1) v) 0],
            oths ++ removeAt (step1Idx (D_LAYERS - 1) v) r.2.2, auths ++ r.2.1, (ctr :: ctrs).reverse))
            (Steps.refl t)).conseq (by simp [htStepsRem]) ?_
          rintro u res c ⟨rfl, rfl, rfl⟩ _
          have hpc' := hinv'.pc
          rw [if_neg (by decide)] at hpc'
          refine ⟨⟨hinv'.st, hmem0t, hregs0t, hpc', hinv'.len1, ?_, ?_, by rw [List.length_reverse, hinv'.len4],
            hinv'.n1, fun j hj => hinv'.n2 j (by decide +revert), fun j hj => hinv'.n3 j (by decide +revert),
            fun l' hl' => hinv'.c l' hl'⟩, by simp [htStepsRem], fun _ => ⟨_, rfl⟩, by simp [htCyclesRem]⟩
          · rw [hinv'.len2]; rfl
          · rw [hinv'.len3]; rfl
        · refine (ih (by omega) _ _ _ _ _ _ t hinv' hmem0t hregs0t).conseq le_rfl ?_
          rintro u res c ⟨hpost, hcs, hcc⟩ _
          exact ⟨hpost, hcs, fun h => absurd h hr0, hcc⟩
    · rintro t res c ⟨t₁, o, c₁, c₂, ⟨hcs1, hcc1, _⟩, _, ⟨hpost, hcs2, hcc2⟩, _, rfl⟩ _
      refine ⟨hpost, by simp only [ExecCost.add, htStepsRem]; omega, ?_⟩
      rcases o with _ | _
      · obtain ⟨hc0, _, hres⟩ := hcc2
        subst hres
        simp only [ExecCost.add, htFailCyclesRem] at hcc1 ⊢
        rw [hc0, Nat.add_zero]
        split_ifs <;> omega
      · obtain ⟨hrz, hcc2'⟩ := hcc2
        rcases res with l' | y
        · have hr0 : rem ≠ 0 := fun h => by obtain ⟨y, hy⟩ := hrz h; cases hy
          simp only [ExecCost.add, htFailCyclesRem, hr0, ↓reduceIte] at hcc1 hcc2' ⊢
          omega
        · simp only [ExecCost.add, htCyclesRem] at hcc1 hcc2' ⊢; omega

/-! ### 11. The HT phase -/

/-- `CTRS[1 + l]` in the `TablesAndCtrs` spelling. -/
theorem ctrs_cell (l : Nat) : ADDR_CTRS + BitVec.ofNat 64 (8 * (1 + l)) = BitVec.ofNat 64 (0x1350 + 8 * (1 + l)) := by
  rw [show ADDR_CTRS = BitVec.ofNat 64 0x1350 from rfl, bv_ofNat_add]

def HT_STEPS : Nat := 1 + htStepsRem D_LAYERS
def HT_CYCLES : Nat := 1 + htCyclesRem D_LAYERS
def HT_FAIL_CYCLES : Nat := 1 + htFailCyclesRem D_LAYERS

/-- **HT phase of `_start`** (`signCode[227..304)`): from `li gp, 0` (`pc = 0x138c`, the end of the forest phase,
    `tp = pos`, the merged forest children `cur` in `CHILD`) the machine lockstep-simulates
    `signHtLoopE (skSeedOf sk) 4 pos cur [] [] [] []`. A failing layer `l` ends at `memo_reject` with `gp = l`,
    `tp = memoIdx l pos`; success ends at `call pack_sig` (`0x14c0`) with the `4 + 80 + 37` HT nodes in `NARR` and the
    four HT counters, reduced modulo the wire radix, in `CTRS[1..4]`. `SignStatic` is kept; memory changes only inside `htMem`, registers only
    inside `htClob`. -/
theorem ht_spec (sk : SecretKey) (msg : Message) (pos : Nat) (cur : Node × Node) (hpos : pos < POS_LIMIT)
    (s : MachineState) (hpc : s.pc = 0x138c#64) (hstat : SignStatic sk msg s)
    (htp : s.getReg .x4 = BitVec.ofNat 64 pos) (hch : BuildTree.ChildAt s cur.1 cur.2) :
    SimRun signImage s (signHtLoopE (skSeedOf sk) D_LAYERS pos cur [] [] [] []) HT_STEPS
      (fun t res c => HtPost sk msg pos s t res ∧ c.steps ≤ HT_STEPS ∧
        c.cycles ≤ (match res with | Sum.inl _ => HT_FAIL_CYCLES | Sum.inr _ => HT_CYCLES)) := by
  have hst := symRun_reloc tSymLi tIndepLi tcLi s hpc trivial
  set s1 := tSymLi.res.st.toState s (tSymLi.res.pc.eval s + (0x138c#64 - 0x1000#64))
  have hregs1 : RegsPreserved [.x3] s s1 := SymState.regsPreserved tPresLi s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil tMemNilLi s _
  have hinv : HtInv sk msg pos (D_LAYERS - D_LAYERS) pos cur [] [] [] [] s1 := by
    rw [show D_LAYERS - D_LAYERS = 0 from rfl]
    refine ⟨?_, hstat.of_memEqOutside (ranges := []) (hregs1 .x2 (by decide)) (fun a _ => hmem1 a) (by simp), ?_,
      (hregs1 .x4 (by decide)).trans htp, by simp [htBitOffset], fun _ => BuildTree.ChildAt.of_eq hch hmem1,
      rfl, rfl, rfl, rfl, fun j hj => absurd hj (by omega), fun j hj => absurd hj (by decide +revert),
      fun j hj => absurd hj (by decide +revert), fun j hj => absurd hj (by omega)⟩
    · simp only [s1, SymState.toState_pc, tSymLi.res, E.eval]; decide
    · simp [s1, tSymLi.res, RegFile.get, E.eval]
  have hL := htLoop sk msg pos hpos s D_LAYERS le_rfl pos cur [] [] [] [] s1 hinv (fun a _ => hmem1 a)
    (hregs1.mono (by decide))
  refine (SimRun.steps_then hst hL).conseq (le_of_eq (by rw [show tSymLi.res.steps = 1 from rfl]; rfl)) ?_
  rintro t res c ⟨c', ⟨hpost, hcs, hcc⟩, _, rfl⟩ _
  have e1 : tSymLi.res.steps = 1 := rfl
  have e2 : tSymLi.res.cycles = 1 := rfl
  refine ⟨hpost, ?_, ?_⟩
  · simp only [ExecCost.add, HT_STEPS, e1]; omega
  · rcases res with l' | y <;> simp only [ExecCost.add, HT_FAIL_CYCLES, HT_CYCLES, e2] at hcc ⊢ <;> omega

end ShrincsGolfCandidate.Bgs4.Machine.SignHt
