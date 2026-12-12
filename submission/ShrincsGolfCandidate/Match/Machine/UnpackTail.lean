import ShrincsGolfCandidate.Match.Machine.UnpackSlots

/-! # Lane U: counters, salt, bit setup (39 to 63), carried remainders (89 to 111), test & epilogue -/

namespace ShrincsGolfCandidate.S2769.Machine.UnpackU

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2795 (FracCodec.decode FracCodec.decode_cons FracCodec.decodeChecked)
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafByteSpecs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.DivLimbs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### 39 to 58 -/

shrincs_block eP := symRun {} (ucut 38 5) (PU 38) 29
shrincs_block eE := symRun {} (ucut 43 5) (PU 43) 5
shrincs_block eG := symRun {} (ucut 48 7) (PU 48) 7

/-- Digits, constants and frame between the loops. -/
structure MidI (s0 : MachineState) (sp : Nat) (sig : Sig) (N : Nat) (t : MachineState) : Prop where
  fr : Fr s0 sp sig t
  s3 : t.getReg .x19 = 0x1a00#64
  digs : Digs t N 185

theorem MidI.next {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} {N : Nat} {s t : MachineState} (h : MidI s0 sp sig N s)
    {clob : List Reg} (hr : RegsPreserved clob s t) (hc : (Reg.x2 ∉ clob ∧ Reg.x3 ∉ clob ∧ Reg.x4 ∉ clob) ∧ Reg.x19 ∉ clob)
    {rs : List (Nat × Nat)} (hm : MemEqOutside rs s t) (hrs : ∀ r ∈ rs, 0x1060 ≤ r.1 ∧ r.2 ≤ 0x1070 ∨ 0x1090 ≤ r.1 ∧ r.2 ≤ 0x10e0) : MidI s0 sp sig N t where
  fr := h.fr.next hsp hr hc.1 hm fun r hr => .inl (hrs r hr)
  s3 := (hr _ hc.2).trans h.s3
  digs := h.digs.keep le_rfl hm fun r hr => by have := hrs r hr; omega

/-- Digit `i` loaded at a fixed offset from `s3`. -/
theorem MidI.at {s0 : MachineState} {sp : Nat} {sig : Sig} {N : Nat} {t : MachineState} (h : MidI s0 sp sig N t) (i : Nat) (hi : i < 185) :
    t.getMem (t.getReg .x19 + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 (dig N i) := by
  rw [h.s3, show (0x1a00#64 : Word) = BitVec.ofNat 64 0x1a00 from rfl, bv_ofNat_add, h.digs i hi]

theorem dig_zero_lt4 (N l : Nat) (hl : l < 4) : dig N l = 0 := by
  have hr : smallRad.getD l 0 = 1 := by interval_cases l <;> decide
  rw [dig, hr, Nat.mod_one]

/-- The final partial stream byte, as `lbu` reads it, contains six stream bits followed by two chain bits. -/
theorem last_byte {t : MachineState} {sig : Sig} (h : readBuffer t 80 S_BYTES = sig) : (extractByte (t.getMem 2584#64) 5).zeroExtend 64 = BitVec.ofNat 64 (byt sig 2509 1) := by
  have e : (extractByte (t.getMem 2584#64) 5) = t.getByte 2589#64 := rfl
  have hb : (t.getByte 2589#64).toNat = byt sig 2509 1 := by
    rw [byt, ← rb_num h 2509 1 (by decide)]
    apply Nat.eq_of_testBit_eq; intro i
    rw [BitVec.testBit_toNat, BitVec.testBit_toNat]
    by_cases hi : i < 8
    · rw [readBuffer_getLsbD t (80 + 2509) 1 i hi, show 80 + 2509 + i / 8 = 2589 by omega, Nat.mod_eq_of_lt hi]
    · rw [BitVec.getLsbD_of_ge _ _ (by omega), BitVec.getLsbD_of_ge _ _ (by omega)]
  rw [e]
  apply BitVec.eq_of_toNat_eq
  have := byt_lt sig 2509 1
  rw [BitVec.zeroExtend, BitVec.toNat_setWidth, hb, BitVec.toNat_ofNat]

/-- The high bits of chain-like values 128 through 132, in `s5`, start with the two chain bits from the partial stream byte and continue with digit 14. -/
theorem bit_load {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} {N : Nat} (s : MachineState) (h : MidI s0 sp sig N s)
    (hpc : s.pc = PU 38) : ∃ t, Go 5 s t ∧ t.pc = PU 43 ∧ MidI s0 sp sig N t ∧ t.getReg .x21 = BitVec.ofNat 64 (bitT sig N) ∧ ∀ a, t.getMem a = s.getMem a := by
  have v := h.at 14 (by decide)
  have w := last_byte h.fr.raw
  have hB := byt_lt sig 2509 1
  have g1 := go_sym eP 5 (by decide) (by decide) s hpc (by
    simp only [Result.obligs, eP.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h.s3, h.fr.gp, and_true]; decide)
  have i1 := h.next hsp (SymState.regsPreserved (clob := [.x6, .x21]) (by decide) s _) (by decide) (t := eP.res.toState s) (rs := []) (fun a _ => rfl) (by simp)
  refine ⟨_, g1, rfl, i1, ?_, fun a => rfl⟩
  have e : (eP.res.toState s).getReg .x21 = s.getMem (s.getReg .x19 + BitVec.ofNat 64 (8 * 14)) <<< 2 ||| (extractByte (s.getMem 2584#64) 5).zeroExtend 64 >>> 6 := by
    simp only [Result.toState_getReg, eP.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h.fr.gp]; rfl
  rw [e, v, w, bv_shr_ofNat_eq _ _ (by omega), BitVec.or_comm, or_glue (show byt sig 2509 1 / 2 ^ 6 < 2 ^ 2 by omega) (by decide), bitT]
  exact congrArg _ (by omega)

/-- The stores affect only the two words of the destination row. -/
theorem row_store_frame {s t : MachineState} {p : Nat} {lo hi : Word} (hp : p + 16 < 2 ^ 64)
    (hm : ∀ a, t.getMem a = if a = BitVec.ofNat 64 (p + 8) then hi
      else if a = BitVec.ofNat 64 p then lo else s.getMem a) :
    MemEqOutside [(p, p + 16)] s t := by
  intro a ha
  have away (i : Nat) (hi : i < 16) : a ≠ BitVec.ofNat 64 (p + i) := by
    intro e
    have := ha _ List.mem_cons_self
    rw [e, bv_ofNat_toNat_of_lt (by omega)] at this
    omega
  rw [hm, if_neg (away 8 (by decide)), if_neg (by simpa using away 0 (by decide))]

theorem mid_run {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} {N : Nat} (s : MachineState) (h : MidI s0 sp sig N s)
    (hctr0 : ∀ l < 4, s0.getMem (BitVec.ofNat 64 (0x1070 + 8 * l)) = 0#64)
    (hpc : s.pc = PU 38) : ∃ t, Go 101 s t ∧ ChainI s0 sp sig N 0 t := by
  obtain ⟨t0, g0, p0, i0, a0, m0⟩ := bit_load hsp s h hpc
  have hc : ∀ l < 4, t0.getMem (BitVec.ofNat 64 (0x1070 + 8 * l)) = BitVec.ofNat 64 (dig N l) := fun l hl => by
    rw [dig_zero_lt4 N l hl, m0, h.fr.mem _ (by
      intro r hr
      simp only [wrk, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rw [bv_ofNat_toNat_of_lt (by omega)]
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega), hctr0 l hl]
  let j := eE.res.toState t0
  have gj := go_sym eE 5 (by decide) (by decide) t0 p0 trivial
  have rj : RegsPreserved [.x8, .x20, .x23, .x25, .x26] t0 j := SymState.regsPreserved rfl t0 _
  have j20 : j.getReg .x20 = 0x1060#64 := by
    simp [j, Result.toState_getReg, eE.res, RegFile.get, E.eval, BinOp.eval, i0.fr.gp]
  have j23 : j.getReg .x23 = 0x1a78#64 := by
    simp [j, Result.toState_getReg, eE.res, RegFile.get, E.eval, BinOp.eval, i0.s3]
  have j8 : j.getReg .x8 = 2652#64 := by
    simp [j, Result.toState_getReg, eE.res, RegFile.get, E.eval, BinOp.eval, i0.fr.gp]
  obtain ⟨t, gt, ret, cursor, rt, _, _, stores⟩ :=
    rowRecipe_run j rfl sig i0.fr.raw 2652 24 (by decide) (by decide) j8 rfl
      (by rw [j23]; decide) (by rw [j20]; decide) (by rw [j20]; decide) (by rw [j20]; decide) (by rw [j20, j23]; decide)
  have spill : j.getMem 0x1a78#64 = BitVec.ofNat 64 (dig N 15) := i0.digs 15 (by decide)
  have joined := or_glue (byt_lt sig 2580 3) (b := dig N 15) (by decide : 24 < 64)
  have hm : ∀ a, t.getMem a = if a = 0x1068#64 then BitVec.ofNat 64 (byt sig 2580 3 + dig N 15 * 2 ^ 24)
      else if a = 0x1060#64 then BitVec.ofNat 64 (byt sig 2572 8) else t0.getMem a := by
    intro a; rw [stores, j20, j23, spill]; exact congrArg (fun w => if a = 0x1068#64 then w else _) joined
  have kept := rj.trans rt (c := [.x20, .x23, .x25, .x26] ++ recipeClob) (by decide) (by decide)
  have mt := i0.next hsp kept (by decide) (row_store_frame (p := 0x1060) (by decide) hm) (by simp)
  have ht : t.pc = PU 48 := by
    rw [ret]; simp [j, Result.toState_getReg, eE.res, RegFile.get, E.eval]
  let u := eG.res.toState t
  have gu := go_sym eG 7 (by decide) (by decide) t ht trivial
  have ru : RegsPreserved [.x8, .x9, .x18, .x20, .x22, .x23, .x26] t u := SymState.regsPreserved rfl t _
  have mu := mt.next hsp ru (by decide) (rs := []) (fun a _ => rfl) (by simp)
  refine ⟨u, (((g0.trans gj).trans gt).trans gu).mono (by decide),
    ⟨mu.fr, rfl, mu.s3, rfl, mu.digs, fun i hi => absurd hi (by omega), ⟨?_, ?_, fun l hl => ?_⟩⟩, rfl, rfl, rfl,
    (ru _ (by decide)).trans ((kept _ (by decide)).trans a0), ?_, ?_, rfl⟩
  · change t.getMem 0x1060#64 = _; rw [hm, if_neg (by decide), if_pos rfl]
  · change t.getMem 0x1068#64 = _; rw [hm, if_pos rfl]
  · change t.getMem _ = _; rw [hm, if_neg (by rw [onat_inj] <;> omega), if_neg (by rw [onat_inj] <;> omega), hc l hl]
  · simp [u, Result.toState_getReg, eG.res, RegFile.get, E.eval, cursor]
  · simp [u, Result.toState_getReg, eG.res, RegFile.get, E.eval, BinOp.eval, mt.s3]

/-! ### Carried remainders -/

shrincs_block rA := symRun {} (ucut 74 5) (PU 74) 5
shrincs_block carryRowCall := symRun {} (ucut 79 1) (PU 79) 1
shrincs_block carryRowNext := symRun {} (ucut 80 3) (PU 80) 3

/-- Remainders `0 .. k - 1` are in memory. -/
def Cars (t : MachineState) (sig : Sig) (N k : Nat) : Prop := ∀ c < k,
  t.getMem (BitVec.ofNat 64 (0x10a0 + 16 * c)) = BitVec.ofNat 64 (byt sig (2510 + 13 * c) 8) ∧
  t.getMem (BitVec.ofNat 64 (0x10a0 + 16 * c + 8)) = BitVec.ofNat 64 (byt sig (2510 + 13 * c + 8) 5 + dig N (10 + c) * 2 ^ 40)

structure CarI (s0 : MachineState) (sp : Nat) (sig : Sig) (N k : Nat) (t : MachineState) : Prop extends MidI s0 sp sig N t where
  slots : Slots t sig N 133
  hd : Hd t sig N
  pc : t.pc = PU (if k < 4 then 79 else 83)
  s0 : t.getReg .x8 = BitVec.ofNat 64 (2590 + 13 * k)
  s2 : t.getReg .x18 = 0x10e0#64
  s4 : t.getReg .x20 = BitVec.ofNat 64 (0x10a0 + 16 * k)
  s7 : t.getReg .x23 = BitVec.ofNat 64 (0x1a00 + 8 * (10 + k))
  width : t.getReg .x26 = 40#64
  cars : Cars t sig N k

theorem car_start {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} {N : Nat} (s : MachineState)
    (h : ChainI s0 sp sig N 133 s) : ∃ t, Go 5 s t ∧ CarI s0 sp sig N 0 t := by
  have g := go_sym rA 5 (by decide) (by decide) s h.pc (by simp [Result.obligs, rA.res, Oblig.all])
  have k1 : RegsPreserved [.x8, .x18, .x20, .x23, .x26] s (rA.res.toState s) := SymState.regsPreserved (by decide) s _
  refine ⟨_, g, ⟨h.fr.next hsp k1 (by decide) (rs := []) (fun a _ => rfl) (by simp), h.s3, h.digs⟩, h.slots, ⟨h.hd.r0, h.hd.r1, h.hd.ctr⟩, rfl, ?_, ?_, ?_, ?_, rfl,
    fun c hc => absurd hc (by omega)⟩
  · simp only [Result.toState_getReg, rA.res, RegFile.get, E.eval, BinOp.eval, h.fr.gp]; rfl
  · simp only [Result.toState_getReg, rA.res, RegFile.get, E.eval, BinOp.eval, h.fr.gp]; rfl
  · simp only [Result.toState_getReg, rA.res, RegFile.get, E.eval, BinOp.eval, h.fr.gp]; rfl
  · simp only [Result.toState_getReg, rA.res, RegFile.get, E.eval, BinOp.eval, h.s3]; rfl

/-- One complete carried-row iteration, including the loop back edge. -/
theorem rowRecipeCarry_run (s : MachineState) (pc : s.pc = 0x123c#64)
    (sig : Sig) (raw : readBuffer s 80 S_BYTES = sig) (p : Nat)
    (fit : 80 ≤ p ∧ p + 13 ≤ 2837) (cursor : s.getReg .x8 = BitVec.ofNat 64 p)
    (shift : s.getReg .x26 = 40#64) (readOk : accessValid (s.getReg .x23) 8 = true)
    (lowOk : accessValid (s.getReg .x20) 8 = true) (highOk : accessValid (s.getReg .x20 + 8#64) 8 = true)
    (disjoint : 2856 ≤ (s.getReg .x20).toNat) (separate : s.getReg .x23 ≠ s.getReg .x20) :
    ∃ t, Go 100 s t ∧
      t.pc = (if (s.getReg .x20 + 16#64).ult (s.getReg .x18) then 0x123c#64 else 0x124c#64) ∧
      t.getReg .x8 = BitVec.ofNat 64 (p + 13) ∧ t.getReg .x20 = s.getReg .x20 + 16#64 ∧
      t.getReg .x23 = s.getReg .x23 + 8#64 ∧ t.getReg .x26 = 40#64 ∧
      RegsPreserved ([.x20, .x23, .x25] ++ recipeClob) s t ∧
      ∀ a, t.getMem a =
        if a = s.getReg .x20 + 8#64 then
          BitVec.ofNat 64 (byt sig (p + 8 - 80) 5) ||| (s.getMem (s.getReg .x23) <<< 40)
        else if a = s.getReg .x20 then BitVec.ofNat 64 (byt sig (p - 80) 8)
        else s.getMem a := by
  let j := carryRowCall.res.toState s
  have call := go_sym carryRowCall 1 (by decide) (by decide) s pc trivial
  have x20 : j.getReg .x20 = s.getReg .x20 := rfl
  have x23 : j.getReg .x23 = s.getReg .x23 := rfl
  obtain ⟨u, ⟨k, c, hk, hc, row⟩, upc, ucur, kept, _, _, rowMem⟩ :=
    rowRecipe_run j rfl sig raw p 40 (by omega) (by decide) cursor shift
      (by rw [x23]; exact readOk) (by rw [x20]; exact lowOk)
      (by rw [x20]; exact highOk) (by rw [x20]; exact disjoint)
      (by rw [x23, x20]; exact separate)
  have nextPC : u.pc = 0x1240#64 := by
    rw [upc]
    simp [j, Result.toState_getReg, carryRowCall.res, RegFile.get, E.eval]
  let t := carryRowNext.res.toState u
  have back := go_sym carryRowNext 3 (by decide) (by decide) u nextPC trivial
  have tkeep : RegsPreserved [.x20, .x23] u t := SymState.regsPreserved rfl u _
  have keep18 : u.getReg .x18 = s.getReg .x18 := kept _ (by decide)
  have keep20 : u.getReg .x20 = s.getReg .x20 := (kept _ (by decide)).trans x20
  have keep23 : u.getReg .x23 = s.getReg .x23 := (kept _ (by decide)).trans x23
  have callKeep : RegsPreserved [.x25] s j := SymState.regsPreserved rfl s _
  have firstKeep := callKeep.trans kept (c := .x25 :: recipeClob) (by decide) (by decide)
  have keep := firstKeep.trans tkeep (c := [.x20, .x23, .x25] ++ recipeClob) (by decide) (by decide)
  refine ⟨t, ((call.trans (show Go 96 j u from ⟨k, c, hk, hc, row⟩)).trans back).mono (by decide),
    ?_, (tkeep _ (by decide)).trans ucur, ?_, ?_, (tkeep _ (by decide)).trans ((kept _ (by decide)).trans shift), keep, ?_⟩
  · change (if (u.getReg .x20 + 16#64).ult (u.getReg .x18) then 0x123c#64 else 0x124c#64) = _
    rw [keep20, keep18]
  · change u.getReg .x20 + 16#64 = _
    rw [keep20]
  · change u.getReg .x23 + 8#64 = _
    rw [keep23]
  · intro a
    change u.getMem a = _
    rw [rowMem, x20, x23]
    rfl


theorem car_step {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} {N k : Nat} (hk : k < 4) (s : MachineState)
    (h : CarI s0 sp sig N k s) : ∃ t, Go 100 s t ∧ CarI s0 sp sig N (k + 1) t := by
  have hpc := h.pc
  rw [if_pos hk] at hpc
  have validRead : accessValid (s.getReg .x23) 8 = true := by
    rw [h.s7]; exact valid8 (by omega) (by omega)
  have validLow : accessValid (s.getReg .x20) 8 = true := by
    rw [h.s4]; exact valid8 (by omega) (by omega)
  have validHigh : accessValid (s.getReg .x20 + 8#64) 8 = true := by
    rw [h.s4, show (8#64 : Word) = BitVec.ofNat 64 8 by rfl, bv_ofNat_add]
    exact valid8 (by omega) (by omega)
  obtain ⟨t, g, pc, cursor, dest, spill, width, kept, stores⟩ := rowRecipeCarry_run s hpc sig h.fr.raw (2590 + 13 * k)
    (by omega) h.s0 h.width validRead validLow validHigh
    (by rw [h.s4, bv_ofNat_toNat_of_lt (by omega)]; omega)
    (by rw [h.s4, h.s7]; intro e; have he := (onat_inj (by omega) (by omega)).mp e; omega)
  have hm : ∀ x, t.getMem x = if x = BitVec.ofNat 64 (0x10a0 + 16 * k + 8) then
      BitVec.ofNat 64 (byt sig (2510 + 13 * k + 8) 5 + dig N (10 + k) * 2 ^ 40) else
      if x = BitVec.ofNat 64 (0x10a0 + 16 * k) then BitVec.ofNat 64 (byt sig (2510 + 13 * k) 8) else s.getMem x := by
    intro x
    rw [stores, h.s4, h.s7, h.digs _ (by omega), show (8#64 : Word) = BitVec.ofNat 64 8 by rfl, bv_ofNat_add,
      show 2590 + 13 * k + 8 - 80 = 2510 + 13 * k + 8 by omega, show 2590 + 13 * k - 80 = 2510 + 13 * k by omega,
      or_glue (byt_lt sig _ 5) (by decide)]
  have hf := row_store_frame (by omega) hm
  have mt := h.toMidI.next hsp kept (by decide) hf (by simp only [List.mem_singleton, forall_eq]; omega)
  have hu : (BitVec.ofNat 64 (0x10a0 + 16 * k + 16)).ult 0x10e0#64 = decide (0x10a0 + 16 * k + 16 < 0x10e0) := onat_ult (by omega) (by decide)
  refine ⟨t, g, mt, h.slots.keep le_rfl hf (by simp only [List.mem_singleton, forall_eq]; omega),
    h.hd.keep hf (by simp only [List.mem_singleton, forall_eq]; omega), ?_, ?_, (kept _ (by decide)).trans h.s2, ?_, ?_, width, fun c hc => ?_⟩
  · rw [pc, h.s4, h.s2, show (16#64 : Word) = BitVec.ofNat 64 16 by rfl, bv_ofNat_add, hu]
    by_cases h : k + 1 < 4
    · rw [if_pos h, decide_eq_true (by omega)]; rfl
    · rw [if_neg h, decide_eq_false (by omega)]; rfl
  · rw [cursor]; congr 1
  · rw [dest, h.s4, show (16#64 : Word) = BitVec.ofNat 64 16 by rfl, bv_ofNat_add]; congr 1
  · rw [spill, h.s7, show (8#64 : Word) = BitVec.ofNat 64 8 by rfl, bv_ofNat_add]; congr 1
  · rw [hm, hm]
    by_cases hck : c = k
    · subst hck
      exact ⟨by rw [if_neg (by rw [onat_inj] <;> omega), if_pos rfl], by rw [if_pos rfl]⟩
    · rw [if_neg (by rw [onat_inj] <;> omega), if_neg (by rw [onat_inj] <;> omega), if_neg (by rw [onat_inj] <;> omega), if_neg (by rw [onat_inj] <;> omega)]
      exact h.cars c (by omega)

/-! ### Top remainder and fallthrough to the verifier -/

shrincs_block uA := symRun {} (ucut 83 4) (PU 83) 4

theorem top_run {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} {N : Nat} (s : MachineState)
    (h : CarI s0 sp sig N 4 s) : ∃ t, Go 82 s t ∧ t.pc = VF_PC_vf_start + 4#64 ∧ MidI s0 sp sig N t ∧ Slots t sig N 133 ∧ Hd t sig N ∧ Cars t sig N 4 ∧
      t.getMem (BitVec.ofNat 64 0x1090) = BitVec.ofNat 64 (byt sig 2562 8) ∧ t.getMem (BitVec.ofNat 64 0x1098) = BitVec.ofNat 64 (byt sig 2570 2 + dig N 9 * 2 ^ 16) := by
  let j := uA.res.toState s
  have gj := go_sym uA 4 (by decide) (by decide) s h.pc trivial
  have rj : RegsPreserved [.x20, .x23, .x25, .x26] s j := SymState.regsPreserved rfl s _
  have j20 : j.getReg .x20 = 0x1090#64 := by
    simp [j, Result.toState_getReg, uA.res, RegFile.get, E.eval, BinOp.eval, h.s4]
  have j23 : j.getReg .x23 = 0x1a48#64 := by
    simp [j, Result.toState_getReg, uA.res, RegFile.get, E.eval, BinOp.eval, h.s3]
  obtain ⟨t, g, pc, _, rt, _, _, stores⟩ := rowRecipe_run j rfl sig h.fr.raw 2642 16 (by decide) (by decide) h.s0 rfl
    (by rw [j23]; decide) (by rw [j20]; decide) (by rw [j20]; decide) (by rw [j20]; decide) (by rw [j20, j23]; decide)
  have dig9 : j.getMem 0x1a48#64 = BitVec.ofNat 64 (dig N 9) := h.digs 9 (by decide)
  have hm : ∀ a, t.getMem a = if a = 0x1098#64 then BitVec.ofNat 64 (byt sig 2570 2 + dig N 9 * 2 ^ 16)
      else if a = 0x1090#64 then BitVec.ofNat 64 (byt sig 2562 8) else s.getMem a := by
    intro a; rw [stores, j20, j23, dig9]
    exact congrArg (fun w => if a = 0x1098#64 then w else _) (or_glue (byt_lt sig _ 2) (by decide))
  have hf := row_store_frame (p := 0x1090) (by decide) hm
  have kept := rj.trans rt (c := [.x20, .x23, .x25, .x26] ++ recipeClob) (by decide) (by decide)
  have mt := h.toMidI.next hsp kept (by decide) hf (by simp)
  refine ⟨t, (gj.trans g).mono (by decide), ?_, mt, h.slots.keep le_rfl hf (by simp), h.hd.keep hf (by simp), fun c hc => ?_, ?_, ?_⟩
  · rw [pc]; simp [j, Result.toState_getReg, uA.res, RegFile.get, E.eval, VF_PC_vf_start]
  · rw [hm, hm, if_neg (by rw [onat_inj] <;> omega), if_neg (by rw [onat_inj] <;> omega),
      if_neg (by rw [onat_inj] <;> omega), if_neg (by rw [onat_inj] <;> omega)]
    exact h.cars c hc
  · rw [hm, if_neg (by decide), if_pos rfl]
  · rw [hm, if_pos rfl]

/-! ### Test and epilogue -/

shrincs_block zA := symRun {} (ucut 36 2) (PU 36) 29

/-- The test reads limb 0, which is 0 exactly when the number is below the product of the radices. -/
theorem test_run {s0 : MachineState} {sp : Nat} (hsp : 0x200000 ≤ sp ∧ sp < 2 ^ 64) {sig : Sig} (s : MachineState) (h : TriI s0 sp sig (smallN sig) 56 s) :
    ∃ t, Go 2 s t ∧ t.pc = (if smallN sig < smallRad.prod then PU 38 else 0xffc#64) ∧ MidI s0 sp sig (smallN sig) t := by
  have g := go_sym zA 2 (by decide) (by decide) s h.pc (by
    simp only [Result.obligs, zA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h.s3, and_true]; decide)
  have k1 : RegsPreserved [.x6] s (zA.res.toState s) := SymState.regsPreserved (by decide) s _
  have hl : s.getMem 0x1800#64 = BitVec.ofNat 64 (smallN sig / preRad 185 % 2 ^ 32) := by simpa using h.limbs.2 0 (by decide)
  refine ⟨_, g, ?_, h.fr.next hsp k1 (by decide) (rs := []) (fun a _ => rfl) (by simp), (k1 _ (by decide)).trans h.s3, h.digs⟩
  simp only [Result.toState_pc, zA.res, E.eval, BinOp.eval, CmpOp.eval, h.s3,
    show (0x1a00#64 : Word) + 18446744073709551104#64 = 0x1800#64 from rfl, hl]
  have hz : (BitVec.ofNat 64 (smallN sig / preRad 185 % 2 ^ 32) = 0#64) ↔ smallN sig < smallRad.prod := by
    rw [← reject_iff (smallN_lt sig)]
    exact onat_inj (lt_trans (Nat.mod_lt _ (by decide)) (by decide)) (by decide)
  by_cases hc : smallN sig < smallRad.prod
  · rw [if_pos hc, hz.2 hc]; rfl
  · rw [if_neg hc, if_pos (by simpa [bne_iff_ne] using fun e => hc (hz.1 e))]; try rfl

/-- The decoder frame is valid at the main-program fallthrough. -/
theorem unpack_frame {s : MachineState} (hgp : s.getReg .x3 = 0x1000#64) (htp : s.getReg .x4 = 0x1000000#64)
    {sig : Sig} {t : MachineState} (h : Fr s (s.getReg .x2).toNat sig t) :
    RegsPreserved allClob s t ∧ MemEqOutside [(0x1060, 0x10e0), (0x1800, 0x1fc8), (0x2000, 0x30a0), stk s 80] s t := by
  refine ⟨fun r hr => ?_, fun a ha => ?_⟩
  · have e2 : t.getReg .x2 = s.getReg .x2 := by rw [h.spv, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    cases r <;> first | exact absurd (by decide) hr | exact e2 | exact h.gp.trans hgp.symm | exact h.tp.trans htp.symm | rfl
  · refine h.mem a fun r hr => ?_
    simp only [wrk, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · have h1 := ha (0x1060, 0x10e0) (by simp); dsimp only at h1 ⊢; omega
    · have h1 := ha (0x1060, 0x10e0) (by simp); dsimp only at h1 ⊢; omega
    · exact ha _ (by simp)
    · exact ha _ (by simp)
    · exact ha (stk s 80) (by simp)

end ShrincsGolfCandidate.S2769.Machine.UnpackU
