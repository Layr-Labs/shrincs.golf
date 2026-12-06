import ShrincsGolfCandidate.F139_2846.Machine.SignPackRunEntry

namespace ShrincsGolfCandidate.F139_2846.Machine.SignPackRunTailBytes

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.SignPackRunEntry (limbsBase)

set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

abbrev start : Nat := 2752
abbrev size : Nat := 174
def source (i : Nat) : Word := BitVec.ofNat 64 (0xfff4d0 + i)
def target (i : Nat) : Word := BitVec.ofNat 64 (start + i)
def limbAddress (i : Nat) : Word := BitVec.ofNat 64 (0xfff4d0 + 4 * (i / 4))

shrincs_block init := symRun {} sign_block_288c 0x288c#64 6
shrincs_block addr := symRun {} (sign_block_28a0.take 3) 0x28a0#64 4
shrincs_block shiftByte := symRun {} ((sign_block_28a0.drop 4).take 3) 0x28b0#64 4
shrincs_block advance := symRun {} ((sign_block_28a0.drop 8).take 3) 0x28c0#64 4

structure Cursor (s : MachineState) (i : Nat) : Prop where
  pc : s.pc = 0x28a0#64
  index : s.getReg .x11 = BitVec.ofNat 64 i
  bit : s.getReg .x10 = BitVec.ofNat 64 (8 * i)
  limit : s.getReg .x12 = BitVec.ofNat 64 size
  limbs : s.getReg .x13 = limbsBase

private theorem word_address (s : MachineState) (i : Nat) (hc : Cursor s i) (hi : i < size) :
    (addr.res.toState s).getReg .x14 = limbAddress i := by
  change s.getReg .x13 + ((wordResult .srl ((s.getReg .x11).truncate 32) 2#32).signExtend 64 <<< 2) = _
  rw [hc.limbs, hc.index]
  have h : (wordResult .srl ((BitVec.ofNat 64 i).truncate 32) 2#32).signExtend 64 =
      BitVec.ofNat 64 (i / 4) := by
    interval_cases i <;> rfl
  rw [h]
  have hh : BitVec.ofNat 64 (i / 4) <<< 2 = BitVec.ofNat 64 (4 * (i / 4)) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega
  rw [hh, show limbsBase = BitVec.ofNat 64 0xfff4d0 from rfl, bv_ofNat_add]
  rfl

private theorem limb_byte (s : MachineState) (i : Nat) (hi : i < size) :
    ((wordResult .srl (s.getWord32 (limbAddress i))
      ((BitVec.ofNat 64 (8 * i) &&& 24#64).truncate 32)).signExtend 64).truncate 8 =
      s.getByte (source i) := by
  change i < 174 at hi
  have hw : alignToDword (limbAddress i) = alignToDword (source i) := by
    apply BitVec.eq_of_toNat_eq
    simp only [limbAddress, source, alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega : 0xfff4d0 + i < 2 ^ 64),
      bv_ofNat_toNat_of_lt (by omega : 0xfff4d0 + 4 * (i / 4) < 2 ^ 64)]
    omega
  unfold MachineState.getWord32 MachineState.getByte
  rw [hw]
  generalize s.getMem (alignToDword (source i)) = w
  have h₁ : byteOffset (limbAddress i) / 4 = i % 8 / 4 := by
    rw [byteOffset_eq]
    unfold limbAddress
    rw [bv_ofNat_toNat_of_lt (by omega)]
    omega
  have h₂ : byteOffset (source i) = i % 8 := by
    rw [byteOffset_eq]
    unfold source
    rw [bv_ofNat_toNat_of_lt (by omega)]
    omega
  have h₃ : (BitVec.ofNat 64 (8 * i) &&& 24#64).truncate 32 = BitVec.ofNat 32 (8 * (i % 4)) := by
    interval_cases i <;> rfl
  rw [h₁, h₂, h₃]
  have hmod : i % 8 < 8 := Nat.mod_lt _ (by decide)
  have he : i % 4 = i % 8 % 4 := by omega
  rw [he]
  generalize i % 8 = j at hmod ⊢
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  have hsmall : b < 32 := by omega
  have hb' : b < 64 := by omega
  have hshift : 8 * (j % 4) % 32 = 8 * (j % 4) := Nat.mod_eq_of_lt (by omega)
  have hbound : b + 8 * (j % 4) < 32 := by omega
  have hbound' : 8 * (j % 4) + b < 32 := by omega
  have haddr : b + (8 * (j % 4) + j / 4 * 32) = b + j * 8 := by omega
  rw [extractByte_getLsbD]
  simp only [wordResult, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, hb,
    decide_true, Bool.true_and]
  rw [BitVec.getLsbD_signExtend]
  simp only [hb', hsmall, ↓reduceIte, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 32 ∣ 2 ^ 32),
    hshift, BitVec.getLsbD_ushiftRight, extractWord32, BitVec.truncate_eq_setWidth,
    BitVec.getLsbD_setWidth, hbound, hbound', decide_true, Bool.true_and]
  congr 1
  omega

abbrev clobbers : List Reg := [.x10, .x11, .x12, .x13, .x14, .x15]

private theorem writeStep (s : MachineState) (i : Nat) (hc : Cursor s i) (hi : i < size) :
    ∃ t, Steps signImage s 11 11 t ∧
      (if i + 1 = size then t.pc = 0x28cc#64 else Cursor t (i + 1)) ∧
      (∀ a, t.getMem a = (s.setByte (target i) (s.getByte (source i))).getMem a) ∧
      RegsPreserved clobbers s t := by
  change i < 174 at hi
  let u := addr.res.toState s
  have hu : u.getReg .x14 = limbAddress i := word_address s i hc hi
  have h₁ : Steps signImage s 3 3 u := symRun_sound addr
    (CodeAt.sub codeAt_sign_block_28a0 0 3 (by decide)) s hc.pc trivial
  have hvalid : accessValid (u.getReg .x14) 4 = true := by
    rw [hu]
    apply accessValid_of_nat <;>
      simp only [limbAddress, bv_ofNat_toNat_of_lt (by omega : 0xfff4d0 + 4 * (i / 4) < 2 ^ 64),
        MEMORY_BYTES] <;> omega
  let v := (u.setReg .x14 ((s.getWord32 (limbAddress i)).signExtend 64)).setPC 0x28b0#64
  have h₂ : Steps signImage u 1 1 v := by
    have huPc : u.pc = 0x28ac#64 := rfl
    have hfetch : fetch signImage u = some (.base (.LW .x14 .x14 0#12)) := by
      exact (CodeAt.fetch_at codeAt_sign_block_28a0 3 0x00072703#32 (by decide) u huPc).trans rfl
    refine Steps.step hfetch ?_ (Steps.refl _)
    have huv : accessValid (limbAddress i) 4 = true := hu ▸ hvalid
    have hm : u.getWord32 (limbAddress i) = s.getWord32 (limbAddress i) := rfl
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, signExtend12,
      hu, huPc, huv, hm, v]
  let w := shiftByte.res.toState v
  have h₃ : Steps signImage v 3 3 w := symRun_sound shiftByte
    (CodeAt.sub codeAt_sign_block_28a0 4 3 (by decide)) v rfl trivial
  have hdst : w.getReg .x15 + signExtend12 0x2c1#12 = target i := by
    change s.getReg .x11 + 2047#64 + 705#64 = _
    rw [hc.index, bv_ofNat_add, bv_ofNat_add]
    unfold target start
    congr 1
    omega
  have hbyte : (w.getReg .x14).truncate 8 = s.getByte (source i) := by
    change ((wordResult .srl (((s.getWord32 (limbAddress i)).signExtend 64).truncate 32)
      ((s.getReg .x10 &&& 24#64).truncate 32)).signExtend 64).truncate 8 = _
    rw [hc.bit, show ∀ x : BitVec 32, (x.signExtend 64).truncate 32 = x from by
      intro x
      apply BitVec.eq_of_getLsbD_eq
      intro b hb
      simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, hb, decide_true, Bool.true_and]
      rw [BitVec.getLsbD_signExtend]
      simp [hb, show b < 64 by omega]]
    exact limb_byte s i hi
  let x := (w.setByte (target i) (s.getByte (source i))).setPC 0x28c0#64
  have h₄ : Steps signImage w 1 1 x := by
    have hwPc : w.pc = 0x28bc#64 := rfl
    have hfetch : fetch signImage w = some (.base (.SB .x15 .x14 0x2c1#12)) := by
      exact (CodeAt.fetch_at codeAt_sign_block_28a0 7 0x2ce780a3#32 (by decide) w hwPc).trans rfl
    have hwValid : accessValid (w.getReg .x15 + signExtend12 0x2c1#12) 1 = true := by
      rw [hdst]
      apply accessValid_of_nat <;>
        simp only [target, start, bv_ofNat_toNat_of_lt (by omega : 2752 + i < 2 ^ 64),
          MEMORY_BYTES] <;> omega
    have hwStep := Steps.of_sb hfetch hwValid
    rw [hdst, hbyte] at hwStep
    exact hwStep
  let t := advance.res.toState x
  have h₅ : Steps signImage x 3 3 t := symRun_sound advance
    (CodeAt.sub codeAt_sign_block_28a0 8 3 (by decide)) x rfl trivial
  have hbits : t.getReg .x10 = BitVec.ofNat 64 (8 * (i + 1)) := by
    change s.getReg .x10 + 8#64 = _
    rw [hc.bit, bv_ofNat_add, Nat.mul_succ]
  have hidx : t.getReg .x11 = BitVec.ofNat 64 (i + 1) := by
    change s.getReg .x11 + 1#64 = _
    rw [hc.index, bv_ofNat_add]
  have hpc : t.pc = (if i + 1 = size then 0x28cc#64 else 0x28a0#64) := by
    change (if t.getReg .x11 != s.getReg .x12 then 0x28a0#64 else 0x28cc#64) = _
    rw [hidx, hc.limit]
    have he : BitVec.ofNat 64 (i + 1) = BitVec.ofNat 64 size ↔ i + 1 = size := by
      constructor
      · intro h
        have hn := congrArg BitVec.toNat h
        rwa [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by decide)] at hn
      · intro h; rw [h]
    by_cases h : i + 1 = size <;> simp [h, he]
  refine ⟨t, h₁.trans (h₂.trans (h₃.trans (h₄.trans h₅))), ?_, fun _ => rfl, ?_⟩
  · by_cases h : i + 1 = size
    · rw [if_pos h]
      simpa [h] using hpc
    · rw [if_neg h]
      exact ⟨by simpa [h] using hpc, hidx, hbits, hc.limit, hc.limbs⟩
  · intro r hr
    cases r <;> simp [clobbers] at hr
    all_goals rfl

private theorem targets_distinct {i j : Nat} (hi : i < size) (hj : j < size) (hne : j ≠ i) :
    target j ≠ target i := by
  change i < 174 at hi
  change j < 174 at hj
  intro h
  have hn := congrArg BitVec.toNat h
  change (BitVec.ofNat 64 (2752 + j)).toNat = (BitVec.ofNat 64 (2752 + i)).toNat at hn
  rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at hn
  omega

private theorem buffers_disjoint {i j : Nat} (hi : i < size) (hj : j < size) :
    source j ≠ target i := by
  change i < 174 at hi
  change j < 174 at hj
  intro h
  have hn := congrArg BitVec.toNat h
  change (BitVec.ofNat 64 (0xfff4d0 + j)).toNat = (BitVec.ofNat 64 (2752 + i)).toNat at hn
  rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at hn
  omega

private theorem copyLoop (s : MachineState) (i remaining : Nat)
    (hi : i + remaining = size)
    (hc : if remaining = 0 then s.pc = 0x28cc#64 else Cursor s i) :
    ∃ t, Steps signImage s (11 * remaining) (11 * remaining) t ∧ t.pc = 0x28cc#64 ∧
      (∀ j, i ≤ j → j < size → t.getByte (target j) = s.getByte (source j)) ∧
      (∀ a, (∀ j, i ≤ j → j < size → a ≠ target j) → t.getByte a = s.getByte a) ∧
      RegsPreserved clobbers s t := by
  induction remaining generalizing i s with
  | zero =>
    simp only [Nat.add_zero] at hi
    exact ⟨s, Steps.refl s, hc, fun j h₁ h₂ => by omega, fun _ _ => rfl, RegsPreserved.refl _ s⟩
  | succ rem ih =>
    have hlt : i < size := by omega
    obtain ⟨u, hstep, hnext, hmem, hregs⟩ := writeStep s i (by simpa using hc) hlt
    have hu : if rem = 0 then u.pc = 0x28cc#64 else Cursor u (i + 1) := by
      have he : i + 1 = size ↔ rem = 0 := by omega
      simpa only [he] using hnext
    obtain ⟨t, hrest, hp, hcopied, hframe, hregs'⟩ := ih u (i + 1) (by omega) hu
    have hb (a : Word) :
        u.getByte a = (s.setByte (target i) (s.getByte (source i))).getByte a := by
      simp only [MachineState.getByte, hmem]
    refine ⟨t, (hstep.trans hrest).of_eq (by omega) (by omega), hp, ?_, ?_,
      hregs.trans hregs' (fun _ h => h) (fun _ h => h)⟩
    · intro j hj hjs
      by_cases he : j = i
      · subst j
        rw [hframe (target i) (fun k hk hs =>
          targets_distinct hs hjs (by omega)), hb, getByte_setByte_eq]
      · rw [hcopied j (by omega) hjs, hb, getByte_setByte_ne _ _ _ _ (buffers_disjoint hlt hjs)]
    · intro a ha
      rw [hframe a (fun j hj => ha j (by omega)), hb,
        getByte_setByte_ne _ _ _ _ (ha i le_rfl hlt)]

/-- Copy the low 174 little-endian bytes of the in-memory tail to wire offsets
2672 through 2845. The frame is byte-precise at both ends of this interval. -/
theorem emit_framed (s : MachineState) (hp : s.pc = 0x288c#64) (hsp : s.getReg .x2 = limbsBase) :
    ∃ t, Steps signImage s 1919 1919 t ∧ t.pc = 0x28cc#64 ∧
      (∀ i < size, t.getByte (target i) = s.getByte (source i)) ∧
      (∀ a, (∀ i < size, a ≠ target i) → t.getByte a = s.getByte a) ∧
      RegsPreserved clobbers s t := by
  let u := init.res.toState s
  have hs : Steps signImage s 5 5 u := symRun_sound init codeAt_sign_block_288c s hp trivial
  have hu : Cursor u 0 := ⟨rfl, rfl, rfl, rfl, hsp⟩
  obtain ⟨t, ht, hpc, hbytes, hf, hr⟩ := copyLoop u 0 size (by decide)
    (by simpa [size] using hu)
  exact ⟨t, hs.trans ht, hpc, fun i h => hbytes i (Nat.zero_le i) h,
    fun a ha => hf a (fun i _ h => ha i h),
    (Base.SymState.regsPreserved (st := init.res.st) (clob := clobbers) rfl s _).trans
      hr (fun _ h => h) (fun _ h => h)⟩

theorem emit (s : MachineState) (hp : s.pc = 0x288c#64) (hsp : s.getReg .x2 = limbsBase) :
    ∃ t, Steps signImage s 1919 1919 t ∧ t.pc = 0x28cc#64 ∧
      (∀ i < size, t.getByte (target i) = s.getByte (source i)) ∧
      (∀ a, (∀ i < size, a ≠ target i) → t.getByte a = s.getByte a) := by
  obtain ⟨t, hs, hpc, hbytes, hframe, _⟩ := emit_framed s hp hsp
  exact ⟨t, hs, hpc, hbytes, hframe⟩

end ShrincsGolfCandidate.F139_2846.Machine.SignPackRunTailBytes
