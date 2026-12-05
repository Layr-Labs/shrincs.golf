import ShrincsGolfCandidate.V3.UnpackBlocks
import ShrincsGolfCandidate.V3.UnpackSpec

/-!
# R2a wire unpack: refinement

From the loaded verifier state (`pc = 0x1000`) the R2a verifier reaches B1's H_MSG request at `0x1004` with every V3
slot, counter and chain-top mask decoded from the wire (`unpack_accept`) when the wire is `canonical`, and reaches
B1's reject halt `0x1d38` otherwise (`unpack_reject`). Each kernel-checked block of `UnpackBlocks` is matched against
the generic terms of `UnpackSpec` by a `decide +kernel` check; the `E.eval` lemmas of `UnpackSpec` then give values.
-/

namespace ShrincsGolfCandidate.V3.VerifyUnpack

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Rv RvCommon UnpackBlocks UnpackSpec

set_option maxRecDepth 100000
set_option maxHeartbeats 100000000

/-! ### Chunk contents -/

def fieldsA : List Field := fields.take 42
def fieldsB : List Field := (fields.drop 42).take 55
def fieldsW0 : List Field := (fields.drop 97).take 20
def fieldsW1 : List Field := (fields.drop 117).take 22
def fieldsW2 : List Field := (fields.drop 139).take 20
def fieldsW3 : List Field := fields.drop 159

theorem fields_split : fields = fieldsA ++ (fieldsB ++ (fieldsW0 ++ (fieldsW1 ++ (fieldsW2 ++ fieldsW3)))) := by
  rfl

def lookupIs (m : SymMem) (a : Word) (t : E) : Bool :=
  match memLookup m a with
  | some e => E.beq e t
  | none => false

def fieldOK (m : SymMem) (f : Field) : Bool := lookupIs m f.loAddr f.loT && lookupIs m f.hiAddr f.hiT

def untouched (m : SymMem) (fs : List Field) : Bool :=
  fs.all fun f => (memLookup m f.loAddr).isNone && (memLookup m f.hiAddr).isNone

def regIs (r : Result) (x : Reg) (t : E) : Bool := E.beq (r.st.regs.get x) t

/-- Addresses the unpack may write: slots, counters + masks, the wire copy. -/
def inUnpackRange (a : Word) : Bool :=
  (0x80 ≤ a.toNat && a.toNat < 0xbe0) || (0x23e0 ≤ a.toNat && a.toNat < 0x2430) ||
    (0x4000 ≤ a.toNat && a.toNat < 0x4b70)

def rangeOK (m : SymMem) : Bool := allLit m && m.all fun p => inUnpackRange p.1.off

/-- No later chunk touches the wire copy. -/
def keepsCopy (m : SymMem) : Bool := (List.range 367).all fun q => (memLookup m (copyAddr q)).isNone

/-- Counter words: the FTS field (17 salt bits) and the four hypertree counters (23, 23, 23, 22 bits). -/
def ctrT : List (Word × Nat × Nat) :=
  [(0x2400, 23252, 17), (0x23e0, 23269, 23), (0x23e8, 23292, 23), (0x23f0, 23315, 23), (0x23f8, 23338, 22)]

def ctrsUntouched (m : SymMem) : Bool := ctrT.all fun p => (memLookup m p.1).isNone

/-! ### Kernel checks of the blocks against the generic terms -/

theorem entry_mem : uEntry.res.st.mem = [] := by decide +kernel
theorem entry_pc : E.beq uEntry.res.pc (.c 0x1fb8) = true := by decide +kernel

theorem copy_lit : allLit uCopy.res.st.mem = true := by decide +kernel
theorem copy_range : rangeOK uCopy.res.st.mem = true := by decide +kernel
theorem copy_pc : E.beq uCopy.res.pc (.c 0x1fe0) = true := by decide +kernel
theorem copy_top : (memLookup uCopy.res.st.mem (copyAddr 366)).isNone = true := by decide +kernel
theorem copy_words : ((List.range 366).all fun q =>
    lookupIs uCopy.res.st.mem (copyAddr q) (.ld (.c (BitVec.ofNat 64 (0x80 + 8 * q))))) = true := by
  decide +kernel

theorem checks_lit : allLit uChecks.res.st.mem = true := by decide +kernel
theorem checks_range : rangeOK uChecks.res.st.mem = true := by decide +kernel
theorem checks_keep : keepsCopy uChecks.res.st.mem = true := by decide +kernel
theorem checks_pc : E.beq uChecks.res.pc (.c 0x2078) = true := by decide +kernel
theorem checks_flag : regIs uChecks.res .x25 flagT = true := by decide +kernel
theorem checks_ctrs : (ctrT.all fun p => lookupIs uChecks.res.st.mem p.1 (readT p.2.1 p.2.2)) = true := by
  decide +kernel

theorem flag_mem : uFlag.res.st.mem = [] := by decide +kernel
theorem flag_pc : E.beq uFlag.res.pc (.ite .ne (.reg .x25) (.c 0) (.c 0x1d38) (.c 0x207c)) = true := by
  decide +kernel

theorem runsA_lit : allLit uRunsA.res.st.mem = true := by decide +kernel
theorem runsA_range : rangeOK uRunsA.res.st.mem = true := by decide +kernel
theorem runsA_keep : keepsCopy uRunsA.res.st.mem = true := by decide +kernel
theorem runsA_pc : E.beq uRunsA.res.pc (.c 0x2134) = true := by decide +kernel
theorem runsA_fields : fieldsA.all (fieldOK uRunsA.res.st.mem) = true := by decide +kernel
theorem runsA_ctrs : ctrsUntouched uRunsA.res.st.mem = true := by decide +kernel

theorem runsB_lit : allLit uRunsB.res.st.mem = true := by decide +kernel
theorem runsB_range : rangeOK uRunsB.res.st.mem = true := by decide +kernel
theorem runsB_keep : keepsCopy uRunsB.res.st.mem = true := by decide +kernel
theorem runsB_pc : E.beq uRunsB.res.pc (.c 0x2150) = true := by decide +kernel
theorem runsB_fields : fieldsB.all (fieldOK uRunsB.res.st.mem) = true := by decide +kernel
theorem runsB_mask : lookupIs uRunsB.res.st.mem 0x2408 (maskT fieldsB (.c 0)) = true := by decide +kernel

theorem runsC_lit : allLit uRunsC.res.st.mem = true := by decide +kernel
theorem runsC_range : rangeOK uRunsC.res.st.mem = true := by decide +kernel
theorem runsC_keep : keepsCopy uRunsC.res.st.mem = true := by decide +kernel
theorem runsC_pc : E.beq uRunsC.res.pc (.c 0x2170) = true := by decide +kernel
theorem runsC_fields : ((fieldsW0 ++ fieldsW1).all (fieldOK uRunsC.res.st.mem)) = true := by decide +kernel

theorem runsD_lit : allLit uRunsD.res.st.mem = true := by decide +kernel
theorem runsD_range : rangeOK uRunsD.res.st.mem = true := by decide +kernel
theorem runsD_keep : keepsCopy uRunsD.res.st.mem = true := by decide +kernel
theorem runsD_pc : E.beq uRunsD.res.pc (.c 0x1e08) = true := by decide +kernel
theorem runsD_fields : ((fieldsW2 ++ fieldsW3).all (fieldOK uRunsD.res.st.mem)) = true := by decide +kernel

theorem uEntry_x1 : regIs uEntry.res .x1 (.c 0x1e08) = true := by decide +kernel
theorem uEntry_x3 : regIs uEntry.res .x12 (.c 0x2200) = true := by decide +kernel
theorem uEntry_x31 : regIs uEntry.res .x10 (.c 0x2000) = true := by decide +kernel
theorem uCopy_x9 : regIs uCopy.res .x9 (.c 0x4000) = true := by decide +kernel
theorem uCopy_x1 : regIs uCopy.res .x1 (.reg .x1) = true := by decide +kernel
theorem uCopy_x3 : regIs uCopy.res .x12 (.reg .x12) = true := by decide +kernel
theorem uCopy_x31 : regIs uCopy.res .x10 (.reg .x10) = true := by decide +kernel
theorem uChecks_x9 : regIs uChecks.res .x9 (.c 0x4000) = true := by decide +kernel
theorem uChecks_x1 : regIs uChecks.res .x1 (.reg .x1) = true := by decide +kernel
theorem uChecks_x3 : regIs uChecks.res .x12 (.reg .x12) = true := by decide +kernel
theorem uChecks_x31 : regIs uChecks.res .x10 (.reg .x10) = true := by decide +kernel
theorem uFlag_x9 : regIs uFlag.res .x9 (.reg .x9) = true := by decide +kernel
theorem uFlag_x1 : regIs uFlag.res .x1 (.reg .x1) = true := by decide +kernel
theorem uFlag_x3 : regIs uFlag.res .x12 (.reg .x12) = true := by decide +kernel
theorem uFlag_x31 : regIs uFlag.res .x10 (.reg .x10) = true := by decide +kernel
theorem uRunsA_x9 : regIs uRunsA.res .x9 (.c 0x4000) = true := by decide +kernel
theorem uRunsA_x20 : regIs uRunsA.res .x20 (.c 0) = true := by decide +kernel
theorem uRunsA_x8 : regIs uRunsA.res .x8 (.c 5189) = true := by decide +kernel
theorem uRunsA_x21 : regIs uRunsA.res .x21 (.c 22892) = true := by decide +kernel
theorem uRunsA_x12 : regIs uRunsA.res .x3 (.c 63) = true := by decide +kernel
theorem uRunsA_x26 : regIs uRunsA.res .x26 (.c 6103515625) = true := by decide +kernel
theorem uRunsA_x27 : regIs uRunsA.res .x27 (.c 13) = true := by decide +kernel
theorem uRunsA_x1 : regIs uRunsA.res .x1 (.reg .x1) = true := by decide +kernel
theorem uRunsA_x3 : regIs uRunsA.res .x12 (.reg .x12) = true := by decide +kernel
theorem uRunsA_x31 : regIs uRunsA.res .x10 (.reg .x10) = true := by decide +kernel
theorem uRunsB_x9 : regIs uRunsB.res .x9 (.c 0x4000) = true := by decide +kernel
theorem uRunsB_x20 : regIs uRunsB.res .x20 (.c 0) = true := by decide +kernel
theorem uRunsB_x8 : regIs uRunsB.res .x8 (.c 12119) = true := by decide +kernel
theorem uRunsB_x21 : regIs uRunsB.res .x21 (.c 23018) = true := by decide +kernel
theorem uRunsB_x12 : regIs uRunsB.res .x3 (.c 63) = true := by decide +kernel
theorem uRunsB_x26 : regIs uRunsB.res .x26 (.c 30517578125) = true := by decide +kernel
theorem uRunsB_x27 : regIs uRunsB.res .x27 (.c 12) = true := by decide +kernel
theorem uRunsB_x23 : regIs uRunsB.res .x23 (.c 0x2408) = true := by decide +kernel
theorem uRunsB_x19 : regIs uRunsB.res .x19 (.c 62) = true := by decide +kernel
theorem uRunsB_x22 : regIs uRunsB.res .x22 (.c 2) = true := by decide +kernel
theorem uRunsB_x1 : regIs uRunsB.res .x1 (.reg .x1) = true := by decide +kernel
theorem uRunsB_x3 : regIs uRunsB.res .x12 (.reg .x12) = true := by decide +kernel
theorem uRunsB_x31 : regIs uRunsB.res .x10 (.reg .x10) = true := by decide +kernel
theorem uRunsC_x9 : regIs uRunsC.res .x9 (.c 0x4000) = true := by decide +kernel
theorem uRunsC_x20 : regIs uRunsC.res .x20 (.c 0) = true := by decide +kernel
theorem uRunsC_x8 : regIs uRunsC.res .x8 (.c 17411) = true := by decide +kernel
theorem uRunsC_x21 : regIs uRunsC.res .x21 (.c 23144) = true := by decide +kernel
theorem uRunsC_x12 : regIs uRunsC.res .x3 (.c 63) = true := by decide +kernel
theorem uRunsC_x26 : regIs uRunsC.res .x26 (.c 125) = true := by decide +kernel
theorem uRunsC_x27 : regIs uRunsC.res .x27 (.c 24) = true := by decide +kernel
theorem uRunsC_x23 : regIs uRunsC.res .x23 (.c 0x2418) = true := by decide +kernel
theorem uRunsC_x19 : regIs uRunsC.res .x19 (.c 62) = true := by decide +kernel
theorem uRunsC_x22 : regIs uRunsC.res .x22 (.c 2) = true := by decide +kernel
theorem uRunsC_x1 : regIs uRunsC.res .x1 (.reg .x1) = true := by decide +kernel
theorem uRunsC_x3 : regIs uRunsC.res .x12 (.reg .x12) = true := by decide +kernel
theorem uRunsC_x31 : regIs uRunsC.res .x10 (.reg .x10) = true := by decide +kernel
theorem uRunsD_x3 : regIs uRunsD.res .x12 (.reg .x12) = true := by decide +kernel
theorem uRunsD_x31 : regIs uRunsD.res .x10 (.reg .x10) = true := by decide +kernel
theorem uExit_x29 : regIs uExit.res .x29 (.ld (.c 0x2400)) = true := by decide +kernel
theorem uExit_x3 : regIs uExit.res .x12 (.reg .x12) = true := by decide +kernel
theorem uExit_x31 : regIs uExit.res .x10 (.reg .x10) = true := by decide +kernel
theorem runsB_keepA : (untouched uRunsB.res.st.mem fieldsA) = true := by decide +kernel
theorem runsB_ctrs : (ctrsUntouched uRunsB.res.st.mem) = true := by decide +kernel
theorem runsC_keepAB : (untouched uRunsC.res.st.mem (fieldsA ++ fieldsB)) = true := by decide +kernel
theorem runsC_ctrs : (ctrsUntouched uRunsC.res.st.mem) = true := by decide +kernel
theorem runsC_keepM : ((memLookup uRunsC.res.st.mem 0x2408).isNone) = true := by decide +kernel
theorem runsD_keepABC : (untouched uRunsD.res.st.mem (fieldsA ++ (fieldsB ++ (fieldsW0 ++ fieldsW1)))) = true := by decide +kernel
theorem runsD_ctrs : (ctrsUntouched uRunsD.res.st.mem) = true := by decide +kernel
theorem runsD_keepM08 : ((memLookup uRunsD.res.st.mem 0x2408).isNone) = true := by decide +kernel
theorem runsD_keepM10 : ((memLookup uRunsD.res.st.mem 0x2410).isNone) = true := by decide +kernel
theorem runsD_keepM18 : ((memLookup uRunsD.res.st.mem 0x2418).isNone) = true := by decide +kernel
theorem runsC_mask0 : (lookupIs uRunsC.res.st.mem 0x2410 (maskT fieldsW0 (.c 0))) = true := by decide +kernel
theorem runsC_mask1 : (lookupIs uRunsC.res.st.mem 0x2418 (maskT fieldsW1 (.c 0))) = true := by decide +kernel
theorem runsD_mask2 : (lookupIs uRunsD.res.st.mem 0x2420 (maskT fieldsW2 (.c 0))) = true := by decide +kernel
theorem runsD_mask3 : (lookupIs uRunsD.res.st.mem 0x2428 (maskT fieldsW3 (.c 0))) = true := by decide +kernel
theorem ctr_pos : (ctrT.all fun p => decide (p.2.1 / 64 + 1 ≤ 366)) = true := by decide +kernel

theorem exit_mem : uExit.res.st.mem = [] := by decide +kernel
theorem exit_pc : E.beq uExit.res.pc (.c 0x1004) = true := by decide +kernel

/-! ### From the checks to machine facts -/

theorem reg_c {r : Result} {x : Reg} {v : Word} (h : regIs r x (.c v) = true) (s : MachineState) :
    (r.toState s).getReg x = v := by
  rw [Result.toState_getReg, E.beq_eq h]; rfl

theorem reg_same {r : Result} {x : Reg} (h : regIs r x (.reg x) = true) (s : MachineState) :
    (r.toState s).getReg x = s.getReg x := by
  rw [Result.toState_getReg, E.beq_eq h]; rfl

theorem pc_c {r : Result} {v : Word} (h : E.beq r.pc (.c v) = true) (s : MachineState) :
    (r.toState s).pc = v := by
  simp only [Result.toState, SymState.toState_pc, E.beq_eq h, E.eval]

theorem mem_lookupIs {r : Result} {a : Word} {t : E} (hl : allLit r.st.mem = true)
    (h : lookupIs r.st.mem a t = true) (s : MachineState) : (r.toState s).getMem a = t.eval s := by
  unfold lookupIs at h
  split at h
  · rename_i e he
    rw [Result.toState_getMem, memEval_lookup s _ _ _ hl he, E.beq_eq h]
  · cases h

theorem mem_miss {r : Result} {a : Word} (hl : allLit r.st.mem = true)
    (h : (memLookup r.st.mem a).isNone = true) (s : MachineState) : (r.toState s).getMem a = s.getMem a := by
  rw [Result.toState_getMem, memEval_miss s _ _ hl (Option.isNone_iff_eq_none.mp h)]

theorem mem_empty {r : Result} (h : r.st.mem = []) (s : MachineState) (a : Word) :
    (r.toState s).getMem a = s.getMem a := by
  rw [Result.toState_getMem, h]; rfl

theorem lookup_none_of_range : ∀ (m : SymMem), rangeOK m = true → ∀ a : Word, inUnpackRange a = false →
    memLookup m a = none
  | [], _, _, _ => rfl
  | (k, v) :: ws, h, a, ha => by
    simp only [rangeOK, allLit, List.all_cons, Bool.and_eq_true] at h
    have hk : inUnpackRange k.off = true := h.2.1
    have hne : (k.off.toNat == a.toNat) = false := by
      rw [beq_eq_false_iff_ne]
      intro e
      have : k.off = a := BitVec.eq_of_toNat_eq e
      rw [this, ha] at hk
      cases hk
    simp only [memLookup, hne, Bool.and_false, Bool.false_eq_true, if_false]
    exact lookup_none_of_range ws (by simp only [rangeOK, allLit, Bool.and_eq_true]; exact ⟨h.1.2, h.2.2⟩) a ha

theorem frame_range {r : Result} (h : rangeOK r.st.mem = true) (s : MachineState) {a : Word}
    (ha : inUnpackRange a = false) : (r.toState s).getMem a = s.getMem a := by
  have hl : allLit r.st.mem = true := by simp only [rangeOK, Bool.and_eq_true] at h; exact h.1
  rw [Result.toState_getMem, memEval_miss s _ _ hl (lookup_none_of_range _ h a ha)]

theorem copy_keep {r : Result} {s : MachineState} {sig : Wire} (hl : allLit r.st.mem = true)
    (hk : keepsCopy r.st.mem = true) (h : CopyAt s sig) : CopyAt (r.toState s) sig := by
  intro q hq
  have hq' : (memLookup r.st.mem (copyAddr q)).isNone = true := by
    unfold keepsCopy at hk
    rw [List.all_eq_true] at hk
    exact hk q (List.mem_range.mpr (by omega))
  rw [mem_miss hl hq' s]
  exact h q hq

theorem field_vals {r : Result} {fs : List Field} (hl : allLit r.st.mem = true)
    (hok : fs.all (fieldOK r.st.mem) = true) {s : MachineState} {sig : Wire} (hc : CopyAt s sig)
    {f : Field} (hf : f ∈ fs) (hfo : f.ok = true) :
    (r.toState s).getMem f.loAddr = f.lo sig ∧ (r.toState s).getMem f.hiAddr = f.hi sig := by
  rw [List.all_eq_true] at hok
  have h := hok f hf
  simp only [fieldOK, Bool.and_eq_true] at h
  exact ⟨(mem_lookupIs hl h.1 s).trans (Field.loT_eval hc f hfo),
    (mem_lookupIs hl h.2 s).trans (Field.hiT_eval hc f hfo)⟩

theorem field_keep {r : Result} {fs : List Field} (hl : allLit r.st.mem = true)
    (hu : untouched r.st.mem fs = true) {f : Field} (hf : f ∈ fs) (s : MachineState) :
    (r.toState s).getMem f.loAddr = s.getMem f.loAddr ∧ (r.toState s).getMem f.hiAddr = s.getMem f.hiAddr := by
  unfold untouched at hu
  rw [List.all_eq_true] at hu
  have h := hu f hf
  simp only [Bool.and_eq_true] at h
  exact ⟨mem_miss hl h.1 s, mem_miss hl h.2 s⟩

theorem ctr_keep {r : Result} (hl : allLit r.st.mem = true) (hu : ctrsUntouched r.st.mem = true)
    {p : Word × Nat × Nat} (hp : p ∈ ctrT) (s : MachineState) : (r.toState s).getMem p.1 = s.getMem p.1 := by
  unfold ctrsUntouched at hu
  rw [List.all_eq_true] at hu
  exact mem_miss hl (hu p hp) s

theorem field_ok_of_mem {f : Field} (hf : f ∈ fields) : f.ok = true := by
  have h := fields_ok
  rw [List.all_eq_true] at h
  have := h f hf
  simp only [Bool.and_eq_true] at this
  exact this.1

theorem fields_bits {fs : List Field} (hsub : ∀ f ∈ fs, f ∈ fields) :
    (fs.all fun f => f.ok && decide (f.bit < 64)) = true := by
  have h := fields_ok
  rw [List.all_eq_true] at h ⊢
  exact fun f hf => h f (hsub f hf)

/-! ### The loaded verifier state -/

/-- The verifier state right after the contract writes message, public key and signature. -/
abbrev loaded (msg : Message) (pk : PublicKey) (sig : Wire) : MachineState :=
  initialState Images.submission .verify (msg, pk, sig)

theorem loaded_pc (msg : Message) (pk : PublicKey) (sig : Wire) : (loaded msg pk sig).pc = 0x1000 :=
  initialState_pc Images.submission .verify (msg, pk, sig)

private def withMessage (msg : Message) : MachineState :=
  initialMachine.writeBytesAsWords 0x30 (bytes msg)

private def withPublicKey (msg : Message) (pk : PublicKey) : MachineState :=
  (withMessage msg).writeBytesAsWords 0x20 (bytes pk)

private theorem loaded_memory (msg : Message) (pk : PublicKey) (sig : Wire) (addr : Word) :
    (loaded msg pk sig).getMem addr =
      ((withPublicKey msg pk).writeBytesAsWords 0x80 (bytes sig)).getMem addr := by
  simp only [loaded, initialState, inputBuffers, List.foldl_cons, List.foldl_nil,
    MachineState.getMem_setReg]
  change (MachineState.writeBytesAsWords
    (MachineState.writeBytesAsWords
      ((initialMachine.writeBytesAsWords _ []).writeBytesAsWords _ (bytes msg))
      _ (bytes pk)) _ (bytes sig)).getMem addr = _
  rw [MachineState.writeBytesAsWords_nil]
  rfl

/-- Words of the wire beyond the signature are zero. -/
theorem sig_beyond (sig : Wire) (q : Nat) (hq : 365 ≤ q) : sig.extractLsb' (64 * q) 64 = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb']
  rw [BitVec.getLsbD_of_ge sig _ (by simp [Images.SIG_BYTES]; omega)]
  simp

/-- Memory beyond the three input buffers is zero in the loaded state. -/
private theorem loaded_zero (msg : Message) (pk : PublicKey) (sig : Wire) (a : Nat)
    (lo : 0x80 + Images.SIG_BYTES ≤ a) (hi : a < 2 ^ 64) (untouched : initialMachine.getMem (BitVec.ofNat 64 a) = 0) :
    (loaded msg pk sig).getMem (BitVec.ofNat 64 a) = 0 := by
  have hsig : 0x80 + 8 * (bytes sig).length < 2 ^ 64 := by rw [bytes_length]; decide
  have hpk : 0x20 + 8 * (bytes pk).length < 2 ^ 64 := by rw [bytes_length]; decide
  have hmsg : 0x30 + 8 * (bytes msg).length < 2 ^ 64 := by rw [bytes_length]; decide
  have h2920 : Images.SIG_BYTES = 2920 := rfl
  rw [loaded_memory]
  refine (written_frame _ _ 0x80 a hsig hi (Or.inr (by rw [bytes_length]; exact lo))).trans ?_
  refine (written_frame _ _ 0x20 a hpk hi (Or.inr (by rw [bytes_length]; omega))).trans ?_
  refine (written_frame _ _ 0x30 a hmsg hi (Or.inr (by rw [bytes_length]; omega))).trans ?_
  exact untouched

theorem loaded_word (msg : Message) (pk : PublicKey) (sig : Wire) (q : Nat) (hq : q < 366) :
    (loaded msg pk sig).getMem (BitVec.ofNat 64 (0x80 + 8 * q)) = sig.extractLsb' (64 * q) 64 := by
  rcases Nat.lt_or_ge q 365 with h | h
  · rw [loaded_memory, show 64 * q = 8 * (8 * q) by omega]
    exact written_value Images.SIG_BYTES sig 0x80 (8 * q) _ (by decide) (by omega) (show 8 * q < 2920 by omega)
  · have e : q = 365 := by omega
    subst e
    rw [sig_beyond sig 365 (le_refl _)]
    exact loaded_zero msg pk sig (0x80 + 8 * 365) (by decide) (by decide) rfl

theorem loaded_top (msg : Message) (pk : PublicKey) (sig : Wire) :
    (loaded msg pk sig).getMem (copyAddr 366) = 0 :=
  loaded_zero msg pk sig 0x4b70 (by decide) (by decide) rfl

theorem sig_top (sig : Wire) : sig.extractLsb' (64 * 366) 64 = 0 := sig_beyond sig 366 (by decide)

/-- After the entry block and the copy, the wire copy at `0x4000` holds the signature. -/
theorem copy_at (msg : Message) (pk : PublicKey) (sig : Wire) :
    CopyAt (uCopy.res.toState (uEntry.res.toState (loaded msg pk sig))) sig := by
  intro q hq
  rcases Nat.lt_or_ge q 366 with h | h
  · have hw := copy_words
    rw [List.all_eq_true] at hw
    rw [mem_lookupIs copy_lit (hw q (List.mem_range.mpr h)), E.eval, E.eval, mem_empty entry_mem]
    exact loaded_word msg pk sig q h
  · have hq366 : q = 366 := by omega
    subst hq366
    rw [mem_miss copy_lit copy_top, mem_empty entry_mem, loaded_top, sig_top]

/-! ### The two exits -/

def rejectSteps : Nat := uEntry.res.steps + (uCopy.res.steps + (uChecks.res.steps + uFlag.res.steps))
def rejectCycles : Nat := uEntry.res.cycles + (uCopy.res.cycles + (uChecks.res.cycles + uFlag.res.cycles))
def acceptSteps : Nat := uEntry.res.steps + (uCopy.res.steps + (uChecks.res.steps + (uFlag.res.steps +
  (uRunsA.res.steps + (uRunsB.res.steps + (uRunsC.res.steps + (uRunsD.res.steps + uExit.res.steps)))))))
def acceptCycles : Nat := uEntry.res.cycles + (uCopy.res.cycles + (uChecks.res.cycles + (uFlag.res.cycles +
  (uRunsA.res.cycles + (uRunsB.res.cycles + (uRunsC.res.cycles + (uRunsD.res.cycles + uExit.res.cycles)))))))

def maskWords : List (Word × List Field) :=
  [(0x2408, fieldsB), (0x2410, fieldsW0), (0x2418, fieldsW1), (0x2420, fieldsW2), (0x2428, fieldsW3)]

/-- What the unpack leaves for B1's verifier at `0x1004`. -/
structure UnpackPost (s t : MachineState) (sig : Wire) : Prop where
  t6 : t.getReg .x10 = 0x2000
  gp : t.getReg .x12 = 0x2200
  ftsReg : t.getReg .x29 = bitsW sig 23252 17
  lo : ∀ f ∈ fields, t.getMem f.loAddr = f.lo sig
  hi : ∀ f ∈ fields, t.getMem f.hiAddr = f.hi sig
  ctr : ∀ p ∈ ctrT, t.getMem p.1 = bitsW sig p.2.1 p.2.2
  mask : ∀ p ∈ maskWords, t.getMem p.1 = maskVal sig p.2 0
  frame : ∀ a, inUnpackRange a = false → t.getMem a = s.getMem a

theorem stream_entry {s : MachineState} {pc : Word} {v0 v5 v12 v26 v27 : Word} (hpc : s.pc = pc)
    (h9 : s.getReg .x9 = 0x4000) (h20 : s.getReg .x20 = 0) (h8 : s.getReg .x8 = v0)
    (h21 : s.getReg .x21 = v5) (h12 : s.getReg .x3 = v12) (h26 : s.getReg .x26 = v26)
    (h27 : s.getReg .x27 = v27) : (stream v0 v5 v12 v26 v27).toState s pc = s :=
  pin_entry (pin_entry (pin_entry (pin_entry (pin_entry (pin_entry (pin_entry (init_entry s hpc) h9) h20) h8)
    h21) h12) h26) h27

theorem copy_empty {r : Result} (h : r.st.mem = []) {s : MachineState} {sig : Wire} (hc : CopyAt s sig) :
    CopyAt (r.toState s) sig := fun q hq => (mem_empty h s _).trans (hc q hq)

section Exits
variable (msg : Message) (pk : PublicKey) (sig : Wire)

abbrev st1 := uEntry.res.toState (loaded msg pk sig)
abbrev st2 := uCopy.res.toState (st1 msg pk sig)
abbrev st3 := uChecks.res.toState (st2 msg pk sig)
abbrev st4 := uFlag.res.toState (st3 msg pk sig)
abbrev st5 := uRunsA.res.toState (st4 msg pk sig)
abbrev st6 := uRunsB.res.toState (st5 msg pk sig)
abbrev st7 := uRunsC.res.toState (st6 msg pk sig)
abbrev st8 := uRunsD.res.toState (st7 msg pk sig)
abbrev st9 := uExit.res.toState (st8 msg pk sig)

theorem prefix_steps : Steps image (loaded msg pk sig) rejectSteps rejectCycles (st4 msg pk sig) := by
  have p1 := path_steps (s := loaded msg pk sig) uEntry trivial (init_entry _ (loaded_pc msg pk sig))
  have p2 := path_steps (s := st1 msg pk sig) uCopy trivial (init_entry _ (pc_c entry_pc _))
  have p3 := path_steps (s := st2 msg pk sig) uChecks trivial
    (pin_entry (init_entry _ (pc_c copy_pc _)) (reg_c uCopy_x9 _))
  have p4 := block_steps (s := st3 msg pk sig) uFlag
    (codeAt_drop image 0x2078 1054 (by decide) (by decide)) trivial (init_entry _ (pc_c checks_pc _))
  exact p1.trans (p2.trans (p3.trans p4))

theorem st3_flag : (st3 msg pk sig).getReg .x25 = flagT.eval (st2 msg pk sig) := by
  rw [Result.toState_getReg, E.beq_eq checks_flag]

theorem st4_pc : (st4 msg pk sig).pc =
    (E.ite .ne (.reg .x25) (.c 0) (.c 0x1d38) (.c 0x207c)).eval (st3 msg pk sig) := by
  show uFlag.res.pc.eval (st3 msg pk sig) = _
  rw [E.beq_eq flag_pc]

theorem st4_pc' : (st4 msg pk sig).pc =
    if ((st3 msg pk sig).getReg .x25 != 0) = true then 0x1d38 else 0x207c := by
  rw [st4_pc]; rfl

/-- A non-canonical wire reaches B1's reject halt `0x1d38` after the copy and the checks. -/
theorem unpack_reject (hc : ¬ canonical sig) :
    Steps image (loaded msg pk sig) rejectSteps rejectCycles (st4 msg pk sig) ∧ (st4 msg pk sig).pc = 0x1d38 := by
  refine ⟨prefix_steps msg pk sig, ?_⟩
  have hne : flagT.eval (st2 msg pk sig) ≠ 0 := fun h => hc ((flagT_zero (copy_at msg pk sig)).mp h)
  have h1 : ((st3 msg pk sig).getReg .x25 != 0) = true := by
    rw [st3_flag]; exact bne_iff_ne.mpr hne
  rw [st4_pc', if_pos h1]

theorem st4_accept (hc : canonical sig) : (st4 msg pk sig).pc = 0x207c := by
  have hz : flagT.eval (st2 msg pk sig) = 0 := (flagT_zero (copy_at msg pk sig)).mpr hc
  have h1 : ((st3 msg pk sig).getReg .x25 != 0) = false := by
    rw [st3_flag, hz]; rfl
  rw [st4_pc', h1]
  rfl

theorem st4_x1 : (st4 msg pk sig).getReg .x1 = 0x1e08 := by
  rw [reg_same uFlag_x1, reg_same uChecks_x1, reg_same uCopy_x1, reg_c uEntry_x1]

theorem steps_accept (hc : canonical sig) :
    Steps image (loaded msg pk sig) acceptSteps acceptCycles (st9 msg pk sig) := by
  have pre := prefix_steps msg pk sig
  have p5 := path_steps (s := st4 msg pk sig) uRunsA trivial
    (pin_entry (init_entry _ (st4_accept msg pk sig hc))
      (by rw [reg_same uFlag_x9, reg_c uChecks_x9]))
  have p6 := path_steps (s := st5 msg pk sig) uRunsB trivial
    (stream_entry (pc_c runsA_pc _) (reg_c uRunsA_x9 _) (reg_c uRunsA_x20 _) (reg_c uRunsA_x8 _)
      (reg_c uRunsA_x21 _) (reg_c uRunsA_x12 _) (reg_c uRunsA_x26 _) (reg_c uRunsA_x27 _))
  have p7 := path_steps (s := st6 msg pk sig) uRunsC trivial
    (pin_entry (pin_entry (pin_entry
      (stream_entry (pc_c runsB_pc _) (reg_c uRunsB_x9 _) (reg_c uRunsB_x20 _) (reg_c uRunsB_x8 _)
        (reg_c uRunsB_x21 _) (reg_c uRunsB_x12 _) (reg_c uRunsB_x26 _) (reg_c uRunsB_x27 _))
      (reg_c uRunsB_x23 _)) (reg_c uRunsB_x19 _)) (reg_c uRunsB_x22 _))
  have p8 := path_steps (s := st7 msg pk sig) uRunsD trivial
    (pin_entry (pin_entry (pin_entry (pin_entry
      (stream_entry (pc_c runsC_pc _) (reg_c uRunsC_x9 _) (reg_c uRunsC_x20 _) (reg_c uRunsC_x8 _)
        (reg_c uRunsC_x21 _) (reg_c uRunsC_x12 _) (reg_c uRunsC_x26 _) (reg_c uRunsC_x27 _))
      (reg_c uRunsC_x23 _)) (reg_c uRunsC_x19 _)) (reg_c uRunsC_x22 _))
      (by rw [reg_same uRunsC_x1, reg_same uRunsB_x1, reg_same uRunsA_x1]; exact st4_x1 msg pk sig))
  have p9 := path_steps (s := st8 msg pk sig) uExit trivial (init_entry _ (pc_c runsD_pc _))
  have := pre.trans (p5.trans (p6.trans (p7.trans (p8.trans p9))))
  simpa only [rejectSteps, rejectCycles, acceptSteps, acceptCycles, Nat.add_assoc] using this

theorem copy4 : CopyAt (st4 msg pk sig) sig :=
  copy_empty flag_mem (copy_keep checks_lit checks_keep (copy_at msg pk sig))
theorem copy5 : CopyAt (st5 msg pk sig) sig := copy_keep runsA_lit runsA_keep (copy4 msg pk sig)
theorem copy6 : CopyAt (st6 msg pk sig) sig := copy_keep runsB_lit runsB_keep (copy5 msg pk sig)
theorem copy7 : CopyAt (st7 msg pk sig) sig := copy_keep runsC_lit runsC_keep (copy6 msg pk sig)

theorem ctr_at9 {p : Word × Nat × Nat} (hp : p ∈ ctrT) : (st9 msg pk sig).getMem p.1 = bitsW sig p.2.1 p.2.2 := by
  have hpos : p.2.1 / 64 + 1 ≤ 366 := by
    have h := ctr_pos
    rw [List.all_eq_true] at h
    simpa using h p hp
  have hlook : lookupIs uChecks.res.st.mem p.1 (readT p.2.1 p.2.2) = true := by
    have h := checks_ctrs
    rw [List.all_eq_true] at h
    exact h p hp
  rw [mem_empty exit_mem, ctr_keep runsD_lit runsD_ctrs hp, ctr_keep runsC_lit runsC_ctrs hp,
    ctr_keep runsB_lit runsB_ctrs hp, ctr_keep runsA_lit runsA_ctrs hp, mem_empty flag_mem,
    mem_lookupIs checks_lit hlook]
  exact readT_eval (copy_at msg pk sig) _ _ hpos

theorem fields_at9 {f : Field} (hf : f ∈ fields) :
    (st9 msg pk sig).getMem f.loAddr = f.lo sig ∧ (st9 msg pk sig).getMem f.hiAddr = f.hi sig := by
  have hfo := field_ok_of_mem hf
  rw [fields_split] at hf
  simp only [List.mem_append] at hf
  rw [mem_empty exit_mem, mem_empty exit_mem]
  rcases hf with hA | hB | hW0 | hW1 | hW2 | hW3
  · rw [(field_keep runsD_lit runsD_keepABC (List.mem_append_left _ hA) _).1,
      (field_keep runsD_lit runsD_keepABC (List.mem_append_left _ hA) _).2,
      (field_keep runsC_lit runsC_keepAB (List.mem_append_left _ hA) _).1,
      (field_keep runsC_lit runsC_keepAB (List.mem_append_left _ hA) _).2,
      (field_keep runsB_lit runsB_keepA hA _).1, (field_keep runsB_lit runsB_keepA hA _).2]
    exact field_vals runsA_lit runsA_fields (copy4 msg pk sig) hA hfo
  · have hD : f ∈ fieldsA ++ (fieldsB ++ (fieldsW0 ++ fieldsW1)) :=
      List.mem_append_right _ (List.mem_append_left _ hB)
    have hC : f ∈ fieldsA ++ fieldsB := List.mem_append_right _ hB
    rw [(field_keep runsD_lit runsD_keepABC hD _).1, (field_keep runsD_lit runsD_keepABC hD _).2,
      (field_keep runsC_lit runsC_keepAB hC _).1, (field_keep runsC_lit runsC_keepAB hC _).2]
    exact field_vals runsB_lit runsB_fields (copy5 msg pk sig) hB hfo
  · have hD : f ∈ fieldsA ++ (fieldsB ++ (fieldsW0 ++ fieldsW1)) :=
      List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hW0))
    rw [(field_keep runsD_lit runsD_keepABC hD _).1, (field_keep runsD_lit runsD_keepABC hD _).2]
    exact field_vals runsC_lit runsC_fields (copy6 msg pk sig) (List.mem_append_left _ hW0) hfo
  · have hD : f ∈ fieldsA ++ (fieldsB ++ (fieldsW0 ++ fieldsW1)) :=
      List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hW1))
    rw [(field_keep runsD_lit runsD_keepABC hD _).1, (field_keep runsD_lit runsD_keepABC hD _).2]
    exact field_vals runsC_lit runsC_fields (copy6 msg pk sig) (List.mem_append_right _ hW1) hfo
  · exact field_vals runsD_lit runsD_fields (copy7 msg pk sig) (List.mem_append_left _ hW2) hfo
  · exact field_vals runsD_lit runsD_fields (copy7 msg pk sig) (List.mem_append_right _ hW3) hfo

theorem mask_eval {fs : List Field} (hsub : ∀ f ∈ fs, f ∈ fields) {s : MachineState} (hc : CopyAt s sig) :
    (maskT fs (.c 0)).eval s = maskVal sig fs 0 :=
  maskT_eval hc fs (.c 0) (fields_bits hsub)

theorem sub_fields (fs : List Field) (h : fs = fieldsA ∨ fs = fieldsB ∨ fs = fieldsW0 ∨ fs = fieldsW1 ∨
    fs = fieldsW2 ∨ fs = fieldsW3) : ∀ f ∈ fs, f ∈ fields := by
  intro f hf
  rw [fields_split]
  simp only [List.mem_append]
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hf]

theorem masks_at9 {p : Word × List Field} (hp : p ∈ maskWords) : (st9 msg pk sig).getMem p.1 = maskVal sig p.2 0 := by
  simp only [maskWords, List.mem_cons, List.not_mem_nil, or_false] at hp
  rw [mem_empty exit_mem]
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · rw [mem_miss runsD_lit runsD_keepM08, mem_miss runsC_lit runsC_keepM, mem_lookupIs runsB_lit runsB_mask]
    exact mask_eval sig (sub_fields _ (by simp)) (copy5 msg pk sig)
  · rw [mem_miss runsD_lit runsD_keepM10, mem_lookupIs runsC_lit runsC_mask0]
    exact mask_eval sig (sub_fields _ (by simp)) (copy6 msg pk sig)
  · rw [mem_miss runsD_lit runsD_keepM18, mem_lookupIs runsC_lit runsC_mask1]
    exact mask_eval sig (sub_fields _ (by simp)) (copy6 msg pk sig)
  · rw [mem_lookupIs runsD_lit runsD_mask2]
    exact mask_eval sig (sub_fields _ (by simp)) (copy7 msg pk sig)
  · rw [mem_lookupIs runsD_lit runsD_mask3]
    exact mask_eval sig (sub_fields _ (by simp)) (copy7 msg pk sig)

theorem frame_at9 {a : Word} (ha : inUnpackRange a = false) :
    (st9 msg pk sig).getMem a = (loaded msg pk sig).getMem a := by
  rw [mem_empty exit_mem, frame_range runsD_range _ ha, frame_range runsC_range _ ha, frame_range runsB_range _ ha,
    frame_range runsA_range _ ha, mem_empty flag_mem, frame_range checks_range _ ha, frame_range copy_range _ ha,
    mem_empty entry_mem]

theorem post_accept : UnpackPost (loaded msg pk sig) (st9 msg pk sig) sig where
  t6 := by
    rw [reg_same uExit_x31, reg_same uRunsD_x31, reg_same uRunsC_x31, reg_same uRunsB_x31, reg_same uRunsA_x31,
      reg_same uFlag_x31, reg_same uChecks_x31, reg_same uCopy_x31, reg_c uEntry_x31]
  gp := by
    rw [reg_same uExit_x3, reg_same uRunsD_x3, reg_same uRunsC_x3, reg_same uRunsB_x3, reg_same uRunsA_x3,
      reg_same uFlag_x3, reg_same uChecks_x3, reg_same uCopy_x3, reg_c uEntry_x3]
  ftsReg := by
    have h := ctr_at9 msg pk sig (p := (0x2400, 23252, 17)) (by simp [ctrT])
    rw [mem_empty exit_mem] at h
    rw [Result.toState_getReg, E.beq_eq uExit_x29]
    exact h
  lo := fun f hf => (fields_at9 msg pk sig hf).1
  hi := fun f hf => (fields_at9 msg pk sig hf).2
  ctr := fun p hp => ctr_at9 msg pk sig hp
  mask := fun p hp => masks_at9 msg pk sig hp
  frame := fun a ha => frame_at9 msg pk sig ha

/-- The canonical wire: from the loaded state to B1's H_MSG request with the V3 layout decoded. -/
theorem unpack_accept (hc : canonical sig) :
    Steps image (loaded msg pk sig) acceptSteps acceptCycles (st9 msg pk sig) ∧ (st9 msg pk sig).pc = 0x1004 ∧
      UnpackPost (loaded msg pk sig) (st9 msg pk sig) sig :=
  ⟨steps_accept msg pk sig hc, pc_c exit_pc _, post_accept msg pk sig⟩

end Exits

end ShrincsGolfCandidate.V3.VerifyUnpack
