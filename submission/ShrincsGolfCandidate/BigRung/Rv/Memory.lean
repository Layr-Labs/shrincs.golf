/-
Rv.Memory (INFRA). The memory map of `big/rv/CONTRACTS.md` section 3 as regions, and frame lemmas for
the contract's doubleword memory (`MachineState.mem : Word → Word`, one entry per 8-aligned address).

* `Region` (base, size in bytes), `Region.contains`, `Region.Disjoint` (decidable, closed instances by
  `decide`), the named regions of the map (`CB`, `NB`, ...; addresses only here and in the generated
  block files).
* `Frame s t r`: `t` and `s` agree on every doubleword address outside `r`. Sources: `setMem`,
  `writeWords`, `writeHash` (the HASH output: four doublewords at `a2`); `Frame.trans`, `Frame.mono`.
* `readWords_congr`: a read of `n` doublewords is unchanged by a run that only writes elsewhere (the
  HASH input of a frame lemma).
-/
import ShrincsGolfCandidate.ShrincsRvBytes

namespace ShrincsGolfCandidate.BigRung.Rv

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64

/-- A byte range `[base, base + size)`. -/
structure Region where
  base : ℕ
  size : ℕ
  deriving DecidableEq

namespace Region

/-- The doubleword address `a` lies in the region. -/
def contains (r : Region) (a : Word) : Prop := r.base ≤ a.toNat ∧ a.toNat < r.base + r.size

instance (r : Region) (a : Word) : Decidable (r.contains a) := by unfold contains; infer_instance

/-- The `i`-th doubleword of the region. -/
def dw (r : Region) (i : ℕ) : Word := BitVec.ofNat 64 (r.base + 8 * i)

/-- The sub-range at byte offset `off`, `len` bytes long. -/
def sub (r : Region) (off len : ℕ) : Region := ⟨r.base + off, len⟩

def Disjoint (r r' : Region) : Prop := r.base + r.size ≤ r'.base ∨ r'.base + r'.size ≤ r.base

instance (r r' : Region) : Decidable (r.Disjoint r') := by unfold Disjoint; infer_instance

def Subset (r r' : Region) : Prop := r'.base ≤ r.base ∧ r.base + r.size ≤ r'.base + r'.size

instance (r r' : Region) : Decidable (r.Subset r') := by unfold Subset; infer_instance

theorem ne_of_disjoint {r r' : Region} (h : r.Disjoint r') {a b : Word} (ha : r.contains a)
    (hb : r'.contains b) : a ≠ b := by
  rintro rfl
  unfold Disjoint contains at *
  omega

theorem not_contains_of_disjoint {r r' : Region} (h : r.Disjoint r') {a : Word} (ha : r.contains a) :
    ¬ r'.contains a := fun hb => ne_of_disjoint h ha hb rfl

theorem contains_of_subset {r r' : Region} (h : r.Subset r') {a : Word} (ha : r.contains a) :
    r'.contains a := by
  unfold Subset contains at *; omega

theorem dw_contains (r : Region) (i : ℕ) (hi : 8 * i < r.size) (hr : r.base + r.size ≤ 2 ^ 64) :
    r.contains (r.dw i) := by
  unfold contains dw
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

end Region

/-! ### The map of `CONTRACTS.md` 3 (bytes) -/

def MSG : Region := ⟨0, 32⟩
def SK : Region := ⟨32, 32⟩
def PK : Region := ⟨64, 16⟩
/-- Chain buffer. -/
def CB : Region := ⟨128, 64⟩
/-- Node buffer. -/
def NB : Region := ⟨192, 64⟩
def MB : Region := ⟨256, 64⟩
def DB : Region := ⟨320, 64⟩
def RB : Region := ⟨384, 128⟩
def GB : Region := ⟨512, 64⟩
def FB : Region := ⟨576, 128⟩
def RTB : Region := ⟨704, 128⟩
def PB : Region := ⟨832, 448⟩
def IDX : Region := ⟨1280, 8⟩
def CT : Region := ⟨1288, 32⟩
def RHO : Region := ⟨1320, 32⟩
def XD : Region := ⟨1352, 32⟩
def REV : Region := ⟨1384, 8⟩
def WORD : Region := ⟨1392, 32⟩
def HT : Region := ⟨1424, 8⟩
/-- Signature: slots 2048..5327, tail 5328..5359. -/
def SIG : Region := ⟨2048, 3312⟩
def TAIL : Region := ⟨5328, 32⟩
def LV : Region := ⟨8192, 16384⟩
/-- The 632-byte data table at `dataBase = 2^24 - 640` of sign and verify (625 data bytes loaded). -/
def DATA : Region := ⟨0xFFFD80, 632⟩

/-- What `lhu` returns from doubleword `w` at byte offset `2 j`: halfword `j`, zero-extended. -/
def hw (w : Word) (j : ℕ) : Word := (extractHalfword w j).zeroExtend 64

/-- Every region of the map, in address order. -/
def memoryMap : List Region :=
  [MSG, SK, PK, CB, NB, MB, DB, RB, GB, FB, RTB, PB, IDX, CT, RHO, XD, REV, WORD, HT, SIG, LV, DATA]

/-- The map is pairwise disjoint (TAIL is the end of SIG). -/
theorem memoryMap_pairwise : memoryMap.Pairwise Region.Disjoint := by decide

theorem TAIL_subset_SIG : TAIL.Subset SIG := by decide

theorem memoryMap_below : ∀ r ∈ memoryMap, r.base + r.size ≤ MEMORY_BYTES := by decide

theorem dataBase_625 (image : Image) (h : image.data.length = 625) : dataBase image = DATA.base := by
  simp [dataBase, h, DATA, MEMORY_BYTES]

/-! ### Frames -/

/-- `t` agrees with `s` on every doubleword address outside `r`. -/
def Frame (s t : MachineState) (r : Region) : Prop := ∀ a, ¬ r.contains a → t.getMem a = s.getMem a

namespace Frame

theorem refl (s : MachineState) (r : Region) : Frame s s r := fun _ _ => rfl

theorem trans {s t u : MachineState} {r : Region} (h₁ : Frame s t r) (h₂ : Frame t u r) :
    Frame s u r := fun a ha => (h₂ a ha).trans (h₁ a ha)

theorem mono {s t : MachineState} {r r' : Region} (h : Frame s t r) (hs : r.Subset r') :
    Frame s t r' := fun a ha => h a (fun hr => ha (Region.contains_of_subset hs hr))

/-- Frame of a state that only changes registers / pc. -/
theorem of_mem_eq {s t : MachineState} (h : t.mem = s.mem) (r : Region) : Frame s t r :=
  fun _ _ => by simp [MachineState.getMem, h]

end Frame

@[simp] theorem getMem_setMem_self (s : MachineState) (a v : Word) : (s.setMem a v).getMem a = v := by
  simp [MachineState.getMem, MachineState.setMem]

theorem getMem_setMem_ne (s : MachineState) {a b : Word} (v : Word) (h : b ≠ a) :
    (s.setMem a v).getMem b = s.getMem b := by
  simp [MachineState.getMem, MachineState.setMem, h]

@[simp] theorem getMem_setPC (s : MachineState) (pc a : Word) : (s.setPC pc).getMem a = s.getMem a := rfl

@[simp] theorem getReg_setPC (s : MachineState) (pc : Word) (r : Reg) :
    (s.setPC pc).getReg r = s.getReg r := by
  cases r <;> rfl

@[simp] theorem getReg_setMem (s : MachineState) (a v : Word) (r : Reg) :
    (s.setMem a v).getReg r = s.getReg r := by
  cases r <;> rfl

theorem Frame.setMem {s : MachineState} {r : Region} {a : Word} (v : Word) (h : r.contains a) :
    Frame s (s.setMem a v) r := fun b hb =>
  getMem_setMem_ne s v (fun e => hb (e ▸ h))

/-- The `j`-th address written by `writeWords base`. -/
theorem getMem_writeWords_of_ne (s : MachineState) (base : Word) (ws : List Word) (a : Word)
    (h : ∀ j < ws.length, a ≠ base + BitVec.ofNat 64 (8 * j)) :
    (s.writeWords base ws).getMem a = s.getMem a := by
  induction ws generalizing s base with
  | nil => rfl
  | cons w ws ih =>
    simp only [MachineState.writeWords]
    rw [ih]
    · exact getMem_setMem_ne s w (by simpa using h 0 (by simp))
    · intro j hj
      have := h (j + 1) (by simp; omega)
      rw [BitVec.add_assoc]
      convert this using 2
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, show (8 : Word).toNat = 8 from rfl]
      omega

@[simp] theorem getReg_writeWords (s : MachineState) (base : Word) (ws : List Word) (r : Reg) :
    (s.writeWords base ws).getReg r = s.getReg r := by
  induction ws generalizing s base with
  | nil => rfl
  | cons w ws ih => simp only [MachineState.writeWords]; rw [ih, getReg_setMem]

/-! ### The HASH output -/

@[simp] theorem writeHash_getReg (s : MachineState) (x : BitVec 256) (r : Reg) :
    (writeHash s x).getReg r = s.getReg r := by
  simp [writeHash]

@[simp] theorem writeHash_pc (s : MachineState) (x : BitVec 256) : (writeHash s x).pc = s.pc + 4 := rfl

/-- The four doublewords of the answer, at `a2`, `a2 + 8`, `a2 + 16`, `a2 + 24`. -/
theorem writeHash_getMem (s : MachineState) (x : BitVec 256) (j : ℕ) (hj : j < 4) :
    (writeHash s x).getMem (s.getReg .x12 + BitVec.ofNat 64 (8 * j)) = x.extractLsb' (64 * j) 64 := by
  have e2 : s.getReg .x12 + 8 + 8 = s.getReg .x12 + 16 := by rw [BitVec.add_assoc]; rfl
  have e3 : s.getReg .x12 + 16 + 8 = s.getReg .x12 + 24 := by rw [BitVec.add_assoc]; rfl
  simp only [writeHash, getMem_setPC, MachineState.writeWords, e2, e3]
  interval_cases j <;>
    simp [MachineState.getMem, MachineState.setMem, add_right_inj]

/-- Outside the 32 bytes at `a2`, HASH changes no memory. -/
theorem writeHash_frame (s : MachineState) (x : BitVec 256) (hal : (s.getReg .x12).toNat + 32 ≤ 2 ^ 64) :
    Frame s (writeHash s x) ⟨(s.getReg .x12).toNat, 32⟩ := by
  intro a ha
  simp only [writeHash, getMem_setPC]
  apply getMem_writeWords_of_ne
  intro j hj e
  apply ha
  simp only [List.length_cons, List.length_nil] at hj
  subst e
  simp only [Region.contains, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- A read of `n` doublewords is unchanged by a run that leaves those addresses alone. -/
theorem readWords_congr {s t : MachineState} (base : Word) (n : ℕ)
    (h : ∀ j < n, t.getMem (base + BitVec.ofNat 64 (8 * j)) = s.getMem (base + BitVec.ofNat 64 (8 * j))) :
    t.readWords base n = s.readWords base n := by
  induction n generalizing base with
  | zero => rfl
  | succ n ih =>
    simp only [MachineState.readWords]
    congr 1
    · simpa using h 0 (by omega)
    · apply ih
      intro j hj
      have := h (j + 1) (by omega)
      have e : base + 8 + BitVec.ofNat 64 (8 * j) = base + BitVec.ofNat 64 (8 * (j + 1)) := by
        rw [BitVec.add_assoc]
        congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, show (8 : Word).toNat = 8 from rfl]
        omega
      rw [e]; exact this

/-- The same through a frame: the words lie outside the written region. -/
theorem readWords_frame {s t : MachineState} {r : Region} (hf : Frame s t r) (base : Word) (n : ℕ)
    (h : ∀ j < n, ¬ r.contains (base + BitVec.ofNat 64 (8 * j))) :
    t.readWords base n = s.readWords base n :=
  readWords_congr base n fun j hj => hf _ (h j hj)

end ShrincsGolfCandidate.BigRung.Rv

#print axioms ShrincsGolfCandidate.BigRung.Rv.writeHash_getMem
#print axioms ShrincsGolfCandidate.BigRung.Rv.memoryMap_pairwise
