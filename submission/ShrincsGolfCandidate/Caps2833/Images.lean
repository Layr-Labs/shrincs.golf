import ShrincsGolf.Statements
import ShrincsGolfCandidate.Caps2833.Literals

set_option Elab.async false

namespace ShrincsGolfCandidate.Caps2833
open ShrincsGolf ShrincsGolf.Riscv

private theorem imageSize (im : Image) (words bytes : Nat)
    (hc : im.code.length = words) (hd : im.data.length = bytes) :
    im.byteSize = 4 * words + bytes := by
  unfold Image.byteSize
  rw [hc, hd]

private theorem imageBase (im : Image) (bytes : Nat) (hd : im.data.length = bytes) :
    dataBase im = 16 * ((MEMORY_BYTES - bytes) / 16) := by
  unfold dataBase
  rw [hd]

private theorem totalSize (a b c : Image) (x y z : Nat)
    (ha : a.byteSize = x) (hb : b.byteSize = y) (hc : c.byteSize = z) :
    a.byteSize + b.byteSize + c.byteSize = x + y + z := by rw [ha, hb, hc]

def keygenImage : Image := ⟨keygenCode, keygenData⟩

theorem keygen_byteSize : keygenImage.byteSize = 4216 :=
  imageSize keygenImage 814 960 keygenCode_length keygenData_length

theorem keygen_dataBase : dataBase keygenImage = 16776256 :=
  imageBase keygenImage 960 keygenData_length

def signImage : Image := ⟨signCode, signData⟩

theorem sign_byteSize : signImage.byteSize = 453252 :=
  imageSize signImage 3329 439936 signCode_length signData_length

theorem sign_dataBase : dataBase signImage = 16337280 :=
  imageBase signImage 439936 signData_length

def verifyImage : Image := ⟨verifyCode, verifyData⟩

theorem verify_byteSize : verifyImage.byteSize = 449504 :=
  imageSize verifyImage 2376 440000 verifyCode_length verifyData_length

theorem verify_dataBase : dataBase verifyImage = 16337216 :=
  imageBase verifyImage 440000 verifyData_length

/-! ### Trimmed images (zero-tail trim)
The last 15 bytes of the sign data and of the verify data are zero. The submitted images
(`signImageT`, `verifyImageT`) drop them. `dataBase` is unchanged (it rounds the data length to 16
bytes). The loader writes the data as zero-padded little-endian doublewords into an all-zero memory,
so the loaded memory is the same: the last kept doubleword holds 1 data byte and 7 zeros that
`bytesToWordLE` supplies, and the dropped all-zero doubleword after it was a write of 0 over 0.
`Riscv.execute` reads only `Image.code`. Every proof keeps using the padded `signImage` / `verifyImage`;
the bridges are `c33trim_load_sign`, `c33trim_load_verify`, `c33trim_execute_sign` and
`c33trim_execute_verify`. -/
section C33Trim
open RiscvZkvm.Rv64

theorem c33trim_bytesToWordLE_pad (l : List (BitVec 8)) (k : Nat) :
    bytesToWordLE (l ++ List.replicate k 0#8) = bytesToWordLE l := by
  have h : ∀ i : Nat, (l ++ List.replicate k 0#8)[i]?.getD (0 : BitVec 8) = l[i]?.getD (0 : BitVec 8) := by
    intro i
    by_cases hi : i < l.length
    · rw [List.getElem?_append_left hi]
    · rw [List.getElem?_append_right (by omega), List.getElem?_replicate,
        List.getElem?_eq_none (by omega)]
      split <;> rfl
  simp only [bytesToWordLE, h]

theorem c33trim_unfold (s : MachineState) (base : BitVec 64) (m : List (BitVec 8)) (hm : m ≠ []) :
    s.writeBytesAsWords base m =
      (s.setMem base (bytesToWordLE (m.take 8))).writeBytesAsWords (base + 8) (m.drop 8) := by
  cases m with
  | nil => exact absurd rfl hm
  | cons c cs => rw [MachineState.writeBytesAsWords]

theorem c33trim_pad (n : Nat) : ∀ (s : MachineState) (base : BitVec 64) (l : List (BitVec 8)) (k : Nat),
    l.length = n → l.length % 8 ≠ 0 → l.length % 8 + k ≤ 8 →
    s.writeBytesAsWords base (l ++ List.replicate k 0#8) = s.writeBytesAsWords base l := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s base l k hl h0 hk
  have hne : l ≠ [] := by rintro rfl; simp at h0
  have hne' : l ++ List.replicate k 0#8 ≠ [] := by simp [hne]
  rw [c33trim_unfold s base _ hne', c33trim_unfold s base _ hne]
  by_cases hs : l.length < 8
  · rw [Nat.mod_eq_of_lt hs] at hk
    have h1 : (l ++ List.replicate k 0#8).length ≤ 8 := by
      simp only [List.length_append, List.length_replicate]; omega
    rw [List.take_of_length_le h1, List.drop_eq_nil_of_le h1,
      List.take_of_length_le (show l.length ≤ 8 by omega), List.drop_eq_nil_of_le (show l.length ≤ 8 by omega),
      c33trim_bytesToWordLE_pad]
  · have hge : 8 ≤ l.length := by omega
    rw [List.take_append_of_le_length hge, List.drop_append_of_le_length hge]
    exact ih (n - 8) (by omega) _ _ _ _ (by simp only [List.length_drop]; omega)
      (by simp only [List.length_drop]; omega) (by simp only [List.length_drop]; omega)

theorem c33trim_zero8 : bytesToWordLE (List.replicate 8 (0#8)) = 0 := rfl

theorem c33trim_add8 (base : BitVec 64) (len : Nat) (h : 8 ≤ len) :
    base + 8 + BitVec.ofNat 64 (len - 8) = base + BitVec.ofNat 64 len := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  first
  | omega
  | (simp; omega)

theorem c33trim_wbaw_zero (n : Nat) : ∀ (s : MachineState) (base : BitVec 64) (m : List (BitVec 8)),
    m.length = n → m.length % 8 = 0 →
    s.writeBytesAsWords base (m ++ List.replicate 8 0#8) =
      (s.writeBytesAsWords base m).setMem (base + BitVec.ofNat 64 m.length) 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s base m hl h0
  cases m with
  | nil =>
    rw [List.nil_append, c33trim_unfold s base _ (by simp),
      show (List.replicate 8 (0#8)).take 8 = List.replicate 8 0#8 from rfl,
      show (List.replicate 8 (0#8)).drop 8 = [] from rfl, c33trim_zero8,
      MachineState.writeBytesAsWords_nil, MachineState.writeBytesAsWords_nil, List.length_nil,
      show base + BitVec.ofNat 64 0 = base by simp]
  | cons c cs =>
    have hge : 8 ≤ (c :: cs).length := by simp only [List.length_cons] at h0 ⊢; omega
    have hne' : (c :: cs) ++ List.replicate 8 0#8 ≠ [] := by simp
    rw [c33trim_unfold s base _ hne', c33trim_unfold s base _ (List.cons_ne_nil c cs),
      List.take_append_of_le_length hge, List.drop_append_of_le_length hge,
      ih (n - 8) (by simp only [List.length_cons] at hl hge; omega)
        (s.setMem base (bytesToWordLE ((c :: cs).take 8))) (base + 8) ((c :: cs).drop 8)
        (by simp only [List.length_drop, List.length_cons] at hl ⊢; omega)
        (by simp only [List.length_drop, List.length_cons] at h0 ⊢; omega),
      List.length_drop, c33trim_add8 base _ hge]

theorem c33trim_mem_beyond (n : Nat) : ∀ (s : MachineState) (base a : BitVec 64) (l : List (BitVec 8)),
    l.length = n → base.toNat + l.length < 2^64 → base.toNat + l.length ≤ a.toNat →
    (s.writeBytesAsWords base l).mem a = s.mem a := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s base a l hl hb ha
  cases l with
  | nil => rw [MachineState.writeBytesAsWords_nil]
  | cons c cs =>
    simp only [List.length_cons] at hl hb ha
    have hne : a ≠ base := by
      intro h; subst h; omega
    rw [c33trim_unfold s base _ (List.cons_ne_nil c cs)]
    by_cases h8 : cs.length + 1 ≤ 8
    · rw [List.drop_eq_nil_of_le (by simp only [List.length_cons]; omega), MachineState.writeBytesAsWords_nil]
      simp [MachineState.setMem, hne]
    · have hb8 : (base + 8).toNat = base.toNat + 8 := by
        rw [BitVec.toNat_add, show (8 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
      rw [ih (n - 8) (by omega) (s.setMem base (bytesToWordLE ((c :: cs).take 8))) (base + 8) a ((c :: cs).drop 8)
        (by simp only [List.length_drop, List.length_cons]; omega)
        (by rw [hb8]; simp only [List.length_drop, List.length_cons]; omega)
        (by rw [hb8]; simp only [List.length_drop, List.length_cons]; omega)]
      simp [MachineState.setMem, hne]

theorem c33trim_setMem_self (s : MachineState) (a : BitVec 64) : s.setMem a (s.mem a) = s := by
  have h : (fun a' => if a' == a then s.mem a else s.mem a') = s.mem := by
    funext a'
    by_cases e : a' = a
    · subst e; simp
    · simp [e]
  unfold MachineState.setMem
  rw [h]

theorem c33trim_wbaw15 (s : MachineState) (base : BitVec 64) (T : List (BitVec 8))
    (h1 : T.length % 8 = 1) (hb : base.toNat + T.length + 7 < 2^64)
    (hz : s.mem (base + BitVec.ofNat 64 (T.length + 7)) = 0) :
    s.writeBytesAsWords base (T ++ List.replicate 15 0#8) = s.writeBytesAsWords base T := by
  have hsplit : T ++ List.replicate 15 0#8 = (T ++ List.replicate 7 0#8) ++ List.replicate 8 0#8 := by
    rw [List.append_assoc]; rfl
  rw [hsplit, c33trim_wbaw_zero _ s base _ rfl (by simp only [List.length_append, List.length_replicate]; omega),
    c33trim_pad _ s base T 7 rfl (by omega) (by omega), List.length_append, List.length_replicate]
  have hm : (s.writeBytesAsWords base T).mem (base + BitVec.ofNat 64 (T.length + 7)) = 0 := by
    rw [c33trim_mem_beyond _ s base _ T rfl (by omega) ?_]
    · exact hz
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : T.length + 7 < 2^64),
        Nat.mod_eq_of_lt (by omega)]
      omega
  calc (s.writeBytesAsWords base T).setMem (base + BitVec.ofNat 64 (T.length + 7)) 0
      = (s.writeBytesAsWords base T).setMem (base + BitVec.ofNat 64 (T.length + 7))
          ((s.writeBytesAsWords base T).mem (base + BitVec.ofNat 64 (T.length + 7))) := by rw [hm]
    _ = s.writeBytesAsWords base T := c33trim_setMem_self _ _

theorem c33trim_execute_congr {a b : Image} (h : a.code = b.code) :
    Riscv.execute a = Riscv.execute b := by
  have hf : ∀ st, Riscv.fetch a st = Riscv.fetch b st := by
    intro st; simp only [Riscv.fetch, h]
  funext n
  induction n with
  | zero => funext st; rfl
  | succ n ih => funext st; simp only [Riscv.execute, hf, ih]

end C33Trim


theorem c33trim_getD_toList (a : Array Nat) (i : Nat) : a.getD i 0 = a.toList.getD i 0 := by
  rw [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, Array.getElem?_toList]

theorem c33trim_signTail : ((List.range 15).map (439921 + ·)).map (fun i =>
    (BitVec.ofNat 8 ((signDataChunks.getD (i / (2048 / 8)) 0) >>> (8 * (i % (2048 / 8)))) : BitVec 8)) =
    List.replicate 15 0#8 := by
  simp only [c33trim_getD_toList, signDataChunks, Array.toList_append]
  decide +kernel

theorem c33trim_verifyTail : ((List.range 15).map (439985 + ·)).map (fun i =>
    (BitVec.ofNat 8 ((verifyDataChunks.getD (i / (2048 / 8)) 0) >>> (8 * (i % (2048 / 8)))) : BitVec 8)) =
    List.replicate 15 0#8 := by
  simp only [c33trim_getD_toList, verifyDataChunks, Array.toList_append]
  decide +kernel
/-- Certify a trimmed section once, like `Literals.certifiedWords`, so that no defeq check (elaborator or
kernel) can unfold the 440 KB byte list. -/
private opaque c33trim_certified (count : Nat) (chunks : Array Nat) :
    { values : List (BitVec 8) // values = sectionWords 8 count chunks ∧ values.length = count } :=
  ⟨sectionWords 8 count chunks, rfl, sectionLength 8 count chunks⟩

def signDataT : List (BitVec 8) := (c33trim_certified 439921 signDataChunks).1

theorem signDataT_literal : signDataT = sectionWords 8 439921 signDataChunks :=
  (c33trim_certified 439921 signDataChunks).2.1

theorem signDataT_length : signDataT.length = 439921 := (c33trim_certified 439921 signDataChunks).2.2

theorem signData_eq_trim : signData = signDataT ++ List.replicate 15 0#8 := by
  rw [signData_literal, signDataT_literal, sectionWords, sectionWords, show (439936 : Nat) = 439921 + 15 from rfl,
    List.range_add, List.map_append]
  rw [c33trim_signTail]

attribute [irreducible] signDataT

def signImageT : Image := ⟨signCode, signDataT⟩

theorem signT_byteSize : signImageT.byteSize = 453237 :=
  imageSize signImageT 3329 439921 signCode_length signDataT_length

theorem signT_dataBase : dataBase signImageT = 16337280 :=
  imageBase signImageT 439921 signDataT_length

theorem c33trim_load_sign :
    initialMachine.writeBytesAsWords (.ofNat 64 (dataBase signImageT)) signImageT.data =
      initialMachine.writeBytesAsWords (.ofNat 64 (dataBase signImage)) signImage.data := by
  rw [signT_dataBase, sign_dataBase]
  show initialMachine.writeBytesAsWords _ signDataT = initialMachine.writeBytesAsWords _ signData
  rw [signData_eq_trim]
  exact (c33trim_wbaw15 _ _ signDataT (by rw [signDataT_length]) (by rw [signDataT_length]; decide) rfl).symm

def verifyDataT : List (BitVec 8) := (c33trim_certified 439985 verifyDataChunks).1

theorem verifyDataT_literal : verifyDataT = sectionWords 8 439985 verifyDataChunks :=
  (c33trim_certified 439985 verifyDataChunks).2.1

theorem verifyDataT_length : verifyDataT.length = 439985 := (c33trim_certified 439985 verifyDataChunks).2.2

theorem verifyData_eq_trim : verifyData = verifyDataT ++ List.replicate 15 0#8 := by
  rw [verifyData_literal, verifyDataT_literal, sectionWords, sectionWords, show (440000 : Nat) = 439985 + 15 from rfl,
    List.range_add, List.map_append]
  rw [c33trim_verifyTail]

attribute [irreducible] verifyDataT

def verifyImageT : Image := ⟨verifyCode, verifyDataT⟩

theorem verifyT_byteSize : verifyImageT.byteSize = 449489 :=
  imageSize verifyImageT 2376 439985 verifyCode_length verifyDataT_length

theorem verifyT_dataBase : dataBase verifyImageT = 16337216 :=
  imageBase verifyImageT 439985 verifyDataT_length

theorem c33trim_load_verify :
    initialMachine.writeBytesAsWords (.ofNat 64 (dataBase verifyImageT)) verifyImageT.data =
      initialMachine.writeBytesAsWords (.ofNat 64 (dataBase verifyImage)) verifyData := by
  rw [verifyT_dataBase, verify_dataBase]
  show initialMachine.writeBytesAsWords _ verifyDataT = initialMachine.writeBytesAsWords _ verifyData
  rw [verifyData_eq_trim]
  exact (c33trim_wbaw15 _ _ verifyDataT (by rw [verifyDataT_length]) (by rw [verifyDataT_length]; decide) rfl).symm

/-- The submitted images: sign and verify carry their data without its last 15 (zero) bytes. -/
def images : Program → Image
  | .keygen => keygenImage
  | .sign => signImageT
  | .verify => verifyImageT

def submission : Submission :=
  { sizes := ⟨2833⟩, layout := ⟨48, 0, 32, 80⟩, image := images }

theorem c33trim_execute_sign : Riscv.execute (submission.image .sign) = Riscv.execute signImage :=
  c33trim_execute_congr rfl

theorem c33trim_execute_verify : Riscv.execute (submission.image .verify) = Riscv.execute verifyImage :=
  c33trim_execute_congr rfl

theorem signatureBytes : submission.sizes.signature = 2833 := rfl
theorem layout_offsets : submission.layout =
    { message := 48, secretKey := 0, publicKey := 32, signature := 80 } := rfl

theorem algorithmBytes : (submission.image .keygen).byteSize +
    (submission.image .sign).byteSize + (submission.image .verify).byteSize = 906942 :=
  totalSize keygenImage signImageT verifyImageT 4216 453237 449489 keygen_byteSize signT_byteSize verifyT_byteSize

theorem cycleCeiling : submission.sizes.signature * VERIFICATION_CYCLES_PER_BYTE = 566600 := rfl
theorem compressionCeiling :
    submission.sizes.signature * VERIFICATION_COMPRESSIONS_PER_BYTE_NUMERATOR /
      VERIFICATION_COMPRESSIONS_PER_BYTE_DENOMINATOR = 2323 := rfl

private def memoryConditions (base : Nat) : Prop :=
  (∀ buffer ∈ layoutBuffers ⟨48, 0, 32, 80⟩ ⟨2833⟩,
    buffer.1 % 8 = 0 ∧ buffer.1 + buffer.2 ≤ base) ∧
  (layoutBuffers ⟨48, 0, 32, 80⟩ ⟨2833⟩).Pairwise DisjointBuffers

private instance (base : Nat) : Decidable (memoryConditions base) := by
  unfold memoryConditions
  infer_instance

private theorem validAt (im : Image) (size base : Nat)
    (hs : im.byteSize = size) (hb : dataBase im = base) (hsize : size < MAX_PROGRAM_BYTES)
    (hm : memoryConditions base) : im.Valid ⟨2833⟩ ⟨48, 0, 32, 80⟩ := by
  constructor
  · rw [hs]
    exact hsize
  · unfold LayoutValid
    rw [hb]
    exact hm

theorem admission : submission.Admission := by
  constructor
  · decide
  · intro program
    cases program with
    | keygen => exact validAt keygenImage 4216 16776256 keygen_byteSize keygen_dataBase (by decide) (by decide)
    | sign => exact validAt signImageT 453237 16337280 signT_byteSize signT_dataBase (by decide) (by decide)
    | verify => exact validAt verifyImageT 449489 16337216 verifyT_byteSize verifyT_dataBase (by decide) (by decide)

end ShrincsGolfCandidate.Caps2833
