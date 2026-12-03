import ShrincsGolfCandidate.V1.Images
import ShrincsGolfCandidate.V1.Spec
import ShrincsGolfCandidate.V1.RvTactic

namespace ShrincsGolfCandidate.V1.SignCommon
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp Rv

/-- Resource charges for a prefix ending before the next instruction. -/
structure Cost where
  steps : Nat
  cycles : Nat
  blocks : Nat
  calls : Nat

def Cost.add (a b : Cost) : Cost :=
  ⟨a.steps + b.steps, a.cycles + b.cycles, a.blocks + b.blocks, a.calls + b.calls⟩

/-- The state and resource changes of an execution prefix with a fixed hash. -/
structure Segment (h : Hash) (s t : MachineState) (c : Cost) : Prop where
  eval (fuel : Nat) :
    evalWithAnswerFn h (execute Images.signImage (fuel + c.steps) s) =
      (evalWithAnswerFn h (execute Images.signImage fuel t)).charge c.cycles c.blocks
  calls (fuel : Nat) :
    Spec.hashCalls h (execute Images.signImage (fuel + c.steps) s) =
      c.calls + Spec.hashCalls h (execute Images.signImage fuel t)

theorem Segment.ordinary (h : Hash) {s t : MachineState} {k c : Nat}
    (hs : Steps Images.signImage s k c t) : Segment h s t ⟨k, c, 0, 0⟩ := by
  constructor <;> intro fuel <;> dsimp only <;> rw [hs.execute]
  · simp [map_eq_bind_pure_comp, evalWithAnswerFn_bind]
  · simp [map_eq_bind_pure_comp, Spec.hashCalls_bind, Spec.hashCalls_pure]

theorem Segment.trans {h : Hash} {s t u : MachineState} {a b : Cost}
    (ha : Segment h s t a) (hb : Segment h t u b) : Segment h s u (a.add b) := by
  constructor <;> intro fuel
  · change evalWithAnswerFn h (execute Images.signImage (fuel + (a.steps + b.steps)) s) = _
    rw [show fuel + (a.steps + b.steps) = fuel + b.steps + a.steps by omega, ha.eval, hb.eval,
      charge_charge]
    rfl
  · change Spec.hashCalls h (execute Images.signImage (fuel + (a.steps + b.steps)) s) = _
    rw [show fuel + (a.steps + b.steps) = fuel + b.steps + a.steps by omega, ha.calls, hb.calls]
    exact (Nat.add_assoc _ _ _).symm

theorem Segment.hash (h : Hash) {s : MachineState} {q : Query}
    (hf : fetch Images.signImage s = some (.base .ECALL))
    (hr : s.getReg .x5 = 0) (hv : hashArgumentsValid s = true)
    (hq : hashInput s = q) :
    Segment h s (writeHash s (h q)) ⟨1, ORACLE_QUERY_RISCV_CYCLES * q.blocks, q.blocks, 1⟩ := by
  constructor <;> intro fuel <;> dsimp only <;> rw [execute_hash fuel hf hr hv, hq]
  · change evalWithAnswerFn h (Spec.queryH q >>= _) = _
    simp [map_eq_bind_pure_comp, evalWithAnswerFn_bind]
  · change Spec.hashCalls h (Spec.queryH q >>= _) = _
    simp [map_eq_bind_pure_comp, Spec.hashCalls_bind, Spec.hashCalls_queryH, Spec.hashCalls_pure]

theorem execute_halt {s : MachineState} (fuel : Nat)
    (hf : fetch Images.signImage s = some (.base .ECALL)) (hr : s.getReg .x5 = 1) :
    execute Images.signImage (fuel + 1) s =
      pure ⟨if s.getReg .x10 = 0 then .success else .failure, s, 1, 0⟩ := by
  simp [execute, hf, hr]

/-- Properties of memory that record values at byte addresses. -/
def MemWord (s : MachineState) (addr : Nat) (w : Word) : Prop :=
  s.getMem (BitVec.ofNat 64 addr) = w

def MemNode (s : MachineState) (addr : Nat) (n : Requests.Node) : Prop :=
  MemWord s addr n.1 ∧ MemWord s (addr + 8) n.2

theorem fetch_of_pc (image : Image) {s t : MachineState} (h : s.pc = t.pc) :
    fetch image s = fetch image t := by simp only [fetch, h]

/-- Fixed hash-buffer registers during the signing loops. -/
def hashBases : SymState :=
  { SymState.init with regs := (RegFile.init.set .x8 (.c 0x2000)).set .x9 (.c 0x2200) }

theorem hashBases_toState (s : MachineState) (pc : Word)
    (h₈ : s.getReg .x8 = 0x2000) (h₉ : s.getReg .x9 = 0x2200) :
    hashBases.toState s pc = s.setPC pc := by
  apply MachineState.ext' <;> try rfl
  funext r
  cases r
  all_goals first | rfl | exact h₈.symm | exact h₉.symm

theorem setPC_self (s : MachineState) : s.setPC s.pc = s := by cases s; rfl

/-- Use a checked block from a state whose PC is its entry address. -/
theorem blockSteps {cfg : Config} {start stop : Word} {fuel : Nat} {r : Result}
    (checked : pathRun cfg Images.signImage stop fuel start SymState.init = some r)
    {s : MachineState} (hpc : s.pc = start) (hm : r.obligs s) :
    Steps Images.signImage s r.steps r.cycles (r.toState s) := by
  have hs := (pathRun_sound cfg Images.signImage stop s _ _ _ _ checked
    ((Oblig.all_iff s _).mp hm)).1
  rwa [← hpc, SymState.init_toState] at hs

private def bufferNat (s : MachineState) (a n : Nat) : Nat :=
  ∑ i ∈ Finset.range n, (s.getByte (BitVec.ofNat 64 (a + i))).toNat * 2 ^ (8 * i)

private theorem bufferNat_lt (s : MachineState) (a n : Nat) :
    bufferNat s a n < 2 ^ (8 * n) := by
  induction n with
  | zero => simp [bufferNat]
  | succ n ih =>
    let b := s.getByte (BitVec.ofNat 64 (a + n))
    have hb : b.toNat + 1 ≤ 2 ^ 8 := b.isLt
    have hpow : 2 ^ (8 * (n + 1)) = 2 ^ 8 * 2 ^ (8 * n) := by
      rw [← pow_add]; congr 1; omega
    unfold bufferNat at ih ⊢
    rw [Finset.sum_range_succ, hpow]
    change _ + b.toNat * _ < _
    calc
      _ < 2 ^ (8 * n) + b.toNat * 2 ^ (8 * n) := Nat.add_lt_add_right ih _
      _ = (b.toNat + 1) * 2 ^ (8 * n) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hb

private theorem bufferNat_split (s : MachineState) (a m n : Nat) :
    bufferNat s a (m + n) = bufferNat s a m + bufferNat s (a + m) n * 2 ^ (8 * m) := by
  induction n with
  | zero => simp [bufferNat]
  | succ n ih =>
    have hpow : 2 ^ (8 * (m + n)) = 2 ^ (8 * n) * 2 ^ (8 * m) := by
      rw [← pow_add]; congr 1; omega
    unfold bufferNat at ih ⊢
    rw [Nat.add_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ, hpow, Nat.add_assoc a]
    ring

private theorem readBuffer_toNat (s : MachineState) (a n : Nat) :
    (readBuffer s a n).toNat = bufferNat s a n := by
  exact BitVec.toNat_ofNat _ _ |>.trans (Nat.mod_eq_of_lt (bufferNat_lt s a n))

theorem readBuffer_extract (s : MachineState) (a n j w : Nat) (hj : j + w ≤ n) :
    (readBuffer s a n).extractLsb' (8 * j) (8 * w) = readBuffer s (a + j) w := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, readBuffer_toNat, Nat.shiftRight_eq_div_pow, readBuffer_toNat]
  have h1 : j + (n - j) = n := by omega
  have h2 : w + (n - j - w) = n - j := by omega
  conv_lhs =>
    rw [← h1, bufferNat_split, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt (bufferNat_lt s a j), Nat.zero_add, ← h2, bufferNat_split,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (bufferNat_lt s (a + j) w)]

theorem readBuffer_byte (s : MachineState) (a n i : Nat) (hi : i < n) :
    (readBuffer s a n).extractLsb' (8 * i) 8 = s.getByte (BitVec.ofNat 64 (a + i)) := by
  rw [readBuffer_extract s a n i 1 hi]
  apply BitVec.eq_of_toNat_eq
  rw [readBuffer_toNat]
  simp [bufferNat]

/-- Equality of buffers follows from equality of their byte slices. -/
theorem buffer_ext {n : Nat} {a b : Bytes n}
    (he : ∀ i < n, a.extractLsb' (8 * i) 8 = b.extractLsb' (8 * i) 8) : a = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hdiv : i / 8 < n := by omega
  have hmod : i % 8 < 8 := by omega
  have hind : 8 * (i / 8) + i % 8 = i := by omega
  have hb := congrArg (fun z : Byte => z.getLsbD (i % 8)) (he _ hdiv)
  simpa [BitVec.getLsbD_extractLsb', hmod, hind, Nat.add_comm] using hb

theorem extract_nested {n : Nat} (b : BitVec n) (a w j k : Nat) (hj : j + k ≤ w) :
    (b.extractLsb' a w).extractLsb' j k = b.extractLsb' (a + j) k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hw : j + i < w := by omega
  simp [hi, hw, Nat.add_comm, Nat.add_left_comm]

theorem getByte_at_word (s : MachineState) (a j : Nat)
    (ha : a % 8 = 0) (hj : j < 8) (hb : a + 8 ≤ 2 ^ 64) :
    s.getByte (BitVec.ofNat 64 (a + j)) =
      (s.getMem (BitVec.ofNat 64 a)).extractLsb' (8 * j) 8 := by
  have hNat : (BitVec.ofNat 64 (a + j)).toNat = a + j := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hmod : byteOffset (BitVec.ofNat 64 (a + j)) = j := by
    rw [byteOffset_eq, hNat]
    omega
  have halign : alignToDword (BitVec.ofNat 64 (a + j)) = BitVec.ofNat 64 a := by
    apply BitVec.eq_of_toNat_eq
    have hlt : a < 2 ^ 64 := by omega
    rw [alignToDword_toNat, hNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    omega
  change extractByte (s.getMem (alignToDword _)) (byteOffset _) = _
  rw [halign, hmod]
  apply BitVec.eq_of_toNat_eq
  simp [extractByte, BitVec.extractLsb'_toNat, BitVec.truncate_eq_setWidth, Nat.mul_comm]

theorem readBuffer_word (s : MachineState) (a : Nat) (ha : a % 8 = 0) (hb : a + 8 ≤ 2 ^ 64) :
    readBuffer s a 8 = s.getMem (BitVec.ofNat 64 a) := by
  apply buffer_ext
  intro j hj
  rw [readBuffer_byte s a 8 j hj, getByte_at_word s a j ha hj hb]

theorem readBuffer_packWords {m : Nat} (s : MachineState) (a : Nat) (f : Fin m → Word)
    (ha : a % 8 = 0) (hb : a + 8 * m ≤ 2 ^ 64)
    (hm : ∀ i : Fin m, MemWord s (a + 8 * i.val) (f i)) :
    readBuffer s a (8 * m) = Requests.packWords m f := by
  apply buffer_ext
  intro i hi
  let j : Fin m := ⟨i / 8, by omega⟩
  have hdiv : 8 * j.val + i % 8 = i := by dsimp [j]; omega
  have hword := Requests.unpackWord_packWords f j
  unfold Requests.unpackWord at hword
  have hc := congrArg (fun w : Word => w.extractLsb' (8 * (i % 8)) 8) hword
  rw [extract_nested _ _ _ _ _ (by omega)] at hc
  rw [show 64 * j.val + 8 * (i % 8) = 8 * i by omega] at hc
  rw [hc, readBuffer_byte s a _ i hi, show a + i = (a + 8 * j.val) + i % 8 by omega]
  have hw : a + 8 * j.val + 8 ≤ 2 ^ 64 := by dsimp [j]; omega
  rw [getByte_at_word s _ _ (by omega) (by omega) hw, hm j]

/-- Word and counter slices determine the signature. The proof stays polymorphic in the
buffer length, so bit arithmetic never normalizes the full signature modulus. -/
theorem wordCounter_ext {n p q : Nat} {a b : Bytes n} (hn : n = 8 * p + 2 * q)
    (hw : ∀ i < p, a.extractLsb' (64 * i) 64 = b.extractLsb' (64 * i) 64)
    (hc : ∀ i < q, a.extractLsb' (8 * (8 * p + 2 * i)) 16 =
      b.extractLsb' (8 * (8 * p + 2 * i)) 16) : a = b := by
  apply buffer_ext
  intro i hi
  by_cases hp : i < 8 * p
  · have hh := congrArg (fun w : Word => w.extractLsb' (8 * (i % 8)) 8)
      (hw (i / 8) (by omega))
    rw [extract_nested _ _ _ _ _ (by omega), extract_nested _ _ _ _ _ (by omega),
      show 64 * (i / 8) + 8 * (i % 8) = 8 * i by omega] at hh
    exact hh
  · let off := i - 8 * p
    have hh := congrArg (fun w : BitVec 16 => w.extractLsb' (8 * (off % 2)) 8)
      (hc (off / 2) (by dsimp [off]; omega))
    rw [extract_nested _ _ _ _ _ (by omega), extract_nested _ _ _ _ _ (by omega),
      show 8 * (8 * p + 2 * (off / 2)) + 8 * (off % 2) = 8 * i by dsimp [off]; omega] at hh
    exact hh

theorem readBuffer_extract_word (s : MachineState) (a n i : Nat)
    (hi : 8 * i + 8 ≤ n) :
    (readBuffer s a n).extractLsb' (64 * i) 64 = readBuffer s (a + 8 * i) 8 := by
  rw [show 64 * i = 8 * (8 * i) by omega]
  exact readBuffer_extract s a n (8 * i) 8 hi

/-- Connect the signature wire format to word-sized and halfword-sized buffer reads. -/
theorem readSignature (s : MachineState) (sig : Spec.Sig)
    (hw : ∀ i : Fin 608, MemWord s (128 + 8 * i.val) (Spec.sigWord sig i))
    (hc : ∀ l : Fin 5, readBuffer s (4992 + 2 * l.val) 2 = (sig.layers l).ctr) :
    readBuffer s 128 4874 = Spec.encodeSig sig := by
  refine wordCounter_ext (p := 608) (q := 5) (by decide) ?_ ?_
  · intro j hj
    let j' : Fin 608 := ⟨j, hj⟩
    have hbound : 8 * j + 8 ≤ 4874 := by omega
    have ha : (128 + 8 * j) % 8 = 0 := by omega
    have hb : 128 + 8 * j + 8 ≤ 2 ^ 64 := by omega
    rw [readBuffer_extract_word s 128 4874 j hbound, readBuffer_word s _ ha hb]
    have h := hw j'
    have h' := Spec.extract_encodeSig_word sig j'
    exact h.trans h'.symm
  · intro l hl
    let l' : Fin 5 := ⟨l, hl⟩
    have hbound : 4864 + 2 * l + 2 ≤ 4874 := by omega
    have ha : 128 + (4864 + 2 * l) = 4992 + 2 * l := by omega
    rw [readBuffer_extract s 128 4874 (4864 + 2 * l) 2 hbound, ha]
    exact (hc l').trans (Spec.extract_encodeSig_ctr sig l').symm

theorem hashInput_one {s : MachineState} {a : Nat}
    (h₁₀ : s.getReg .x10 = BitVec.ofNat 64 a) (h₁₁ : s.getReg .x11 = 64)
    (ha : a % 8 = 0) (hb : a + 64 ≤ 2 ^ 64)
    (words : Fin 8 → Word) (hm : ∀ i, MemWord s (a + 8 * i.val) (words i)) :
    hashInput s = ⟨0, Requests.packWords 8 words⟩ := by
  have ha' : (BitVec.ofNat 64 a).toNat = a :=
    BitVec.toNat_ofNat _ _ |>.trans (Nat.mod_eq_of_lt (by omega))
  unfold hashInput
  rw [h₁₀, h₁₁, ha']
  change (⟨0, readBuffer s a (8 * 8)⟩ : Query) = _
  rw [readBuffer_packWords s a words ha hb hm]

theorem hashArgumentsValid_one {s : MachineState} {out : Word}
    (h₁₀ : s.getReg .x10 = 0x2000#64) (h₁₁ : s.getReg .x11 = 64#64)
    (h₁₂ : s.getReg .x12 = out)
    (ha : out.toNat % 8 = 0) (hb : out.toNat + 32 ≤ MEMORY_BYTES) :
    hashArgumentsValid s = true := by
  simp [hashArgumentsValid, h₁₀, h₁₁, h₁₂, ha, rangeValid, MEMORY_BYTES]
  unfold MEMORY_BYTES at hb
  omega

@[simp] theorem writeHash_getReg (s : MachineState) (a : BitVec 256) (r : Reg) :
    (writeHash s a).getReg r = s.getReg r := by
  change (s.writeWords (s.getReg .x12)
    [a.extractLsb' 0 64, a.extractLsb' 64 64,
      a.extractLsb' 128 64, a.extractLsb' 192 64]).getReg r = s.getReg r
  exact MachineState.getReg_writeWords

@[simp] theorem writeHash_pc (s : MachineState) (a : BitVec 256) :
    (writeHash s a).pc = s.pc + 4 := rfl

theorem writeHash_getMem (s : MachineState) (a : BitVec 256) (addr : Word) :
    (writeHash s a).getMem addr =
      if addr = s.getReg .x12 + 24 then a.extractLsb' 192 64
      else if addr = s.getReg .x12 + 16 then a.extractLsb' 128 64
      else if addr = s.getReg .x12 + 8 then a.extractLsb' 64 64
      else if addr = s.getReg .x12 then a.extractLsb' 0 64
      else s.getMem addr := by
  rw [writeHash, MachineState.getMem_setPC]
  simp only [MachineState.writeWords.eq_1, MachineState.writeWords.eq_2,
    MachineState.getMem, MachineState.setMem, add_assoc, beq_iff_eq,
    show (8 : Word) + 8 = 16 by decide, show (16 : Word) + 8 = 24 by decide]


theorem headerField_toNat (low field : Word) (shift : Nat)
    (hlo : low.toNat < 2 ^ shift) (hhi : field.toNat * 2 ^ shift < 2 ^ 64) :
    (low ||| (field <<< shift)).toNat = low.toNat + field.toNat * 2 ^ shift := by
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hhi,
    Nat.or_comm, Nat.mul_comm field.toNat, ← Nat.two_pow_add_eq_or_of_lt hlo, Nat.add_comm]

theorem word_ne_of_toNat_lt {a b : Word} (h : a.toNat < b.toNat) : a ≠ b :=
  fun hab => (Nat.lt_irrefl _) (hab ▸ h)

theorem word_ne_of_toNat_gt {a b : Word} (h : b.toNat < a.toNat) : a ≠ b :=
  Ne.symm (word_ne_of_toNat_lt h)

theorem hashBasesSteps {cfg : Config} {start stop : Word} {fuel : Nat} {r : Result}
    (checked : pathRun cfg Images.signImage stop fuel start hashBases = some r)
    {s : MachineState} (hpc : s.pc = start)
    (h₈ : s.getReg .x8 = 0x2000) (h₉ : s.getReg .x9 = 0x2200) (hm : r.obligs s) :
    Steps Images.signImage s r.steps r.cycles (r.toState s) := by
  have hs := (pathRun_sound cfg Images.signImage stop s _ _ _ _ checked
    ((Oblig.all_iff s _).mp hm)).1
  rwa [hashBases_toState s _ h₈ h₉, ← hpc, setPC_self] at hs

theorem blocks_ecall {cfg : Config} {stop start : Word} {fuel : Nat} {σ : SymState} {r : Result}
    (checked : pathRun cfg Images.signImage stop fuel start σ = some r)
    (s : MachineState) (ho : r.obligs s) (he : r.stop = .ecall) :
    fetch Images.signImage (r.toState s) = some (.base .ECALL) :=
  (pathRun_sound cfg _ stop s _ _ _ _ checked ((Oblig.all_iff s _).mp ho)).2.2 he

private def loadChunk (b : Bytes 32) (off : Nat) : List Byte :=
  (List.range 8).map fun i => b.extractLsb' (8 * (off + i)) 8

private theorem loadChunk_length (b : Bytes 32) (off : Nat) :
    (loadChunk b off).length = 8 := by simp [loadChunk]

private theorem loadChunk_word (b : Bytes 32) (off : Nat) :
    bytesToWordLE (loadChunk b off) = b.extractLsb' (8 * off) 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  interval_cases i <;>
    simp [loadChunk, bytesToWordLE, Nat.mul_add, Nat.add_assoc]

private theorem writeBytes_chunk (s : MachineState) (addr : Word)
    (chunk rest : List Byte) (hc : chunk.length = 8) :
    s.writeBytesAsWords addr (chunk ++ rest) =
      (s.setMem addr (bytesToWordLE chunk)).writeBytesAsWords (addr + 8) rest := by
  have ht : (chunk ++ rest).take 8 = chunk := by rw [← hc, List.take_left]
  have hd : (chunk ++ rest).drop 8 = rest := by rw [← hc, List.drop_left]
  cases chunk with
  | nil => contradiction
  | cons a as =>
    rw [List.cons_append] at ht hd ⊢
    rw [MachineState.writeBytesAsWords.eq_2, ht, hd]

theorem writeBytes32 (s : MachineState) (a : Word) (b : Bytes 32) :
    s.writeBytesAsWords a (bytes b) = s.writeWords a
      [b.extractLsb' 0 64, b.extractLsb' 64 64, b.extractLsb' 128 64, b.extractLsb' 192 64] := by
  have hh : bytes b = loadChunk b 0 ++ loadChunk b 8 ++ loadChunk b 16 ++ loadChunk b 24 := by
    rfl
  rw [hh]
  simp only [List.append_assoc]
  have hlast : loadChunk b 24 = loadChunk b 24 ++ [] := (List.append_nil _).symm
  rw [writeBytes_chunk _ _ _ _ (loadChunk_length b 0),
    writeBytes_chunk _ _ _ _ (loadChunk_length b 8),
    writeBytes_chunk _ _ _ _ (loadChunk_length b 16), hlast,
    writeBytes_chunk _ _ _ _ (loadChunk_length b 24), MachineState.writeBytesAsWords.eq_1]
  simp only [loadChunk_word, MachineState.writeWords.eq_2, MachineState.writeWords.eq_1,
    Nat.reduceMul]

theorem initialSignState (sk : SecretKey) (msg : Message) :
    initialState Images.submission .sign (sk, msg) =
      ((initialMachine.writeWords 0
        [sk.extractLsb' 0 64, sk.extractLsb' 64 64, sk.extractLsb' 128 64, sk.extractLsb' 192 64]).writeWords 48
        [msg.extractLsb' 0 64, msg.extractLsb' 64 64, msg.extractLsb' 128 64, msg.extractLsb' 192 64]).setReg
        .x2 (BitVec.ofNat 64 (dataBase Images.signImage)) := by
  simp only [initialState, Images.submission, inputBuffers, List.foldl_cons, List.foldl_nil,
    show Images.signImage.data = [] from rfl, MachineState.writeBytesAsWords_nil, Images.layout,
    writeBytes32]
  rfl

theorem initialSignInput (sk : SecretKey) (msg : Message) :
    let s := initialState Images.submission .sign (sk, msg)
    s.pc = 0x1000 ∧ MemNode s 0 (Spec.skSeed sk) ∧ MemNode s 16 (Spec.skPrf sk) ∧
      MemWord s 48 (msg.extractLsb' 0 64) ∧ MemWord s 56 (msg.extractLsb' 64 64) ∧
      MemWord s 64 (msg.extractLsb' 128 64) ∧ MemWord s 72 (msg.extractLsb' 192 64) := by
  dsimp only
  rw [initialSignState]
  exact ⟨rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

/-- A fixed bound used for address arithmetic in the signing workspace. -/
theorem word_toNat_of_lt (n : Nat) (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := Nat.mod_eq_of_lt hn

theorem word_addNat (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) :=
  (BitVec.ofNat_add (n := 64) a b).symm

theorem word_shiftNat (n i : Nat) :
    BitVec.ofNat 64 n <<< i = BitVec.ofNat 64 (n * 2 ^ i) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_mul_mod]

theorem word_ltNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a < BitVec.ofNat 64 b ↔ a < b := by
  change (BitVec.ofNat 64 a).toNat < (BitVec.ofNat 64 b).toNat ↔ _
  rw [word_toNat_of_lt _ ha, word_toNat_of_lt _ hb]

theorem word_neNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hne : a ≠ b) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := by
  intro he
  apply hne
  simpa only [word_toNat_of_lt _ ha, word_toNat_of_lt _ hb] using congrArg BitVec.toNat he

theorem word_access {a size : Nat} (hb : a + size ≤ MEMORY_BYTES) (ha : a % size = 0) :
    accessValid (BitVec.ofNat 64 a) size = true := by
  have hw : a < 2 ^ 64 := by unfold MEMORY_BYTES at hb; omega
  simp [accessValid, rangeValid, word_toNat_of_lt _ hw, hb, ha]

/-- Word-aligned memory outside the locations modified by a fragment. -/
def Frame (s t : MachineState) (writes : Nat → Prop) : Prop :=
  ∀ a : Nat, a < 2 ^ 64 → ¬ writes a → t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a)

theorem Frame.trans {s t u : MachineState} {p : Nat → Prop}
    (h₁ : Frame s t p) (h₂ : Frame t u p) : Frame s u p :=
  fun a ha hp => (h₂ a ha hp).trans (h₁ a ha hp)

theorem Frame.weaken {s t : MachineState} {p q : Nat → Prop}
    (h : Frame s t p) (hw : ∀ a, p a → q a) : Frame s t q :=
  fun a ha hq => h a ha (fun hp => hq (hw a hp))

theorem Frame.node {s t : MachineState} {p : Nat → Prop} {a : Nat} {n : Requests.Node}
    (h : Frame s t p) (ha : a + 8 < 2 ^ 64)
    (h₀ : ¬ p a) (h₁ : ¬ p (a + 8)) (hn : MemNode s a n) : MemNode t a n :=
  ⟨(h a (by omega) h₀).trans hn.1, (h (a + 8) ha h₁).trans hn.2⟩

theorem Frame.refl (s : MachineState) (p : Nat → Prop) : Frame s s p := fun _ _ _ => rfl

theorem Segment.refl (h : Hash) (s : MachineState) : Segment h s s ⟨0, 0, 0, 0⟩ :=
  Segment.ordinary h (.refl s)

abbrev Cost.Fits (c : Cost) (steps cycles blocks calls : Nat) : Prop :=
  c.steps ≤ steps ∧ c.cycles ≤ cycles ∧ c.blocks = blocks ∧ c.calls = calls

theorem Cost.Fits.add {a b : Cost} {sa ca ba qa sb cb bb qb : Nat}
    (ha : a.Fits sa ca ba qa) (hb : b.Fits sb cb bb qb) :
    (a.add b).Fits (sa + sb) (ca + cb) (ba + bb) (qa + qb) := by
  exact ⟨Nat.add_le_add ha.1 hb.1, Nat.add_le_add ha.2.1 hb.2.1,
    congrArg₂ Nat.add ha.2.2.1 hb.2.2.1, congrArg₂ Nat.add ha.2.2.2 hb.2.2.2⟩

theorem Cost.Fits.relax {c : Cost} {s cy b q s' cy' : Nat}
    (h : c.Fits s cy b q) (hs : s ≤ s') (hc : cy ≤ cy') : c.Fits s' cy' b q :=
  ⟨h.1.trans hs, h.2.1.trans hc, h.2.2⟩

/-- A counted loop with one state invariant at its instruction boundary. -/
theorem countedLoop {n : Nat} (h : Hash) (inv : Nat → MachineState → Prop)
    (steps cycles blocks calls : Nat)
    (advance : ∀ i s, i < n → inv i s →
      ∃ t c, Segment h s t c ∧ c.Fits steps cycles blocks calls ∧ inv (i + 1) t)
    (s : MachineState) (hs : inv 0 s) :
    ∃ t c, Segment h s t c ∧
      c.Fits (steps * n) (cycles * n) (blocks * n) (calls * n) ∧ inv n t := by
  induction n with
  | zero => exact ⟨s, ⟨0, 0, 0, 0⟩, Segment.refl h s, ⟨Nat.le_refl _, Nat.le_refl _, rfl, rfl⟩, hs⟩
  | succ n ih =>
    obtain ⟨t, c, ht, hc, hinv⟩ := ih (fun i a hi => advance i a (by omega))
    obtain ⟨u, d, hu, hd, huinv⟩ := advance n t (by omega) hinv
    exact ⟨u, c.add d, ht.trans hu, by simpa only [Nat.mul_succ] using hc.add hd, huinv⟩

abbrev signSlice (pc : Word) (len : Nat) : List (BitVec 32) :=
  (Images.signImage.code.drop ((pc.toNat - 0x1000) / 4)).take len

theorem signSlice_code {pc : Word} {len : Nat}
    (h₁ : 0x1000 ≤ pc.toNat) (h₂ : pc.toNat % 4 = 0)
    (h₃ : pc.toNat + 4 * len < 2 ^ 64) :
    CodeAt Images.signImage pc (signSlice pc len) := by
  have hlen : (signSlice pc len).length ≤ len := List.length_take_le _ _
  exact ⟨h₁, h₂, by omega, List.take_prefix _ _⟩

theorem signBlockSteps {cfg : Config} {start : Word} {len : Nat} {σ : SymState} {r : Result}
    (h : symRunAux cfg (signSlice start len) start len σ = some r)
    {s : MachineState} (hcode : CodeAt Images.signImage start (signSlice start len))
    (hstate : σ.toState s start = s) (hm : r.obligs s) :
    Steps Images.signImage s r.steps r.cycles (r.toState s) := by
  simpa only [hstate] using (symRunAux_sound cfg Images.signImage s _ _ _ _ _ h hcode
    ((Oblig.all_iff s _).mp hm)).1

/-- A contiguous row of nodes in the machine's Merkle workspace. -/
def NodeRow (s : MachineState) (base count : Nat) (nodes : Nat → Requests.Node) : Prop :=
  ∀ i < count, MemNode s (base + 16 * i) (nodes i)

def FoldRow (s : MachineState) (base count pos : Nat) (children parents : Nat → Requests.Node) : Prop :=
  ∀ i < 2 * count, MemNode s (base + 16 * i) (if i < pos then parents i else children i)

theorem FoldRow.children {s : MachineState} {base count pos : Nat}
    {old new : Nat → Requests.Node} (h : FoldRow s base count pos old new) (hp : pos < count) :
    MemNode s (base + 16 * (2 * pos)) (old (2 * pos)) ∧
    MemNode s (base + 16 * (2 * pos + 1)) (old (2 * pos + 1)) := by
  constructor
  · simpa only [if_neg (by omega : ¬ 2 * pos < pos)] using h (2 * pos) (by omega)
  · simpa only [if_neg (by omega : ¬ 2 * pos + 1 < pos)] using h (2 * pos + 1) (by omega)

theorem FoldRow.next {s t : MachineState} {base count pos : Nat} {old new : Nat → Requests.Node}
    {scratch : Nat → Prop} (_hp : pos < count)
    (hb : base + 32 * count < 2 ^ 64)
    (hdisj : ∀ a, base ≤ a → a < base + 32 * count → ¬ scratch a)
    (h : FoldRow s base count pos old new)
    (hn : MemNode t (base + 16 * pos) (new pos))
    (hf : Frame s t (fun a => scratch a ∨ a = base + 16 * pos ∨ a = base + 16 * pos + 8)) :
    FoldRow t base count (pos + 1) old new := by
  intro i hi
  by_cases he : i = pos
  · subst i
    simpa only [if_pos (Nat.lt_succ_self _)] using hn
  · have hh : i < pos + 1 ↔ i < pos := by omega
    simp only [hh]
    have h₀ := hdisj (base + 16 * i) (by omega) (by omega)
    have h₁ := hdisj (base + 16 * i + 8) (by omega) (by omega)
    apply hf.node (by omega) _ _ (h i hi)
    · intro hw
      rcases hw with hw | hw | hw
      · exact h₀ hw
      · omega
      · omega
    · intro hw
      rcases hw with hw | hw | hw
      · exact h₁ hw
      · omega
      · omega

theorem FoldRow.finish {s : MachineState} {base count : Nat} {old new : Nat → Requests.Node}
    (h : FoldRow s base count count old new) : NodeRow s base count new := by
  intro i hi
  simpa only [if_pos hi] using h i (by omega)

theorem sibling_lt {i k : Nat} (hi : i < 2 ^ (k + 1)) : i ^^^ 1 < 2 ^ (k + 1) :=
  Nat.xor_lt_two_pow hi (by have hp := Nat.two_pow_pos k; rw [pow_succ]; omega)

theorem word_xor_ofNat (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a ^^^ BitVec.ofNat 64 b = BitVec.ofNat 64 (a ^^^ b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_xor, word_toNat_of_lt _ ha, word_toNat_of_lt _ hb,
    word_toNat_of_lt _ (Nat.xor_lt_two_pow ha hb)]

theorem word_ushift_ofNat (a i : Nat) (ha : a < 2 ^ 64) :
    (BitVec.ofNat 64 a >>> i) = BitVec.ofNat 64 (a / 2 ^ i) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, word_toNat_of_lt _ ha,
    word_toNat_of_lt _ (lt_of_le_of_lt (Nat.div_le_self _ _) ha), Nat.shiftRight_eq_div_pow]

end ShrincsGolfCandidate.V1.SignCommon
