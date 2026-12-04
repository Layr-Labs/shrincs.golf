import ShrincsGolfCandidate.V3.Images
import ShrincsGolfCandidate.V3.Spec
import ShrincsGolfCandidate.V3.RvTactic

namespace ShrincsGolfCandidate.V3.SignCommon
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

@[simp] theorem eval_queryH (h : Hash) (q : Query) :
    evalWithAnswerFn h (Spec.queryH q) = h q := rfl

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

def MemNode129 (s : MachineState) (a : Nat) (n : Requests.Node129) : Prop :=
  MemWord s a n.1 ∧ MemWord s (a + 8) (n.2.1.zeroExtend 64) ∧ MemWord s (a + 16) (Requests.topBit64 n.2.2)

def NodeRow129 (s : MachineState) (base count : Nat) (nodes : Nat → Requests.Node129) : Prop :=
  ∀ i < count, MemNode129 s (base + 32 * i) (nodes i)

theorem fetch_of_pc (image : Image) {s t : MachineState} (h : s.pc = t.pc) :
    fetch image s = fetch image t := by simp only [fetch, h]

/-- Fixed hash-buffer registers during the signing loops. -/
def hashBases : SymState :=
  { SymState.init with regs := (RegFile.init.set .x31 (.c 0x2000)).set .x3 (.c 0x2200) }

theorem hashBases_toState (s : MachineState) (pc : Word)
    (hin : s.getReg .x31 = 0x2000) (hout : s.getReg .x3 = 0x2200) :
    hashBases.toState s pc = s.setPC pc := by
  apply MachineState.ext' <;> try rfl
  funext r
  cases r
  all_goals first | rfl | exact hin.symm | exact hout.symm

theorem setPC_self (s : MachineState) : s.setPC s.pc = s := by cases s; rfl

theorem hashBases_toState_self (s : MachineState) {pc : Word} (hp : s.pc = pc)
    (hin : s.getReg .x31 = 0x2000) (hout : s.getReg .x3 = 0x2200) : hashBases.toState s pc = s := by
  rw [hashBases_toState s pc hin hout, ← hp, setPC_self]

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

theorem readBuffer_append (s : MachineState) (a m n : Nat) :
    readBuffer s a (m + n) =
      (readBuffer s (a + m) n ++ readBuffer s a m).cast (by omega) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_cast, BitVec.toNat_append, readBuffer_toNat, readBuffer_toNat,
    readBuffer_toNat, Nat.shiftLeft_eq, Nat.mul_comm (bufferNat s (a + m) n),
    ← Nat.two_pow_add_eq_or_of_lt (bufferNat_lt s a m)]
  simpa only [Nat.add_comm, Nat.mul_comm] using bufferNat_split s a m n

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
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ((Nat.add_lt_add_left hj a).trans_le hb)]
  have hmod : byteOffset (BitVec.ofNat 64 (a + j)) = j := by
    rw [byteOffset_eq, hNat]
    clear hb
    omega
  have halign : alignToDword (BitVec.ofNat 64 (a + j)) = BitVec.ofNat 64 a := by
    apply BitVec.eq_of_toNat_eq
    have hlt : a < 2 ^ 64 := (Nat.lt_add_of_pos_right (by decide : 0 < 8)).trans_le hb
    rw [alignToDword_toNat, hNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    clear hlt hb
    omega
  change extractByte (s.getMem (alignToDword _)) (byteOffset _) = _
  rw [halign, hmod]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [extractByte, BitVec.truncate_eq_setWidth, BitVec.getLsbD_ushiftRight, hi, Nat.mul_comm, Nat.add_comm]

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
  have hw : a + 8 * j.val + 8 ≤ 2 ^ 64 := (show a + 8 * j.val + 8 ≤ a + 8 * m by
    clear hb
    dsimp [j]
    omega).trans hb
  clear hb
  rw [getByte_at_word s _ _ (by omega) (Nat.mod_lt _ (by decide)) hw, hm j]

theorem readBuffer_extract_word (s : MachineState) (a n i : Nat)
    (hi : 8 * i + 8 ≤ n) :
    (readBuffer s a n).extractLsb' (64 * i) 64 = readBuffer s (a + 8 * i) 8 := by
  rw [show 64 * i = 8 * (8 * i) by omega]
  exact readBuffer_extract s a n (8 * i) 8 hi

/-- The stored nodes and the three packed tail words determine the 2,935 signature bytes. -/
theorem readSignature_tail56 (s : MachineState) (sig : Spec.Sig)
    (nodes : ∀ i : Fin 182, MemNode s (128 + 16 * i.val) (Spec.sigNode sig i))
    (tail0 : MemWord s 3040 (Spec.sigTailWord sig ⟨0, by decide⟩))
    (tail1 : MemWord s 3048 (Spec.sigTailWord sig ⟨1, by decide⟩))
    (tail2 : (s.getMem (BitVec.ofNat 64 3056)).extractLsb' 0 56 =
      (Spec.sigTailWord sig ⟨2, by decide⟩).extractLsb' 0 56) :
    readBuffer s 128 2935 = Spec.encodeSig sig := by
  apply buffer_ext
  intro i hi
  by_cases hlow : i < 2928
  · have hw : readBuffer s 128 (8 * 366) =
        Requests.packWords 366 (fun j : Fin 366 => Spec.sigWord sig ⟨j.val, by omega⟩) := by
      apply readBuffer_packWords s 128 _ (by decide) (by decide)
      intro j
      unfold Spec.sigWord
      dsimp only
      split
      · rename_i hlt
        let k : Fin 182 := ⟨j.val / 2, by omega⟩
        change MemWord s _ (if j.val % 2 = 1 then (Spec.sigNode sig k).2 else (Spec.sigNode sig k).1)
        split
        · rw [show 128 + 8 * j.val = 128 + 16 * k.val + 8 by dsimp [k]; omega]
          exact (nodes k).2
        · rw [show 128 + 8 * j.val = 128 + 16 * k.val by dsimp [k]; omega]
          exact (nodes k).1
      · rename_i hge
        have hj : j.val = 364 ∨ j.val = 365 := by omega
        rcases hj with hj | hj
        · simpa only [hj] using tail0
        · simpa only [hj] using tail1
    have hbyte := readBuffer_byte s 128 2935 i hi
    have hbyte' := readBuffer_byte s 128 (8 * 366) i hlow
    have hspec : (Spec.encodeSig sig).extractLsb' (8 * i) 8 =
        ((Requests.packWords 367 (Spec.sigWord sig)).extractLsb' (64 * (i / 8)) 64).extractLsb'
          (8 * (i % 8)) 8 := by
      rw [extract_nested _ _ _ _ _ (by omega), show 64 * (i / 8) + 8 * (i % 8) = 8 * i by omega]
      apply BitVec.eq_of_getLsbD_eq
      intro b hb
      simp only [Spec.encodeSig, BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and,
        Nat.zero_add, show 8 * i + b < 8 * 2935 by omega]
    have hpack : ((Requests.packWords 366 (fun j : Fin 366 => Spec.sigWord sig ⟨j.val, by omega⟩)).extractLsb'
          (64 * (i / 8)) 64).extractLsb' (8 * (i % 8)) 8 =
        ((Requests.packWords 367 (Spec.sigWord sig)).extractLsb' (64 * (i / 8)) 64).extractLsb'
          (8 * (i % 8)) 8 := by
      have hu1 := Requests.unpackWord_packWords (fun j : Fin 366 => Spec.sigWord sig ⟨j.val, by omega⟩) ⟨i / 8, by omega⟩
      have hu2 := Requests.unpackWord_packWords (Spec.sigWord sig) ⟨i / 8, by omega⟩
      unfold Requests.unpackWord at hu1 hu2
      rw [hu1, hu2]
    rw [hbyte, ← hbyte', hw, hspec, ← hpack, extract_nested _ _ _ _ _ (by omega),
      show 64 * (i / 8) + 8 * (i % 8) = 8 * i by omega]
  · have hrem : i - 2928 < 7 := by omega
    have hbyte := readBuffer_byte s 128 2935 i hi
    rw [show 128 + i = 3056 + (i - 2928) by omega,
      getByte_at_word s 3056 (i - 2928) (by decide) (by omega) (by decide)] at hbyte
    have htail := congrArg (fun w : BitVec 56 => w.extractLsb' (8 * (i - 2928)) 8) tail2
    rw [extract_nested _ _ _ _ _ (by omega), extract_nested _ _ _ _ _ (by omega), Nat.zero_add] at htail
    have hspec : (Spec.encodeSig sig).extractLsb' (8 * i) 8 =
        (Spec.sigTailWord sig ⟨2, by decide⟩).extractLsb' (8 * (i - 2928)) 8 := by
      have hu := Requests.unpackWord_packWords (Spec.sigWord sig) ⟨366, by decide⟩
      unfold Requests.unpackWord at hu
      have h366 : Spec.sigWord sig ⟨366, by decide⟩ = Spec.sigTailWord sig ⟨2, by decide⟩ := by
        simp [Spec.sigWord]
      rw [h366] at hu
      rw [← hu, extract_nested _ _ _ _ _ (by omega),
        show 64 * 366 + 8 * (i - 2928) = 8 * i by omega]
      apply BitVec.eq_of_getLsbD_eq
      intro b hb
      simp only [Spec.encodeSig, BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and,
        Nat.zero_add, show 8 * i + b < 8 * 2935 by omega]
    rw [hbyte, htail, hspec]

/-- The stored nodes and the three packed tail words determine the 2,935 signature bytes. -/
theorem readSignature (s : MachineState) (sig : Spec.Sig)
    (nodes : ∀ i : Fin 182, MemNode s (128 + 16 * i.val) (Spec.sigNode sig i))
    (tail : ∀ i : Fin 3, MemWord s (3040 + 8 * i.val) (Spec.sigTailWord sig i)) :
    readBuffer s 128 2935 = Spec.encodeSig sig :=
  readSignature_tail56 s sig nodes (tail ⟨0, by decide⟩) (tail ⟨1, by decide⟩)
    (congrArg (fun w : Word => w.extractLsb' 0 56) (tail ⟨2, by decide⟩))

theorem hashInput_one {s : MachineState} {a : Nat}
    (h₁₀ : s.getReg .x10 = BitVec.ofNat 64 a) (h₁₁ : s.getReg .x11 = 64)
    (ha : a % 8 = 0) (hb : a + 64 ≤ 2 ^ 64)
    (words : Fin 8 → Word) (hm : ∀ i, MemWord s (a + 8 * i.val) (words i)) :
    hashInput s = ⟨0, Requests.packWords 8 words⟩ := by
  have ha' : (BitVec.ofNat 64 a).toNat = a :=
    BitVec.toNat_ofNat _ _ |>.trans
      (Nat.mod_eq_of_lt ((Nat.lt_add_of_pos_right (by decide : 0 < 64)).trans_le hb))
  unfold hashInput
  rw [h₁₀, h₁₁, ha']
  change (⟨0, readBuffer s a (8 * 8)⟩ : Query) = _
  rw [readBuffer_packWords s a words ha hb hm]

theorem hashInput_six {s : MachineState}
    (h₁₀ : s.getReg .x10 = 0x2000#64) (h₁₁ : s.getReg .x11 = 384#64)
    (words : Fin 48 → Word) (hm : ∀ i, MemWord s (0x2000 + 8 * i.val) (words i)) :
    hashInput s = ⟨5, Requests.packWords 48 words⟩ := by
  unfold hashInput
  rw [h₁₀, h₁₁]
  change (⟨5, readBuffer s 0x2000 (8 * 48)⟩ : Query) = _
  rw [readBuffer_packWords s _ words (by decide) (by decide) hm]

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
    (hin : s.getReg .x31 = 0x2000) (hout : s.getReg .x3 = 0x2200) (hm : r.obligs s) :
    Steps Images.signImage s r.steps r.cycles (r.toState s) := by
  have hs := (pathRun_sound cfg Images.signImage stop s _ _ _ _ checked
    ((Oblig.all_iff s _).mp hm)).1
  rwa [hashBases_toState s _ hin hout, ← hpc, setPC_self] at hs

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
    s.pc = 0x1000 ∧ MemNode s 0 (Spec.skSeedOf sk) ∧ MemNode s 16 (Spec.skPrfOf sk) ∧
      MemWord s 48 (msg.extractLsb' 0 64) ∧ MemWord s 56 (msg.extractLsb' 64 64) ∧
      MemWord s 64 (msg.extractLsb' 128 64) ∧ MemWord s 72 (msg.extractLsb' 192 64) := by
  dsimp only
  rw [initialSignState]
  exact ⟨rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

/-- A fixed bound used for address arithmetic in the signing workspace. -/
theorem word_toNat_of_lt (n : Nat) (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := Nat.mod_eq_of_lt hn

theorem word_or_shift (a b k : Nat) (low : a < 2 ^ k) (fit : a + b * 2 ^ k < 2 ^ 64) :
    BitVec.ofNat 64 a ||| (BitVec.ofNat 64 b <<< k) = BitVec.ofNat 64 (a + b * 2 ^ k) := by
  have ha := (Nat.le_add_right a (b * 2 ^ k)).trans_lt fit
  have hs := (Nat.le_add_left (b * 2 ^ k) a).trans_lt fit
  have hb := (Nat.le_mul_of_pos_right b (Nat.two_pow_pos k)).trans_lt hs
  apply BitVec.eq_of_toNat_eq
  rw [headerField_toNat _ _ _ (by rwa [word_toNat_of_lt _ ha])
    (by rwa [word_toNat_of_lt _ hb]), word_toNat_of_lt _ ha, word_toNat_of_lt _ hb,
    word_toNat_of_lt _ fit]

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
  have hw : a < 2 ^ 64 := by exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) hb) (by decide)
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
  ⟨(h a ((Nat.le_add_right _ _).trans_lt ha) h₀).trans hn.1, (h (a + 8) ha h₁).trans hn.2⟩

theorem Frame.node129 {s t : MachineState} {p : Nat → Prop} {a : Nat} {n : Requests.Node129}
    (h : Frame s t p) (ha : a + 16 < 2 ^ 64)
    (h₀ : ¬ p a) (h₁ : ¬ p (a + 8)) (h₂ : ¬ p (a + 16)) (hn : MemNode129 s a n) :
    MemNode129 t a n :=
  ⟨(h a ((Nat.le_add_right _ _).trans_lt ha) h₀).trans hn.1,
    (h (a + 8) ((show a + 8 ≤ a + 16 by clear ha; omega).trans_lt ha) h₁).trans hn.2.1,
    (h (a + 16) ha h₂).trans hn.2.2⟩

theorem Frame.refl (s : MachineState) (p : Nat → Prop) : Frame s s p := fun _ _ _ => rfl

theorem nodeStore {s t : MachineState} {dst : Nat} {n : Requests.Node}
    (hb : dst + 8 < 2 ^ 64)
    (h : ∀ a : Word, t.getMem a =
      if a = BitVec.ofNat 64 (dst + 8) then n.2
      else if a = BitVec.ofNat 64 dst then n.1 else s.getMem a) :
    MemNode t dst n ∧ Frame s t (fun a => a = dst ∨ a = dst + 8) := by
  have hl : dst < 2 ^ 64 := (Nat.le_add_right _ _).trans_lt hb
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · change t.getMem (BitVec.ofNat 64 dst) = n.1
    rw [h, if_neg (word_neNat hl hb (Nat.ne_of_lt (Nat.lt_add_of_pos_right (by decide : 0 < 8)))), if_pos rfl]
  · change t.getMem (BitVec.ofNat 64 (dst + 8)) = n.2
    rw [h, if_pos rfl]
  · intro j hj hout
    rw [h, if_neg (word_neNat hj hb (fun e => hout (Or.inr e))),
      if_neg (word_neNat hj hl (fun e => hout (Or.inl e)))]

theorem nodeStore129 {s t : MachineState} {dst : Nat} {n : Requests.Node129}
    (hb : dst + 16 < 2 ^ 64)
    (h : ∀ a : Word, t.getMem a =
      if a = BitVec.ofNat 64 (dst + 16) then Requests.topBit64 n.2.2
      else if a = BitVec.ofNat 64 (dst + 8) then n.2.1.zeroExtend 64
      else if a = BitVec.ofNat 64 dst then n.1 else s.getMem a) :
    MemNode129 t dst n ∧ Frame s t (fun a => a = dst ∨ a = dst + 8 ∨ a = dst + 16) := by
  have h0 : dst < 2 ^ 64 := (Nat.le_add_right _ _).trans_lt hb
  have h1 : dst + 8 < 2 ^ 64 := (show dst + 8 < dst + 16 by clear h0 hb; omega).trans hb
  have neq₀₁ : dst ≠ dst + 8 := by clear h0 h1 hb; omega
  have neq₀₂ : dst ≠ dst + 16 := by clear h0 h1 hb; omega
  have neq₁₂ : dst + 8 ≠ dst + 16 := by clear h0 h1 hb; omega
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · change t.getMem (BitVec.ofNat 64 dst) = n.1
    rw [h, if_neg (word_neNat h0 hb neq₀₂), if_neg (word_neNat h0 h1 neq₀₁), if_pos rfl]
  · change t.getMem (BitVec.ofNat 64 (dst + 8)) = n.2.1.zeroExtend 64
    rw [h, if_neg (word_neNat h1 hb neq₁₂), if_pos rfl]
  · change t.getMem (BitVec.ofNat 64 (dst + 16)) = Requests.topBit64 n.2.2
    rw [h, if_pos rfl]
  · intro j hj hout
    rw [h, if_neg (word_neNat hj hb (fun e => hout (Or.inr (Or.inr e)))),
      if_neg (word_neNat hj h1 (fun e => hout (Or.inr (Or.inl e)))),
      if_neg (word_neNat hj h0 (fun e => hout (Or.inl e)))]

theorem Frame.of_result (s : MachineState) (r : Result) {writes : Nat → Prop}
    (h : ∀ p ∈ r.st.mem, writes (p.1.eval s).toNat) : Frame s (r.toState s) writes := by
  intro a ha hout
  apply Result.toState_getMem_frame
  intro p hp he
  apply hout
  rw [← word_toNat_of_lt _ ha, he]
  exact h p hp

theorem Frame.of_constant_writes (s : MachineState) (r : Result) (writes : Nat → Prop)
    [DecidablePred writes]
    (h : r.st.mem.all (fun p => p.1.base.isNone && decide (writes p.1.off.toNat)) = true) :
    Frame s (r.toState s) writes := by
  apply Frame.of_result
  intro p hp
  have hw := List.all_eq_true.mp h p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
  have hb : p.1.base = none := by cases he : p.1.base <;> simp_all
  simpa only [Addr.eval, hb] using hw.2

theorem Frame.of_hash (s : MachineState) (answer : BitVec 256) {writes : Nat → Prop}
    (h : ∀ i : Fin 4, writes ((s.getReg .x12) + BitVec.ofNat 64 (8 * i.val)).toNat) :
    Frame s (writeHash s answer) writes := by
  intro a ha hout
  rw [writeHash_getMem]
  have noWrite {b : Word} (hb : writes b.toNat) : BitVec.ofNat 64 a ≠ b := by
    intro he
    apply hout
    rw [← word_toNat_of_lt _ ha, he]
    exact hb
  have h0 := h (0 : Fin 4)
  change writes ((s.getReg .x12) + 0).toNat at h0
  rw [add_zero] at h0
  have h1 : writes (s.getReg .x12 + 8).toNat := h 1
  have h2 : writes (s.getReg .x12 + 16).toNat := h 2
  have h3 : writes (s.getReg .x12 + 24).toNat := h 3
  rw [if_neg (noWrite h3), if_neg (noWrite h2), if_neg (noWrite h1), if_neg (noWrite h0)]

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

/-- A counted loop whose charges depend on the iteration index. -/
theorem countedLoopCosts {n : Nat} (h : Hash) (inv : Nat → MachineState → Prop)
    (total step : Nat → Cost) (hz : total 0 = ⟨0, 0, 0, 0⟩)
    (hsum : ∀ i, i < n → (total i).add (step i) = total (i + 1))
    (advance : ∀ i s, i < n → inv i s →
      ∃ t c, Segment h s t c ∧ c.Fits (step i).steps (step i).cycles (step i).blocks (step i).calls ∧
        inv (i + 1) t)
    (s : MachineState) (hs : inv 0 s) :
    ∃ t c, Segment h s t c ∧ c.Fits (total n).steps (total n).cycles (total n).blocks (total n).calls ∧
      inv n t := by
  have loop (j : Nat) (hj : j ≤ n) :
      ∃ t c, Segment h s t c ∧ c.Fits (total j).steps (total j).cycles (total j).blocks (total j).calls ∧
        inv j t := by
    induction j with
    | zero =>
      refine ⟨s, ⟨0, 0, 0, 0⟩, Segment.refl h s, ?_, hs⟩
      rw [hz]
      exact ⟨le_rfl, le_rfl, rfl, rfl⟩
    | succ i ih =>
      obtain ⟨t, a, ht, ha, hi⟩ := ih (by omega)
      obtain ⟨u, b, hu, hb, hnext⟩ := advance i t (by omega) hi
      have hcost : (a.add b).Fits ((total i).add (step i)).steps ((total i).add (step i)).cycles
          ((total i).add (step i)).blocks ((total i).add (step i)).calls := ha.add hb
      rw [hsum i (by omega)] at hcost
      exact ⟨u, _, ht.trans hu, hcost, hnext⟩
  exact loop n le_rfl

/-- Execute successive trials until the first acceptance or the final permitted counter. -/
theorem grindLoop (h : Hash) (accept : Nat → Bool) (last steps cycles : Nat)
    (ready found : Nat → MachineState → Prop) (failed : MachineState → Prop)
    (trial : ∀ i s, i ≤ last → ready i s →
      ∃ t c, Segment h s t c ∧ c.Fits steps cycles 1 1 ∧
        (if accept i then found i t else if i = last then failed t else ready (i + 1) t)) :
    ∀ remaining i s, i + remaining = last → ready i s →
      let tries := Spec.findCtrSteps accept (remaining + 1) i
      ∃ t c, Segment h s t c ∧ c.Fits (steps * tries) (cycles * tries) tries tries ∧
        match Spec.findCtrAux accept (remaining + 1) i with
        | none => failed t
        | some j => found j t := by
  intro remaining
  induction remaining with
  | zero =>
    intro i s hi hs
    have hex : i = last := by simpa using hi
    subst i
    obtain ⟨t, c, ht, hc, he⟩ := trial last s le_rfl hs
    cases ha : accept last <;>
      exact ⟨t, c, ht,
        by simpa only [Spec.findCtrSteps, ha, Bool.false_eq_true, if_false, if_true,
          Nat.add_zero, Nat.mul_one] using hc,
        by simpa only [Spec.findCtrAux, ha, Bool.false_eq_true, if_false, if_true] using he⟩
  | succ remaining ih =>
    intro i s hi hs
    obtain ⟨t, c, ht, hc, he⟩ := trial i s (by omega) hs
    by_cases ha : accept i = true
    · exact ⟨t, c, ht,
        by simpa only [Spec.findCtrSteps, ha, if_true, Nat.mul_one] using hc,
        by simpa only [Spec.findCtrAux, ha, if_true] using he⟩
    · have hlast : i ≠ last := by omega
      have hinv : ready (i + 1) t := by simpa only [ha, Bool.false_eq_true, if_false, hlast] using he
      obtain ⟨u, d, hu, hd, he'⟩ := ih (i + 1) t (by omega) hinv
      refine ⟨u, c.add d, ht.trans hu, ?_, ?_⟩
      · simpa only [Spec.findCtrSteps, ha, Bool.false_eq_true, if_false, Nat.mul_add, Nat.mul_one] using hc.add hd
      · simpa only [Spec.findCtrAux, ha, Bool.false_eq_true, if_false] using he'

abbrev signSlice (pc : Word) (len : Nat) : List (BitVec 32) :=
  (Images.signImage.code.drop ((pc.toNat - 0x1000) / 4)).take len

theorem signSlice_code {pc : Word} {len : Nat}
    (h₁ : 0x1000 ≤ pc.toNat) (h₂ : pc.toNat % 4 = 0)
    (h₃ : pc.toNat + 4 * len < 2 ^ 64) :
    CodeAt Images.signImage pc (signSlice pc len) := by
  have hlen : (signSlice pc len).length ≤ len := List.length_take_le _ _
  exact ⟨h₁, h₂,
    (Nat.add_le_add_left (Nat.mul_le_mul_left 4 hlen) _).trans_lt h₃, List.take_prefix _ _⟩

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
    have hlt : base + 16 * i + 8 < base + 32 * count := by
      clear hb
      omega
    apply hf.node (hlt.trans hb) _ _ (h i hi)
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

/-- Replace adjacent child pairs by their parents in one row. -/
theorem foldMergeRow (h : Hash) (ready : Nat → MachineState → Prop) (s : MachineState)
    (base count steps cycles : Nat) (old new : Nat → Requests.Node) (scratch : Nat → Prop)
    (hbound : base + 32 * count < 2 ^ 64)
    (hdisj : ∀ a, base ≤ a → a < base + 32 * count → ¬ scratch a)
    (advance : ∀ i t, i < count → ready i t →
      MemNode t (base + 16 * (2 * i)) (old (2 * i)) →
      MemNode t (base + 16 * (2 * i + 1)) (old (2 * i + 1)) →
      ∃ u c, Segment h t u c ∧ c.Fits steps cycles 1 1 ∧ ready (i + 1) u ∧
        MemNode u (base + 16 * i) (new i) ∧
        Frame t u (fun a => scratch a ∨ a = base + 16 * i ∨ a = base + 16 * i + 8))
    (hs : ready 0 s) (hrow : NodeRow s base (2 * count) old) :
    ∃ t c, Segment h s t c ∧ c.Fits (steps * count) (cycles * count) count count ∧
      ready count t ∧ NodeRow t base count new ∧
      Frame s t (fun a => scratch a ∨ base ≤ a ∧ a < base + 16 * count) := by
  let written := fun a => scratch a ∨ base ≤ a ∧ a < base + 16 * count
  let inv := fun p t => ready p t ∧ FoldRow t base count p old new ∧ Frame s t written
  have step (i : Nat) (t : MachineState) (hi : i < count) (ht : inv i t) :
      ∃ u c, Segment h t u c ∧ c.Fits steps cycles 1 1 ∧ inv (i + 1) u := by
    obtain ⟨hl, hr⟩ := ht.2.1.children hi
    obtain ⟨u, c, hu, hc, hready, hnode, hf⟩ := advance i t hi ht.1 hl hr
    refine ⟨u, c, hu, hc, hready, ht.2.1.next hi hbound hdisj hnode hf, ht.2.2.trans (hf.weaken ?_)⟩
    intro a ha
    rcases ha with ha | ha | ha
    · exact Or.inl ha
    · exact Or.inr ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩
  have hinit : inv 0 s := by
    refine ⟨hs, ?_, Frame.refl _ _⟩
    intro i hi
    simpa only [Nat.not_lt_zero, if_false] using hrow i hi
  obtain ⟨t, c, ht, hc, hend⟩ := countedLoop h inv steps cycles 1 1 step s hinit
  exact ⟨t, c, ht, by simpa only [Nat.one_mul] using hc, hend.1, hend.2.1.finish, hend.2.2⟩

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

/-- Clearing bit 63 of the second hash output word recovers the 63-bit middle component of `loNode129`. -/
theorem hashMidWord_shift (d : BitVec 256) :
    ((d.extractLsb' 64 64) <<< 1) >>> 1 = (Requests.loNode129 d).2.1.zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Requests.loNode129, BitVec.zeroExtend, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  by_cases h63 : i < 63
  · simp [h63, hi, show 1 + i < 64 by omega]
  · have hi63 : i = 63 := by omega
    subst hi63
    simp

/-- Masking the second hash output word with `2^63 - 1` recovers the 63-bit middle component of `loNode129`. -/
theorem hashMidWord_mask (d : BitVec 256) :
    (d.extractLsb' 64 64) &&& 0x7fffffffffffffff#64 = (Requests.loNode129 d).2.1.zeroExtend 64 := by
  have hmask : (0x7fffffffffffffff#64 : BitVec 64) = (BitVec.allOnes 63).zeroExtend 64 := by decide
  rw [hmask]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Requests.loNode129, BitVec.zeroExtend, BitVec.getLsbD_and, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  by_cases h63 : i < 63
  · simp [h63]
    intro _
    exact BitVec.getElem_allOnes i h63
  · have hi63 : i = 63 := by omega
    subst hi63
    simp

/-- Fermat trit extraction via `remu 3` on the high two hash output words matches `loNode129`. -/
theorem hashTopWord (d : BitVec 256) :
    rv64_remu (rv64_remu (d.extractLsb' 128 64) 3#64 + rv64_remu (d.extractLsb' 192 64) 3#64) 3#64 =
      Requests.topBit64 (Requests.loNode129 d).2.2 := by
  apply BitVec.eq_of_toNat_eq
  have h3nat : (3#64 : Word).toNat = 3 := by decide
  have h3ne : ((3#64 : Word) == 0#64) = false := by decide
  have hr2 : (rv64_remu (d.extractLsb' 128 64) 3#64).toNat = (d.extractLsb' 128 64).toNat % 3 := by
    simp [rv64_remu, h3nat]
  have hr3 : (rv64_remu (d.extractLsb' 192 64) 3#64).toNat = (d.extractLsb' 192 64).toNat % 3 := by
    simp [rv64_remu, h3nat]
  have hsum : ((rv64_remu (d.extractLsb' 128 64) 3#64 +
      rv64_remu (d.extractLsb' 192 64) 3#64 : Word)).toNat =
      (d.extractLsb' 128 64).toNat % 3 + (d.extractLsb' 192 64).toNat % 3 := by
    rw [BitVec.toNat_add, hr2, hr3, Nat.mod_eq_of_lt]
    omega
  rw [rv64_remu, if_neg (by simp [h3ne]), BitVec.toNat_umod, h3nat, hsum,
    Requests.loNode129, Requests.tritOf, Requests.topBit64_toNat]

/-- Fermat trit extraction via `remu 3` and conditional `- 3` matches `loNode129`. -/
theorem hashTopWord_sub (d : BitVec 256) :
    let sum := rv64_remu (d.extractLsb' 128 64) 3#64 + rv64_remu (d.extractLsb' 192 64) 3#64
    (if sum < 3#64 then sum else sum - 3#64) = Requests.topBit64 (Requests.loNode129 d).2.2 := by
  dsimp only
  have h3nat : (3#64 : Word).toNat = 3 := by decide
  have hr2 : (rv64_remu (d.extractLsb' 128 64) 3#64).toNat = (d.extractLsb' 128 64).toNat % 3 := by
    simp [rv64_remu, h3nat]
  have hr3 : (rv64_remu (d.extractLsb' 192 64) 3#64).toNat = (d.extractLsb' 192 64).toNat % 3 := by
    simp [rv64_remu, h3nat]
  have hsum : (rv64_remu (d.extractLsb' 128 64) 3#64 + rv64_remu (d.extractLsb' 192 64) 3#64).toNat =
      (d.extractLsb' 128 64).toNat % 3 + (d.extractLsb' 192 64).toNat % 3 := by
    rw [BitVec.toNat_add, hr2, hr3, Nat.mod_eq_of_lt]
    omega
  apply BitVec.eq_of_toNat_eq
  rw [Requests.loNode129, Requests.topBit64_toNat]
  dsimp only [Requests.tritOf]
  split_ifs with hlt
  · have hlt' : (rv64_remu (d.extractLsb' 128 64) 3#64 +
        rv64_remu (d.extractLsb' 192 64) 3#64).toNat < 3 := by
      simpa [BitVec.lt_def, h3nat] using hlt
    rw [hsum] at hlt' ⊢
    exact (Nat.mod_eq_of_lt hlt').symm
  · have hge : 3 ≤ (rv64_remu (d.extractLsb' 128 64) 3#64 +
        rv64_remu (d.extractLsb' 192 64) 3#64).toNat := by
      rw [BitVec.lt_def, h3nat] at hlt
      omega
    have hle : (3#64 : Word) ≤ rv64_remu (d.extractLsb' 128 64) 3#64 + rv64_remu (d.extractLsb' 192 64) 3#64 :=
      BitVec.le_def.mpr (by rw [h3nat]; exact hge)
    rw [BitVec.toNat_sub_of_le hle, hsum, h3nat]
    omega

/-- `wotsTritOk` on `(w2, w3)` checks whether the Fermat trit of `d` equals `1`. -/
theorem wotsTritOk_eq_tritOf (d : BitVec 256) :
    Digits.wotsTritOk (d.extractLsb' 128 64) (d.extractLsb' 192 64) =
      decide (Requests.tritOf d = ⟨1, by decide⟩) := by
  simp [Digits.wotsTritOk, Requests.tritOf, Fin.ext_iff]

/-- `wotsTritOk` on `(w2, w3)` checks whether `topBit64 (loNode129 d).2.2 = 1#64`. -/
theorem wotsTritOk_eq_topBit (d : BitVec 256) :
    Digits.wotsTritOk (d.extractLsb' 128 64) (d.extractLsb' 192 64) =
      decide (Requests.topBit64 (Requests.loNode129 d).2.2 = 1#64) := by
  rw [wotsTritOk_eq_tritOf]
  simp only [decide_eq_decide]
  constructor
  · intro h
    change Requests.topBit64 (Requests.tritOf d) = 1#64
    rw [h]
    rfl
  · intro h
    apply Requests.topBit64_injective
    exact h

/-- Address of chain `j`'s trit word in the flat 140-trit scratch array (`0x2500 + 8 * j`). -/
def tritArrayAddr (j : Nat) : Nat := 0x2500 + 8 * j

/-- Chain `j` stores `Requests.topBit64 t` at `0x2500 + 8 * j`. -/
def MemTrit (s : MachineState) (j : Nat) (t : Fin 3) : Prop :=
  MemWord s (tritArrayAddr j) (Requests.topBit64 t)

/-- Contiguous slice of `count` trits stored at `0x2500 + 8 * (start + i)`. -/
def TritSlice (s : MachineState) (start count : Nat) (trits : Nat → Fin 3) : Prop :=
  ∀ i < count, MemTrit s (start + i) (trits i)

/-- All 140 signature chain trits stored in `0x2500 + 8 * j`. -/
def SigTrits (s : MachineState) (sig : Spec.Sig) : Prop :=
  ∀ j : Fin 140, MemTrit s j.val (Spec.sigChainTrit sig j)

theorem Frame.trit {s t : MachineState} {p : Nat → Prop} {j : Nat} {tr : Fin 3}
    (h : Frame s t p) (hj : tritArrayAddr j < 2 ^ 64) (hnp : ¬ p (tritArrayAddr j))
    (ht : MemTrit s j tr) : MemTrit t j tr :=
  (h (tritArrayAddr j) hj hnp).trans ht

theorem Frame.tritSlice {s t : MachineState} {p : Nat → Prop} {start count : Nat}
    {trits : Nat → Fin 3} (h : Frame s t p) (hb : tritArrayAddr (start + count) < 2 ^ 64)
    (hdisj : ∀ i < count, ¬ p (tritArrayAddr (start + i)))
    (hs : TritSlice s start count trits) : TritSlice t start count trits :=
  fun i hi => h.trit (lt_trans (by unfold tritArrayAddr; omega) hb) (hdisj i hi) (hs i hi)

theorem Frame.sigTrits {s t : MachineState} {p : Nat → Prop} {sig : Spec.Sig}
    (h : Frame s t p) (hdisj : ∀ j : Fin 140, ¬ p (tritArrayAddr j.val))
    (hs : SigTrits s sig) : SigTrits t sig :=
  fun j => h.trit (by unfold tritArrayAddr; have := j.isLt; omega) (hdisj j) (hs j)

/-- High word of `Spec.chainSlotNode` places `carrierBit` in bit 63 above `n.2.1`. -/
theorem chainSlotNode_hi (sig : Spec.Sig) (j : Fin 140) (n : Requests.Node129) :
    (Spec.chainSlotNode sig j n).2 =
      n.2.1.zeroExtend 64 ||| ((Spec.carrierBit sig j).zeroExtend 64 <<< 63) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Spec.chainSlotNode, BitVec.zeroExtend, BitVec.getLsbD_cast, BitVec.getLsbD_append,
    BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft,
    hi, decide_true, Bool.true_and]
  by_cases h63 : i < 63
  · simp [h63]
  · have hi63 : i = 63 := by omega
    subst hi63
    simp

/-- Grouped FTS counter (`g = 8`, `BGS_CTR_STORED_BITS = 22`) matches `ctr >>> 3`. -/
theorem grpCounterWord_fts (ctr : Nat) (hc : ctr ≤ BgsCode.BGS_GM) :
    (BitVec.ofNat BgsCode.BGS_CTR_STORED_BITS (ctr / 8)).setWidth 64 =
      BitVec.ofNat 64 (ctr / 8) := by
  have hlt : ctr / 8 < 2 ^ BgsCode.BGS_CTR_STORED_BITS := by
    unfold BgsCode.BGS_GM BgsCode.BGS_CTR_STORED_BITS at *
    omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (lt_trans hlt (by unfold BgsCode.BGS_CTR_STORED_BITS; decide))]

/-- Grouped HT counter (`g = 8`, `htCtrStoredBits l`) matches `ctr / 8`. -/
theorem grpCounterWord_ht (l : Fin 4) (ctr : Nat) (hc : ctr ≤ Digits.htGm l) :
    (BitVec.ofNat (Digits.htCtrStoredBits l) (ctr / 8)).setWidth 64 =
      BitVec.ofNat 64 (ctr / 8) := by
  have hlt : ctr / 8 < 2 ^ Digits.htCtrStoredBits l := by
    fin_cases l <;>
      simp [Digits.htGm, Digits.htCtrStoredBits, Digits.htCtrBits, Digits.htGrpShift] at hc ⊢ <;>
      omega
  have hlt64 : 2 ^ Digits.htCtrStoredBits l ≤ 2 ^ 64 := by
    fin_cases l <;> decide
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (lt_of_lt_of_le hlt hlt64)]

theorem hashOutputFrame (s : MachineState) (answer : BitVec 256) (hout : s.getReg .x12 = 0x2200) :
    Frame s (writeHash s answer) (fun a => 0x2200 ≤ a ∧ a < 0x2220) := by
  apply Frame.of_hash
  rw [hout]
  intro i
  fin_cases i <;> decide

end ShrincsGolfCandidate.V3.SignCommon
