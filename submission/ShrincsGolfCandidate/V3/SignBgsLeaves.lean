import ShrincsGolfCandidate.V3.SignFtsRefinement

set_option Elab.async false
set_option maxRecDepth 8192

namespace ShrincsGolfCandidate.V3.SignBgsLeaves

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp Rv SignCommon
open Requests BgsCode SignFtsRefinement

/-! ### Shared Alternating-Width & Wide-Bit Helpers -/

theorem altTopWord (ans : BitVec 256) (nextStep : Nat) (hn : nextStep < 2 ^ 64) :
    ((ans.extractLsb' 128 64 &&& BitVec.ofNat 64 nextStep) &&& 1#64) =
      topBit64 (stepNode nextStep ans).2.2 := by
  apply BitVec.eq_of_toNat_eq
  unfold stepNode
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64)]
  by_cases hodd : nextStep % 2 = 1
  · rw [if_pos hodd]
    have h1 := congrArg BitVec.toNat (hashTopWord ans)
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64)] at h1
    rw [← h1]
    have hm : nextStep &&& 1 = 1 := by rw [Nat.and_one_is_mod]; exact hodd
    rw [Nat.and_assoc, hm]; rfl
  · rw [if_neg hodd]
    have hm : nextStep &&& 1 = 0 := by rw [Nat.and_one_is_mod]; omega
    rw [Nat.and_assoc, hm, Nat.and_zero]
    rfl

def writeWideBit (acc : Word) (pos : Nat) (wide : Bool) (cur : Node129) : Word :=
  if wide then acc ||| (topBit64 cur.2.2 <<< pos) else acc

def nextWidePos (pos : Nat) (wide : Bool) : Nat :=
  if wide then pos + 1 else pos

def x30Base : SymState :=
  { SymState.init with regs := RegFile.init.set .x30 (.c 0x2000) }

theorem x30Base_toState (s : MachineState) (pc : Word)
    (hp : s.pc = pc) (h30 : s.getReg .x30 = 0x2000) : x30Base.toState s pc = s := by
  rw [← hp]
  apply MachineState.ext' <;> try rfl
  funext r
  cases r
  all_goals first | rfl | exact h30.symm

/-! ### Unpack FTS Digest (`0x1174..0x1238`) -/

shrincs_block unpackFts := pathRun {} Images.signImage 0x1238 120 0x1174 SymState.init

structure BgsInputs (dec : HMsgDecoded) (ctr : Nat) (s : MachineState) : Prop where
  pc : s.pc = 0x1238
  tree : MemWord s 0x2440 (BitVec.ofNat 64 dec.treeIdx.val)
  owner : MemWord s 0x2448 (BitVec.ofNat 64 dec.uIdx.val)
  leaves : ∀ i : Fin 8, MemWord s (0x2260 + 8 * i.val) (BitVec.ofNat 64 (dec.leafAt i))
  codewords6 : ∀ i : Fin 7, MemWord s (0x22a0 + 8 * i.val) (BitVec.ofNat 64 (dec.cws6 i).val)
  codeword5 : MemWord s 0x22d8 (BitVec.ofNat 64 dec.cw7.val)
  counter : MemWord s 0x2400 (BitVec.ofNat 64 ctr)
  zeroPtr : s.getReg .x5 = 0x3000
  zeroCount : s.getReg .x6 = 256
  inputBase : s.getReg .x31 = 0x2000
  outputBase : s.getReg .x3 = 0x2200

private theorem shift_add (x : Word) (i j : Nat) : x >>> i >>> j = x >>> (i + j) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, pow_add]

private theorem accept_index3 {d : BitVec 256} (h : hmsgAccept d = true) :
    ((d.extractLsb' 0 64).toNat / 2 ^ 32) % 512 < 419 := by
  unfold hmsgAccept at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.2

private theorem accept_codeword5 {d : BitVec 256} (h : hmsgAccept d = true) :
    (d.extractLsb' 192 64).toNat % 2 ^ 50 / BGS_N6 ^ 3 < BGS_N5 := by
  unfold hmsgAccept at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact (Nat.div_lt_iff_lt_mul (by decide)).mpr h.2

private theorem unpackFts_tree (s : MachineState) {d : BitVec 256}
    (hd : FtsDigest s d) (hr : DigestRegs s d) (ha : hmsgAccept d = true) :
    MemWord (unpackFts.res.toState s) 0x2440 (BitVec.ofNat 64 (decodeHMsg d).treeIdx.val) := by
  let x := d.extractLsb' 0 64
  let y := d.extractLsb' 64 64
  let i0 := y.toNat % 512
  let i1 := (x.toNat / 2 ^ 50) % 1024
  let i2 := (x.toNat / 2 ^ 41) % 512
  let i3 := (x.toNat / 2 ^ 32) % 512
  have h0 : i0 < 512 := Nat.mod_lt _ (by decide)
  have h1 : i1 < 1024 := Nat.mod_lt _ (by decide)
  have h2 : i2 < 512 := Nat.mod_lt _ (by decide)
  have h3 : i3 < 419 := accept_index3 ha
  have hx : s.getMem 0x2220 = x := hd.word0
  have hy : s.getMem 0x2228 = y := hd.word1
  change (((s.getMem 0x2228 &&& 511#64) |||
      (((s.getMem 0x2220 >>> 50) &&& 1023#64) <<< 9)) |||
      (((s.getMem 0x2220 >>> 41) &&& 511#64) <<< 19)) |||
      (s.getReg .x12 <<< 28) = _
  have hm0 : y &&& 511#64 = BitVec.ofNat 64 i0 := by
    simpa only [BitVec.ushiftRight_zero, pow_zero, Nat.div_one, Nat.reducePow, Nat.reduceSub, i0]
      using maskShift y 0 9 (by decide)
  have hm1 : (x >>> 50) &&& 1023#64 = BitVec.ofNat 64 i1 := maskShift x 50 10 (by decide)
  have hm2 : (x >>> 41) &&& 511#64 = BitVec.ofNat 64 i2 := maskShift x 41 9 (by decide)
  rw [hx, hy, hr.index3, hm0, hm1, hm2]
  change ((BitVec.ofNat 64 i0 ||| (BitVec.ofNat 64 i1 <<< 9)) |||
      (BitVec.ofNat 64 i2 <<< 19)) ||| (BitVec.ofNat 64 i3 <<< 28) = _
  have f1 : i0 + i1 * 2 ^ 9 < 2 ^ 19 := by omega
  have f2 : i0 + i1 * 2 ^ 9 + i2 * 2 ^ 19 < 2 ^ 28 := by omega
  have f3 : i0 + i1 * 2 ^ 9 + i2 * 2 ^ 19 + i3 * 2 ^ 28 < 2 ^ 37 := by omega
  rw [word_or_shift i0 i1 9 h0 (f1.trans (by decide)),
    word_or_shift _ i2 19 f1 (f2.trans (by decide)),
    word_or_shift _ i3 28 f2 (f3.trans (by decide))]
  unfold decodeHMsg
  dsimp only
  rw [if_pos (accept_index3 ha)]
  simp only [i0, i1, i2, i3, x, y, Nat.mul_comm]

private theorem unpackFts_owner (s : MachineState) {d : BitVec 256} (hd : FtsDigest s d) :
    MemWord (unpackFts.res.toState s) 0x2448 (BitVec.ofNat 64 (decodeHMsg d).uIdx.val) := by
  let x := d.extractLsb' 0 64
  change s.getMem 0x2220 >>> 60 = BitVec.ofNat 64 ((x.toNat / 2 ^ 60) % 16)
  rw [show s.getMem 0x2220 = x from hd.word0]
  have h : x.toNat / 2 ^ 60 < 16 := (Nat.div_lt_iff_lt_mul (by decide)).mpr x.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt h,
    word_toNat_of_lt _ (h.trans (by decide))]

private theorem unpackFts_leaves (s : MachineState) {d : BitVec 256} (hd : FtsDigest s d)
    (i : Fin 8) :
    MemWord (unpackFts.res.toState s) (0x2260 + 8 * i.val) (BitVec.ofNat 64 ((decodeHMsg d).leafAt i)) := by
  have h : s.getMem 0x2228 = _ := hd.word1
  fin_cases i
  · change (s.getMem 0x2228 >>> 9) &&& 63 = _
    rw [h]
    exact maskShift _ 9 6 (by decide)
  · change (s.getMem 0x2228 >>> 9 >>> 6) &&& 63 = _
    simp only [h, shift_add, Nat.reduceAdd]
    exact maskShift _ 15 6 (by decide)
  · change (s.getMem 0x2228 >>> 9 >>> 6 >>> 6) &&& 63 = _
    simp only [h, shift_add, Nat.reduceAdd]
    exact maskShift _ 21 6 (by decide)
  · change (s.getMem 0x2228 >>> 9 >>> 6 >>> 6 >>> 6) &&& 63 = _
    simp only [h, shift_add, Nat.reduceAdd]
    exact maskShift _ 27 6 (by decide)
  · change (s.getMem 0x2228 >>> 9 >>> 6 >>> 6 >>> 6 >>> 6) &&& 63 = _
    simp only [h, shift_add, Nat.reduceAdd]
    exact maskShift _ 33 6 (by decide)
  · change (s.getMem 0x2228 >>> 9 >>> 6 >>> 6 >>> 6 >>> 6 >>> 6) &&& 63 = _
    simp only [h, shift_add, Nat.reduceAdd]
    exact maskShift _ 39 6 (by decide)
  · change (s.getMem 0x2228 >>> 9 >>> 6 >>> 6 >>> 6 >>> 6 >>> 6 >>> 6) &&& 63 = _
    simp only [h, shift_add, Nat.reduceAdd]
    exact maskShift _ 45 6 (by decide)
  · change (s.getMem 0x2228 >>> 9 >>> 6 >>> 6 >>> 6 >>> 6 >>> 6 >>> 6 >>> 6) &&& 31 = _
    simp only [h, shift_add, Nat.reduceAdd]
    exact maskShift _ 51 5 (by decide)

private def divBgsN : Nat → Word → Word
  | 0, x => x
  | i + 1, x => rv64_divu (divBgsN i x) 6804

private theorem divBgsN_toNat (i : Nat) (x : Word) :
    (divBgsN i x).toNat = x.toNat / BGS_N6 ^ i := by
  induction i with
  | zero => simp [divBgsN]
  | succ i ih =>
    change (divBgsN i x / (6804 : Word)).toNat = _
    rw [BitVec.toNat_udiv, ih, Nat.div_div_eq_div_mul, Nat.pow_succ]
    rfl

private theorem cwWord (x : Word) (i : Nat) :
    rv64_remu (divBgsN i x) 6804 = BitVec.ofNat 64 ((x.toNat / BGS_N6 ^ i) % BGS_N6) := by
  apply BitVec.eq_of_toNat_eq
  have hm := Nat.mod_lt (x.toNat / BGS_N6 ^ i) (by decide : 0 < BGS_N6)
  change (divBgsN i x % (6804 : Word)).toNat = _
  rw [word_toNat_of_lt _ (hm.trans (by decide : BGS_N6 < 2 ^ 64)), BitVec.toNat_umod, divBgsN_toNat]
  rfl

private theorem unpackFts_codewords6 (s : MachineState) {d : BitVec 256} (hd : DigestRegs s d)
    (i : Fin 7) :
    MemWord (unpackFts.res.toState s) (0x22a0 + 8 * i.val) (BitVec.ofNat 64 ((decodeHMsg d).cws6 i).val) := by
  have h2 : (s.getReg .x28).toNat = (d.extractLsb' 128 64).toNat % 2 ^ 51 := by
    rw [hd.word2]
    exact low_toNat _ 51 (by decide)
  have h3 : (s.getReg .x29).toNat = (d.extractLsb' 192 64).toNat % 2 ^ 50 := by
    rw [hd.word3]
    exact low_toNat _ 50 (by decide)
  fin_cases i
  · change rv64_remu (divBgsN 0 (s.getReg .x28)) 6804 = _
    rw [cwWord, h2]; rfl
  · change rv64_remu (divBgsN 1 (s.getReg .x28)) 6804 = _
    rw [cwWord, h2]; rfl
  · change rv64_remu (divBgsN 2 (s.getReg .x28)) 6804 = _
    rw [cwWord, h2]; rfl
  · change rv64_remu (divBgsN 3 (s.getReg .x28)) 6804 = _
    rw [cwWord, h2]; rfl
  · change rv64_remu (divBgsN 0 (s.getReg .x29)) 6804 = _
    rw [cwWord, h3]; rfl
  · change rv64_remu (divBgsN 1 (s.getReg .x29)) 6804 = _
    rw [cwWord, h3]; rfl
  · change rv64_remu (divBgsN 2 (s.getReg .x29)) 6804 = _
    rw [cwWord, h3]; rfl

private theorem unpackFts_codeword5 (s : MachineState) {d : BitVec 256}
    (hd : DigestRegs s d) (ha : hmsgAccept d = true) :
    MemWord (unpackFts.res.toState s) 0x22d8 (BitVec.ofNat 64 (decodeHMsg d).cw7.val) := by
  change divBgsN 3 (s.getReg .x29) = _
  have h3 : (s.getReg .x29).toNat = (d.extractLsb' 192 64).toNat % 2 ^ 50 := by
    rw [hd.word3]
    exact low_toNat _ 50 (by decide)
  have hc := accept_codeword5 ha
  apply BitVec.eq_of_toNat_eq
  rw [divBgsN_toNat, h3]
  change _ = (BitVec.ofNat 64 (((d.extractLsb' 192 64).toNat % 2 ^ 50 / BGS_N6 ^ 3) % BGS_N5)).toNat
  rw [Nat.mod_eq_of_lt hc, word_toNat_of_lt _ (hc.trans (by decide))]

/-- Decode the accepted H_MSG answer and set up the zero-fill loop. -/
theorem unpackFts_steps {h : Hash} {r : Node} {msg : Message} {ctr : Nat} {s : MachineState}
    (hs : FtsAccepted h r msg ctr s) :
    let t := unpackFts.res.toState s
    Steps Images.signImage s unpackFts.res.steps unpackFts.res.cycles t ∧
      unpackFts.res.steps ≤ 120 ∧ unpackFts.res.cycles ≤ 170 ∧
      BgsInputs (decodeHMsg (h (reqHMsg ctr r msg))) ctr t ∧
      Frame s t (fun a => (0x2260 ≤ a ∧ a < 0x22e0) ∨ a = 0x2400 ∨ a = 0x2440 ∨ a = 0x2448) := by
  refine ⟨blockSteps unpackFts hs.pc trivial, by decide, by decide,
    ⟨rfl, unpackFts_tree s hs.digest hs.regs hs.accept,
      unpackFts_owner s hs.digest, unpackFts_leaves s hs.digest, unpackFts_codewords6 s hs.regs,
      unpackFts_codeword5 s hs.regs hs.accept, hs.counter, rfl, rfl, hs.inputBase, hs.outputBase⟩,
    Frame.of_constant_writes s unpackFts.res _ (by decide +kernel)⟩

/-! ### Zero Next Roots (`0x1238..0x1258`) -/

shrincs_block zeroBranch := symRunAux {} (signSlice 0x1238 1) 0x1238 1 SymState.init
shrincs_block zeroWrite := pathRun {} Images.signImage 0x1238 5 0x123c SymState.init
shrincs_block bgsInit := pathRun {} Images.signImage 0x1258 4 0x124c SymState.init

abbrev zeroWrites (a : Nat) : Prop := 0x3000 ≤ a ∧ a < 0x3800

private structure ZeroReady (i : Nat) (s : MachineState) : Prop where
  pc : s.pc = 0x1238
  ptr : s.getReg .x5 = BitVec.ofNat 64 (0x3000 + 8 * i)
  left : s.getReg .x6 = BitVec.ofNat 64 (256 - i)
  inputBase : s.getReg .x31 = 0x2000
  outputBase : s.getReg .x3 = 0x2200
  cleared : ∀ j < i, MemWord s (0x3000 + 8 * j) 0

private theorem zeroBranch_pc (i : Nat) (s : MachineState) (hi : i ≤ 256)
    (hs : ZeroReady i s) :
    (zeroBranch.res.toState s).pc = if i = 256 then 0x124c else 0x123c := by
  change (if s.getReg .x6 == 0#64 then (0x124c : Word) else 0x123c) = _
  rw [hs.left]
  by_cases he : i = 256
  · subst i; rfl
  · have hb : 256 - i < 257 := by omega
    have hn := word_neNat (hb.trans (by decide)) (by decide) (show 256 - i ≠ 0 by omega)
    simp only [beq_eq_false_iff_ne.mpr hn, Bool.false_eq_true, if_false, if_neg he]

private theorem zeroWrite_frame (s : MachineState) (i : Nat) (hi : i < 256)
    (hp : s.getReg .x5 = BitVec.ofNat 64 (0x3000 + 8 * i)) :
    MemWord (zeroWrite.res.toState s) (0x3000 + 8 * i) 0 ∧
      Frame s (zeroWrite.res.toState s) (fun a => a = 0x3000 + 8 * i) := by
  have hb : 0x3000 + 8 * i < 0x3800 := by omega
  have hu : 0x3000 + 8 * i < 2 ^ 64 := hb.trans (by decide)
  refine ⟨?_, Frame.of_result s zeroWrite.res ?_⟩
  · change (if BitVec.ofNat 64 (0x3000 + 8 * i) = s.getReg .x5 + 0 then (0 : Word)
      else s.getMem (BitVec.ofNat 64 (0x3000 + 8 * i))) = 0
    rw [add_zero, hp, if_pos rfl]
  · intro p h
    change p ∈ [((⟨some (.reg .x5), 0⟩ : Addr), E.c 0)] at h
    rcases List.mem_singleton.mp h with rfl
    change (s.getReg .x5 + 0).toNat = _
    rw [add_zero, hp, word_toNat_of_lt _ hu]

private theorem zeroStep (h : Hash) (s : MachineState) (i : Nat) (hi : i < 256)
    (hs : ZeroReady i s) :
    ∃ t c, Segment h s t c ∧ c.Fits 5 5 0 0 ∧ ZeroReady (i + 1) t ∧ Frame s t zeroWrites := by
  let u := zeroBranch.res.toState s
  let t := zeroWrite.res.toState u
  have hp : u.pc = 0x123c := (zeroBranch_pc _ _ (by omega) hs).trans (if_neg (by omega))
  have hptr : u.getReg .x5 = BitVec.ofNat 64 (0x3000 + 8 * i) := hs.ptr
  have hleft : u.getReg .x6 = BitVec.ofNat 64 (256 - i) := hs.left
  have hob : zeroWrite.res.obligs u := by
    change accessValid (u.getReg .x5 + 0) 8 = true
    rw [add_zero, hptr]
    exact word_access (by unfold MEMORY_BYTES; omega) (by omega)
  have hbranch := signBlockSteps zeroBranch (s := s)
    (signSlice_code (by decide) (by decide) (by decide)) (hs.pc ▸ SymState.init_toState s) trivial
  have hwrite := blockSteps zeroWrite hp hob
  obtain ⟨hstore, hframe⟩ := zeroWrite_frame u i hi hptr
  refine ⟨t, _, Segment.ordinary h (hbranch.trans hwrite), by decide, ⟨rfl, ?_, ?_, hs.inputBase,
    hs.outputBase, ?_⟩, hframe.weaken ?_⟩
  · change u.getReg .x5 + BitVec.ofNat 64 8 = _
    rw [hptr, word_addNat]
    congr 1
  · change u.getReg .x6 + (-1 : Word) = _
    rw [hleft]
    have he : 256 - i = (256 - (i + 1)) + 1 := by omega
    rw [he, ← word_addNat, add_assoc, show (1#64 + (-1 : Word)) = 0 by decide, add_zero]
  · intro j hj
    by_cases he : j = i
    · simpa only [he] using hstore
    · have hsmall : 0x3000 + 8 * j < 0x3800 := by omega
      exact (hframe _ (hsmall.trans (by decide)) (by omega)).trans (hs.cleared _ (by omega))
  · intro a ha
    unfold zeroWrites
    omega

/-- Zero the 64 bottom-round child records, then initialize the round index. -/
theorem zeroNextRoots_steps (h : Hash) {s : MachineState} {dec : HMsgDecoded} {ctr : Nat}
    (hs : BgsInputs dec ctr s) :
    ∃ t c, Segment h s t c ∧ c.Fits 1285 1285 0 0 ∧ t.pc = 0x1258 ∧
      MemWord t 0x2450 7 ∧ t.getReg .x31 = 0x2000 ∧ t.getReg .x3 = 0x2200 ∧
      NodeRow129 t 0x3000 64 (fun _ => (0, 0, 0)) ∧
      Frame s t (fun a => zeroWrites a ∨ a = 0x2450) := by
  let inv := fun i t => ZeroReady i t ∧ Frame s t zeroWrites
  have step (i : Nat) (t : MachineState) (hi : i < 256) (hu : inv i t) :
      ∃ v c, Segment h t v c ∧ c.Fits 5 5 0 0 ∧ inv (i + 1) v := by
    obtain ⟨v, c, hv, hc, hr, hf⟩ := zeroStep h t i hi hu.1
    exact ⟨v, c, hv, hc, hr, hu.2.trans hf⟩
  have hinit : inv 0 s :=
    ⟨⟨hs.pc, hs.zeroPtr, hs.zeroCount, hs.inputBase, hs.outputBase, fun _ hj => (Nat.not_lt_zero _ hj).elim⟩,
      Frame.refl _ _⟩
  obtain ⟨t, c, ht, hc, hdone, hf⟩ := countedLoop h inv 5 5 0 0 step s hinit
  let u := zeroBranch.res.toState t
  let v := bgsInit.res.toState u
  have hbranch := signBlockSteps zeroBranch (s := t)
    (signSlice_code (by decide) (by decide) (by decide)) (hdone.pc ▸ SymState.init_toState t) trivial
  have hinitSteps := blockSteps bgsInit ((zeroBranch_pc 256 t le_rfl hdone).trans (if_pos rfl)) trivial
  have hframe : Frame t v (fun a => a = 0x2450) :=
    (Frame.refl t _ : Frame t u _).trans (Frame.of_constant_writes u _ _ (by decide +kernel))
  refine ⟨v, _, ht.trans (Segment.ordinary h (hbranch.trans hinitSteps)), ?_, rfl, rfl,
    hdone.inputBase, hdone.outputBase, ?_,
    (hf.weaken (fun _ => Or.inl)).trans (hframe.weaken (fun _ => Or.inr))⟩
  · exact hc.add (by decide : (⟨4, 4, 0, 0⟩ : Cost).Fits 5 5 0 0)
  · intro i hi
    have hw (j : Nat) (hj : j < 256) :
        MemWord v (0x3000 + 8 * j) 0 := by
      have hb : 0x3000 + 8 * j < 0x3800 := by omega
      exact (hframe _ (hb.trans (by decide)) (by omega)).trans (hdone.cleared _ hj)
    exact ⟨by convert hw (4 * i) (by omega) using 1; omega,
      by convert hw (4 * i + 1) (by omega) using 1; omega,
      by
        change MemWord v (0x3000 + 32 * i + 16) 0
        rw [show 0x3000 + 32 * i + 16 = 0x3000 + 8 * (4 * i + 2) by omega]
        exact hw _ (by omega)⟩

/-! ### Round Metadata & Codeword Split (`0x1258..0x1308 / 0x13dc`) -/

def roundCodeword (d : HMsgDecoded) (ri : Fin 8) : Nat :=
  if hi : ri.val < 7 then (d.cws6 ⟨ri.val, hi⟩).val else d.cw7.val

def roundRankBase (ri : Fin 8) : Nat := if ri.val = 7 then 74 else 324

def roundRankPc (ri : Fin 8) : Word := if ri.val = 7 then 0x13dc else 0x1308

structure BgsRoundInput (dec : HMsgDecoded) (ri : Fin 8) (s : MachineState) : Prop where
  pc : s.pc = 0x1258
  round : MemWord s 0x2450 (BitVec.ofNat 64 ri.val)
  tree : MemWord s 0x2440 (BitVec.ofNat 64 dec.treeIdx.val)
  owner : MemWord s 0x2448 (BitVec.ofNat 64 dec.uIdx.val)
  leaves : ∀ i : Fin 8, MemWord s (0x2260 + 8 * i.val) (BitVec.ofNat 64 (dec.leafAt i))
  codewords : ∀ i : Fin 8, MemWord s (0x22a0 + 8 * i.val) (BitVec.ofNat 64 (roundCodeword dec i))

private def bgsRoundStart (ri : Fin 8) : SymState :=
  { SymState.init with mem := [(⟨none, 0x2450⟩, .c (BitVec.ofNat 64 ri.val))] }

private theorem bgsRoundStart_toState (s : MachineState) (ri : Fin 8)
    (hp : s.pc = 0x1258) (hr : MemWord s 0x2450 (BitVec.ofNat 64 ri.val)) :
    (bgsRoundStart ri).toState s 0x1258 = s := by
  rw [← hp]
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> rfl
  · funext a
    change (if a = (0x2450 : Word) then BitVec.ofNat 64 ri.val else s.getMem a) = s.getMem a
    split
    · rename_i he
      rw [he]
      exact hr.symm
    · rfl

shrincs_block bgsMeta0 := pathRun {} Images.signImage 0x1308 65 0x1258 (bgsRoundStart 0)
shrincs_block bgsMeta1 := pathRun {} Images.signImage 0x1308 65 0x1258 (bgsRoundStart 1)
shrincs_block bgsMeta2 := pathRun {} Images.signImage 0x1308 65 0x1258 (bgsRoundStart 2)
shrincs_block bgsMeta3 := pathRun {} Images.signImage 0x1308 65 0x1258 (bgsRoundStart 3)
shrincs_block bgsMeta4 := pathRun {} Images.signImage 0x1308 65 0x1258 (bgsRoundStart 4)
shrincs_block bgsMeta5 := pathRun {} Images.signImage 0x1308 65 0x1258 (bgsRoundStart 5)
shrincs_block bgsMeta6 := pathRun {} Images.signImage 0x1308 65 0x1258 (bgsRoundStart 6)
shrincs_block bgsMeta7 := pathRun {} Images.signImage 0x13dc 65 0x1258 (bgsRoundStart 7)

def bgsMetaResult (ri : Fin 8) : Result :=
  ![bgsMeta0.res, bgsMeta1.res, bgsMeta2.res, bgsMeta3.res, bgsMeta4.res, bgsMeta5.res,
    bgsMeta6.res, bgsMeta7.res] ri

private theorem bgsMeta_checked (ri : Fin 8) :
    pathRun {} Images.signImage (roundRankPc ri) 65 0x1258 (bgsRoundStart ri) = some (bgsMetaResult ri) := by
  fin_cases ri
  · exact bgsMeta0
  · exact bgsMeta1
  · exact bgsMeta2
  · exact bgsMeta3
  · exact bgsMeta4
  · exact bgsMeta5
  · exact bgsMeta6
  · exact bgsMeta7

def targetOwner (d : HMsgDecoded) (ri : Fin 8) : Nat :=
  if h : ri.val = 0 then d.uIdx.val else d.leafAt ⟨ri.val - 1, by omega⟩

structure BgsRoundMeta (d : HMsgDecoded) (ri : Fin 8) (s : MachineState) : Prop where
  treeReg : s.getReg .x8 = BitVec.ofNat 64 d.treeIdx.val
  roundReg : s.getReg .x9 = BitVec.ofNat 64 ri.val
  owner : MemWord s 0x2458 (BitVec.ofNat 64 (targetOwner d ri))
  leaf : MemWord s 0x2460 (BitVec.ofNat 64 (d.leafAt ri))
  sigPtr : MemWord s 0x2468 (BitVec.ofNat 64 (0xd0 + 112 * ri.val))
  ownerCount : MemWord s 0x2470 (if ri.val = 0 then 16 else 64)
  leafCount : MemWord s 0x24b0 (BitVec.ofNat 64 (2 ^ Spec.bgsDepth ri.val))
  edgeDepth : MemWord s 0x24b8 (BitVec.ofNat 64 (Spec.bgsDepth ri.val - 1))
  guardLimit : MemWord s 0x24c0 (BitVec.ofNat 64 (Spec.bgsCAt ri.val (Spec.bgsDepth ri.val)))
  bitPos : MemWord s 0x24c8 (BitVec.ofNat 64 (5 * ri.val))

private theorem roundMeta_written (d : HMsgDecoded) (ri : Fin 8) (s : MachineState)
    (hs : BgsRoundInput d ri s) : BgsRoundMeta d ri ((bgsMetaResult ri).toState s) := by
  have hTree :
      ((bgsMetaResult ri).toState s).getReg .x8 = s.getMem 0x2440 := by fin_cases ri <;> rfl
  have hRound :
      ((bgsMetaResult ri).toState s).getReg .x9 = BitVec.ofNat 64 ri.val := by fin_cases ri <;> rfl
  have hLeaf :
      ((bgsMetaResult ri).toState s).getMem 0x2460 =
        s.getMem (BitVec.ofNat 64 (0x2260 + 8 * ri.val)) := by fin_cases ri <;> rfl
  have hOwner :
      ((bgsMetaResult ri).toState s).getMem 0x2458 =
        s.getMem (if ri.val = 0 then 0x2448 else BitVec.ofNat 64 (0x2260 + 8 * (ri.val - 1))) := by
    fin_cases ri <;> rfl
  refine ⟨hTree.trans hs.tree, hRound, ?_, hLeaf.trans (hs.leaves ri), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ((bgsMetaResult ri).toState s).getMem 0x2458 = BitVec.ofNat 64 (targetOwner d ri)
    rw [hOwner]
    unfold targetOwner
    by_cases hzero : ri.val = 0
    · rw [if_pos hzero, dif_pos hzero]
      exact hs.owner
    · rw [if_neg hzero, dif_neg hzero]
      exact hs.leaves ⟨ri.val - 1, by have := ri.isLt; omega⟩
  · fin_cases ri <;> rfl
  · fin_cases ri <;> rfl
  · fin_cases ri <;> rfl
  · fin_cases ri <;> rfl
  · fin_cases ri <;> rfl
  · fin_cases ri <;> rfl

private theorem bgsMeta_codeword (d : HMsgDecoded) (ri : Fin 8) (s : MachineState)
    (hs : BgsRoundInput d ri s) :
    let t := (bgsMetaResult ri).toState s
    t.getReg .x6 = BitVec.ofNat 64 (roundCodeword d ri / roundRankBase ri) ∧
      t.getReg .x7 = BitVec.ofNat 64 (roundCodeword d ri % roundRankBase ri) := by
  let w := s.getMem (BitVec.ofNat 64 (0x22a0 + 8 * ri.val))
  have hw : w = BitVec.ofNat 64 (roundCodeword d ri) := hs.codewords ri
  have hdiv :
      ((bgsMetaResult ri).toState s).getReg .x6 = w / BitVec.ofNat 64 (roundRankBase ri) := by fin_cases ri <;> rfl
  have hmod :
      ((bgsMetaResult ri).toState s).getReg .x7 = w % BitVec.ofNat 64 (roundRankBase ri) := by fin_cases ri <;> rfl
  have hb : roundCodeword d ri < 2 ^ 64 := by
    unfold roundCodeword
    split
    · exact (d.cws6 _).isLt.trans (by decide)
    · exact d.cw7.isLt.trans (by decide)
  have he : roundRankBase ri < 2 ^ 64 := by fin_cases ri <;> decide
  have hp : 0 < roundRankBase ri := by fin_cases ri <;> decide
  refine ⟨hdiv.trans ?_, hmod.trans ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_udiv, hw, word_toNat_of_lt _ hb, word_toNat_of_lt _ he,
      word_toNat_of_lt _ ((Nat.div_le_self _ _).trans_lt hb)]
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_umod, hw, word_toNat_of_lt _ hb, word_toNat_of_lt _ he,
      word_toNat_of_lt _ ((Nat.mod_lt _ hp).trans he)]

/-- Load the round's metadata (including initial `bitPos = 5 * ri`) and split the codeword. -/
theorem roundMeta_steps (s : MachineState) (d : HMsgDecoded) (ri : Fin 8) (hs : BgsRoundInput d ri s) :
    let t := (bgsMetaResult ri).toState s
    let r := bgsMetaResult ri
    Steps Images.signImage s r.steps r.cycles t ∧ r.steps ≤ 45 ∧ r.cycles ≤ 70 ∧
      t.pc = roundRankPc ri ∧ BgsRoundMeta d ri t ∧
      t.getReg .x6 = BitVec.ofNat 64 (roundCodeword d ri / roundRankBase ri) ∧
      t.getReg .x7 = BitVec.ofNat 64 (roundCodeword d ri % roundRankBase ri) ∧
      Frame s t (fun a => (0x2450 ≤ a ∧ a ≤ 0x2470) ∨ (0x24b0 ≤ a ∧ a ≤ 0x24c8)) := by
  have ho : (bgsMetaResult ri).obligs s := by fin_cases ri <;> trivial
  have hr := (pathRun_sound {} Images.signImage (roundRankPc ri) s _ _ _ _ (bgsMeta_checked ri)
    ((Oblig.all_iff s _).mp ho)).1
  rw [bgsRoundStart_toState s ri hs.pc hs.round] at hr
  refine ⟨hr, by fin_cases ri <;> decide, by fin_cases ri <;> decide,
    by fin_cases ri <;> rfl, roundMeta_written d ri s hs,
    (bgsMeta_codeword d ri s hs).1, (bgsMeta_codeword d ri s hs).2, ?_⟩
  apply Frame.of_constant_writes
  fin_cases ri <;> decide +kernel

/-! ### Two-Seed PRF (`0x1494..0x1524`) -/

shrincs_block bgsLeafParity := symRunAux {} (signSlice 0x1494 2) 0x1494 2 SymState.init
shrincs_block bgsPrfRequest := pathRun {} Images.signImage 0 24 0x149c hashBases
shrincs_block bgsPrfStore := pathRun {} Images.signImage 0x1524 9 0x14f8 hashBases
shrincs_block bgsLeafOddLoad := pathRun {} Images.signImage 0x1524 4 0x1518 SymState.init

private def bgsPrfHeader (ri ow pair : Word) : Word :=
  1 ||| (ri <<< 8) ||| (ow <<< 12) ||| (pair <<< 18)

private theorem bgsPrfHeader_eq (ri ow pair : Nat) (hr : ri < 8) (ho : ow < 64) (hp : pair < 64) :
    bgsPrfHeader (BitVec.ofNat 64 ri) (BitVec.ofNat 64 ow) (BitVec.ofNat 64 pair) = w0PrfBgs ri ow pair := by
  have ha : 1 + ri * 2 ^ 8 < 2 ^ 12 := by omega
  have hb : 1 + ri * 2 ^ 8 + ow * 2 ^ 12 < 2 ^ 18 := by omega
  have hc : 1 + ri * 2 ^ 8 + ow * 2 ^ 12 + pair * 2 ^ 18 < 2 ^ 24 := by omega
  change ((BitVec.ofNat 64 1 ||| (BitVec.ofNat 64 ri <<< 8)) ||| (BitVec.ofNat 64 ow <<< 12)) |||
    (BitVec.ofNat 64 pair <<< 18) = _
  rw [word_or_shift 1 ri 8 (by decide) (ha.trans (by decide)),
    word_or_shift _ ow 12 ha (hb.trans (by decide)),
    word_or_shift _ pair 18 hb (hc.trans (by decide))]
  unfold w0PrfBgs
  rw [Nat.mod_eq_of_lt (hr.trans (by decide : 8 < 16)), Nat.mod_eq_of_lt ho,
    Nat.mod_eq_of_lt hp]
  simp only [Nat.mul_comm ri, Nat.mul_comm ow, Nat.mul_comm pair]

private theorem bgsPrfRequest_words (s : MachineState) (i : Fin 8) :
    MemWord (bgsPrfRequest.res.toState s) (0x2000 + 8 * i.val)
      (![bgsPrfHeader (s.getReg .x9) (s.getReg .x18) (s.getReg .x19 >>> 1), s.getReg .x8,
        s.getMem 0, s.getMem 8, 0, 0, 0, 0] i) := by
  fin_cases i <;> rfl

structure BgsLeafRegs (tree : Word) (ri ow leaf : Nat) (s : MachineState) : Prop where
  treeReg : s.getReg .x8 = tree
  roundReg : s.getReg .x9 = BitVec.ofNat 64 ri
  ownerReg : s.getReg .x18 = BitVec.ofNat 64 ow
  leafReg : s.getReg .x19 = BitVec.ofNat 64 leaf
  inputBase : s.getReg .x31 = 0x2000
  outputBase : s.getReg .x3 = 0x2200

abbrev guardScratch (a : Nat) := (0x2000 ≤ a ∧ a < 0x2040) ∨ (0x2200 ≤ a ∧ a < 0x2220)
abbrev bgsPrfScratch (a : Nat) := guardScratch a ∨ a = 0x24d0 ∨ a = 0x24d8

private theorem bgsLeafParity_pc (s : MachineState) (lf : Nat)
    (hl : s.getReg .x19 = BitVec.ofNat 64 lf) (hb : lf < 64) :
    (bgsLeafParity.res.toState s).pc = if lf % 2 = 0 then 0x149c else 0x1518 := by
  change (if (s.getReg .x19 &&& 1#64) != 0#64 then (0x1518 : Word) else 0x149c) = _
  rw [hl]
  have hm : BitVec.ofNat 64 lf &&& 1#64 = BitVec.ofNat 64 (lf % 2) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hb.trans (by decide : 64 < 2 ^ 64)),
      Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64), Nat.and_one_is_mod,
      Nat.mod_eq_of_lt ((Nat.mod_lt lf (by decide)).trans (by decide : 2 < 2 ^ 64))]
  rw [hm]
  by_cases he : lf % 2 = 0
  · rw [he]; rfl
  · have ho : lf % 2 = 1 := by omega
    rw [ho]; rfl

/-- Even leaf (`2 * k`): query `PRF_BGS`, load low 128b seed into `(x21, x22)`, cache high 128b at `0x24d0`. -/
theorem bgsPrfEven_steps (h : Hash) (s : MachineState) (tree : Word) (ri ow k : Nat) (seed : Node)
    (hp : s.pc = 0x1494) (hs : BgsLeafRegs tree ri ow (2 * k) s)
    (hr : ri < 8) (ho : ow < 64) (hk32 : k < 32) (hseed : MemNode s 0 seed) :
    let q := reqPrfBgs ri ow k tree seed
    let ans := h q
    ∃ t c, Segment h s t c ∧ c.Fits 35 164 1 1 ∧ t.pc = 0x1524 ∧
      BgsLeafRegs tree ri ow (2 * k) t ∧
      t.getReg .x21 = (loNode ans).1 ∧ t.getReg .x22 = (loNode ans).2 ∧
      MemNode t 0x24d0 (hiNode ans) ∧ Frame s t bgsPrfScratch := by
  let b := bgsLeafParity.res.toState s
  have hpb : b.pc = 0x149c := (bgsLeafParity_pc s (2 * k) hs.leafReg (by omega)).trans (if_pos (by omega))
  have hbSeg := Segment.ordinary h (signBlockSteps bgsLeafParity (s := s)
    (signSlice_code (by decide) (by decide) (by decide)) (hp ▸ SymState.init_toState s) trivial)
  let pre := bgsPrfRequest.res.toState b
  let q := reqPrfBgs ri ow k tree seed
  let ans := h q
  let post := writeHash pre ans
  let t := bgsPrfStore.res.toState post
  have hpre := Segment.ordinary h (hashBasesSteps bgsPrfRequest hpb hs.inputBase hs.outputBase trivial)
  have he : Segment h pre post ⟨1, 130, 1, 1⟩ := by
    apply Segment.hash h (blocks_ecall bgsPrfRequest b trivial rfl) (by rfl)
    · exact hashArgumentsValid_one (by rfl) (by rfl) (by rfl : _ = 0x2200#64) (by decide) (by decide)
    · apply hashInput_one (a := 0x2000) (by rfl) (by rfl) (by decide) (by decide)
      intro i
      have hw := bgsPrfRequest_words b i
      have hk0 : b.getMem 0 = seed.1 := hseed.1
      have hk1 : b.getMem 8 = seed.2 := hseed.2
      have h9 : b.getReg .x9 = BitVec.ofNat 64 ri := hs.roundReg
      have h18 : b.getReg .x18 = BitVec.ofNat 64 ow := hs.ownerReg
      have h8 : b.getReg .x8 = tree := hs.treeReg
      have hpair : b.getReg .x19 >>> 1 = BitVec.ofNat 64 k := by
        change s.getReg .x19 >>> 1 = _
        rw [hs.leafReg, word_ushift_ofNat (2 * k) 1 (by omega)]
        congr 1; omega
      rw [h9, h18, hpair, h8, hk0, hk1, bgsPrfHeader_eq _ _ _ hr ho (by omega)] at hw
      exact hw
  have hst := Segment.ordinary h (hashBasesSteps bgsPrfStore (s := post) (by rfl) (by rfl) (by rfl) trivial)
  have hf1 : Frame s pre bgsPrfScratch :=
    Frame.of_constant_writes b bgsPrfRequest.res bgsPrfScratch (by decide +kernel)
  have hf2 : Frame pre post bgsPrfScratch := by
    apply Frame.of_hash
    intro i
    change bgsPrfScratch ((0x2200 : Word) + BitVec.ofNat 64 (8 * i.val)).toNat
    fin_cases i <;> decide
  have hf3 : Frame post t bgsPrfScratch :=
    Frame.of_constant_writes post bgsPrfStore.res bgsPrfScratch (by decide +kernel)
  refine ⟨t, _, ((hbSeg.trans hpre).trans he).trans hst, by decide, rfl,
    ⟨hs.treeReg, hs.roundReg, hs.ownerReg, hs.leafReg, rfl, rfl⟩, rfl, rfl, ⟨rfl, rfl⟩,
    (hf1.trans hf2).trans hf3⟩

/-- Odd leaf (`2 * k + 1`): zero hashes; load cached high 128b seed from `0x24d0` into `(x21, x22)`. -/
theorem bgsPrfOdd_steps (h : Hash) (s : MachineState) (tree : Word) (ri ow k : Nat) (cached : Node)
    (hp : s.pc = 0x1494) (hs : BgsLeafRegs tree ri ow (2 * k + 1) s)
    (hk32 : k < 32) (hc : MemNode s 0x24d0 cached) :
    ∃ t c, Segment h s t c ∧ c.Fits 6 6 0 0 ∧ t.pc = 0x1524 ∧
      BgsLeafRegs tree ri ow (2 * k + 1) t ∧
      t.getReg .x21 = cached.1 ∧ t.getReg .x22 = cached.2 ∧ t.mem = s.mem := by
  let b := bgsLeafParity.res.toState s
  have hpb : b.pc = 0x1518 := (bgsLeafParity_pc s (2 * k + 1) hs.leafReg (by omega)).trans (if_neg (by omega))
  have hbSeg := Segment.ordinary h (signBlockSteps bgsLeafParity (s := s)
    (signSlice_code (by decide) (by decide) (by decide)) (hp ▸ SymState.init_toState s) trivial)
  let t := bgsLeafOddLoad.res.toState b
  have htSeg := Segment.ordinary h (blockSteps bgsLeafOddLoad hpb trivial)
  refine ⟨t, _, hbSeg.trans htSeg, by decide, rfl,
    ⟨hs.treeReg, hs.roundReg, hs.ownerReg, hs.leafReg, hs.inputBase, hs.outputBase⟩,
    hc.1, hc.2, rfl⟩

/-! ### Guard Chain (`0x1524..0x160c`) -/

shrincs_block guardLoad := pathRun {} Images.signImage 0x1534 5 0x1524 SymState.init
shrincs_block guardCheckOwner := symRunAux {} (signSlice 0x1534 1) 0x1534 1 SymState.init
shrincs_block guardCheckLeaf := symRunAux {} (signSlice 0x1538 2) 0x1538 2 x30Base
shrincs_block guardMark := pathRun {} Images.signImage 0x1544 2 0x1540 SymState.init
shrincs_block guardInit := pathRun {} Images.signImage 0x1558 6 0x1544 SymState.init

shrincs_block bgsGuardTarget := symRunAux {} (signSlice 0x1558 1) 0x1558 1 SymState.init
shrincs_block bgsGuardAtCapture := symRunAux {} (signSlice 0x155c 1) 0x155c 1 SymState.init
shrincs_block bgsGuardStoreNode := symRunAux {noAlias := true} (signSlice 0x1560 6) 0x1560 6 SymState.init
shrincs_block bgsGuardStoreBit := pathRun {} Images.signImage 0x1594 8 0x1578 x30Base
shrincs_block bgsGuardDone := symRunAux {} (signSlice 0x1594 1) 0x1594 1 SymState.init
shrincs_block bgsGuardRequest := pathRun {} Images.signImage 0 23 0x1598 hashBases
shrincs_block bgsGuardReturn := pathRun {} Images.signImage 0x1558 8 0x15f0 hashBases

structure BgsGuardReady (tree : Word) (ri ow lf step : Nat) (cur : Node129) (s : MachineState) : Prop where
  treeReg : s.getReg .x8 = tree
  roundReg : s.getReg .x9 = BitVec.ofNat 64 ri
  ownerReg : s.getReg .x18 = BitVec.ofNat 64 ow
  leafReg : s.getReg .x19 = BitVec.ofNat 64 lf
  stepReg : s.getReg .x26 = BitVec.ofNat 64 step
  currentLo : s.getReg .x21 = cur.1
  currentHi : s.getReg .x22 = cur.2.1
  currentTop : s.getReg .x23 = topBit64 cur.2.2
  inputBase : s.getReg .x31 = 0x2000
  outputBase : s.getReg .x3 = 0x2200

structure BgsGuardControl (target : Bool) (capture limit dst : Nat) (s : MachineState) : Prop where
  targetReg : s.getReg .x24 = if target then 1 else 0
  captureReg : s.getReg .x25 = BitVec.ofNat 64 capture
  limitReg : s.getReg .x27 = BitVec.ofNat 64 limit
  sigPtr : MemWord s 0x2468 (BitVec.ofNat 64 dst)

def guardWrites (dst a : Nat) : Prop := a = dst ∨ a = dst + 8 ∨ a = 0x2408 ∨ a = 0x24c8

structure GuardSaved (s : MachineState) (dst : Nat) (acc : Word) (pos : Nat) (wide : Bool) (cur : Node129) : Prop where
  node : MemNode s dst (node129To128 cur)
  top : MemWord s 0x2408 (writeWideBit acc pos wide cur)
  posMem : MemWord s 0x24c8 (BitVec.ofNat 64 (nextWidePos pos wide))

private def bgsGuardHeader (ri ow lf st : Word) : Word :=
  4 ||| (ri <<< 8) ||| (ow <<< 12) ||| (lf <<< 18) ||| (st <<< 24)

private theorem bgsGuardHeader_eq (ri ow lf st : Nat)
    (hr : ri < 8) (ho : ow < 64) (hl : lf < 64) (hs : st < 14) :
    bgsGuardHeader (BitVec.ofNat 64 ri) (BitVec.ofNat 64 ow)
      (BitVec.ofNat 64 lf) (BitVec.ofNat 64 st) = w0BgsGuard ri ow lf st := by
  have ha : 4 + ri * 2 ^ 8 < 2 ^ 12 := by omega
  have hb : 4 + ri * 2 ^ 8 + ow * 2 ^ 12 < 2 ^ 18 := by omega
  have hc : 4 + ri * 2 ^ 8 + ow * 2 ^ 12 + lf * 2 ^ 18 < 2 ^ 24 := by omega
  have hd : 4 + ri * 2 ^ 8 + ow * 2 ^ 12 + lf * 2 ^ 18 + st * 2 ^ 24 < 2 ^ 28 := by omega
  change (((BitVec.ofNat 64 4 ||| (BitVec.ofNat 64 ri <<< 8)) ||| (BitVec.ofNat 64 ow <<< 12)) |||
    (BitVec.ofNat 64 lf <<< 18)) ||| (BitVec.ofNat 64 st <<< 24) = _
  rw [word_or_shift 4 ri 8 (by decide) (ha.trans (by decide)),
    word_or_shift _ ow 12 ha (hb.trans (by decide)),
    word_or_shift _ lf 18 hb (hc.trans (by decide)),
    word_or_shift _ st 24 hc (hd.trans (by decide))]
  unfold w0BgsGuard
  rw [Nat.mod_eq_of_lt (hr.trans (by decide : 8 < 16)), Nat.mod_eq_of_lt ho, Nat.mod_eq_of_lt hl,
    Nat.mod_eq_of_lt (hs.trans (by decide : 14 < 16))]
  simp only [Nat.mul_comm ri, Nat.mul_comm ow, Nat.mul_comm lf, Nat.mul_comm st]

private theorem bgsGuardRequest_words (s : MachineState) (i : Fin 8) :
    MemWord (bgsGuardRequest.res.toState s) (0x2000 + 8 * i.val)
      (![bgsGuardHeader (s.getReg .x9) (s.getReg .x18) (s.getReg .x19) (s.getReg .x26),
        s.getReg .x8, s.getReg .x21, s.getReg .x22, 0, 0, s.getReg .x23, 0] i) := by
  fin_cases i <;> rfl

/-- Hash one alternating-width BGS guard link and return to `0x1558`. -/
theorem bgsGuardLink_steps (h : Hash) (tree : Word) (ri ow lf step : Nat) (cur : Node129) (s : MachineState)
    (hpc : s.pc = 0x1598) (hs : BgsGuardReady tree ri ow lf step cur s)
    (hr : ri < 8) (ho : ow < 64) (hl : lf < 64) (hstep : step < 14) :
    ∃ t c, Segment h s t c ∧ c.Fits 29 158 1 1 ∧ t.pc = 0x1558 ∧
      BgsGuardReady tree ri ow lf (step + 1) (stepNode (step + 1) (h (reqBgsGuard ri ow lf step tree cur))) t ∧
      t.getReg .x24 = s.getReg .x24 ∧ t.getReg .x25 = s.getReg .x25 ∧
      t.getReg .x27 = s.getReg .x27 ∧ t.getReg .x19 = s.getReg .x19 ∧
      t.getReg .x20 = s.getReg .x20 ∧ Frame s t guardScratch := by
  let pre := bgsGuardRequest.res.toState s
  let q := reqBgsGuard ri ow lf step tree cur
  let post := writeHash pre (h q)
  let t := bgsGuardReturn.res.toState post
  have hp := Segment.ordinary h (hashBasesSteps bgsGuardRequest hpc hs.inputBase hs.outputBase trivial)
  have he : Segment h pre post ⟨1, 130, 1, 1⟩ := by
    apply Segment.hash h (blocks_ecall bgsGuardRequest s trivial rfl) (by rfl)
    · exact hashArgumentsValid_one (by rfl) (by rfl) (by rfl : _ = 0x2200#64) (by decide) (by decide)
    · apply hashInput_one (a := 0x2000) (by rfl) (by rfl) (by decide) (by decide)
      intro i
      have hw := bgsGuardRequest_words s i
      rw [hs.roundReg, hs.ownerReg, hs.leafReg, hs.stepReg, hs.treeReg, hs.currentLo, hs.currentHi, hs.currentTop,
        bgsGuardHeader_eq _ _ _ _ hr ho hl hstep] at hw
      exact hw
  have ht := Segment.ordinary h (hashBasesSteps bgsGuardReturn (s := post) (by rfl) (by rfl) (by rfl) trivial)
  have hpFrame : Frame s pre guardScratch :=
    Frame.of_constant_writes s bgsGuardRequest.res guardScratch (by decide +kernel)
  have heFrame : Frame pre post guardScratch := by
    apply Frame.of_hash
    intro i
    change guardScratch ((0x2200 : Word) + BitVec.ofNat 64 (8 * i.val)).toNat
    fin_cases i <;> decide
  have hstep' : s.getReg .x26 + 1 = BitVec.ofNat 64 (step + 1) := by
    rw [hs.stepReg]; exact word_addNat step 1
  have htop' : t.getReg .x23 = topBit64 (stepNode (step + 1) (h q)).2.2 := by
    change ((h q).extractLsb' 128 64 &&& (s.getReg .x26 + 1)) &&& 1#64 = _
    rw [hstep']
    exact altTopWord (h q) (step + 1) (by omega)
  have hlo' : t.getReg .x21 = (stepNode (step + 1) (h q)).1 := by
    unfold stepNode; split_ifs <;> rfl
  have hhi' : t.getReg .x22 = (stepNode (step + 1) (h q)).2.1 := by
    unfold stepNode; split_ifs <;> rfl
  refine ⟨t, _, (hp.trans he).trans ht, by decide, rfl,
    ⟨hs.treeReg, hs.roundReg, hs.ownerReg, hs.leafReg, hstep', hlo', hhi', htop', rfl, rfl⟩,
    rfl, rfl, rfl, rfl, rfl, hpFrame.trans heFrame⟩

private theorem guardStoreNode_mem (s : MachineState) (dst step : Nat) (cur : Node129)
    (hd : MemWord s 0x2468 (BitVec.ofNat 64 dst))
    (halign : dst % 8 = 0) (hbound : dst + 16 ≤ 0x1000)
    (hstep : s.getReg .x26 = BitVec.ofNat 64 step) (hstepLt : step < 14)
    (hlo : s.getReg .x21 = cur.1) (hhi : s.getReg .x22 = cur.2.1) :
    let t := bgsGuardStoreNode.res.toState s
    bgsGuardStoreNode.res.obligs s ∧
      t.pc = (if step % 2 = 1 then 0x1578 else 0x1594) ∧
      t.getReg .x30 = 0x2000 ∧
      MemNode t dst (node129To128 cur) ∧
      Frame s t (fun a => a = dst ∨ a = dst + 8) := by
  let t := bgsGuardStoreNode.res.toState s
  have hd0 : s.getMem 0x2468#64 = BitVec.ofNat 64 dst := hd
  have hdz : s.getMem 0x2468#64 + 0#64 = s.getMem 0x2468#64 := add_zero _
  have hd1 : s.getMem 0x2468#64 + 8#64 = BitVec.ofNat 64 (dst + 8) := by
    rw [hd0]; exact word_addNat dst 8
  have h0 : dst < 2 ^ 64 := (show dst < 0x1000 by omega).trans (by decide)
  have h1 : dst + 8 < 2 ^ 64 := (show dst + 8 < 0x1000 by omega).trans (by decide)
  have hw (a : Word) : t.getMem a =
      if a = BitVec.ofNat 64 (dst + 8) then cur.2.1
      else if a = BitVec.ofNat 64 dst then cur.1 else s.getMem a := by
    change (if a = s.getMem 0x2468#64 + 8#64 then s.getReg .x22
      else if a = s.getMem 0x2468#64 + 0#64 then s.getReg .x21 else s.getMem a) = _
    rw [hdz, hd1, hd0, hlo, hhi]
  have hob : bgsGuardStoreNode.res.obligs s := by
    simp only [bgsGuardStoreNode.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    rw [hdz, hd1, hd0]
    exact ⟨word_access (hbound.trans (by decide)) (by omega),
      word_access ((show dst + 8 ≤ 0x1000 by omega).trans (by decide)) halign⟩
  have hpc : t.pc = if step % 2 = 1 then 0x1578 else 0x1594 := by
    change (if (s.getReg .x26 &&& 1#64) == 0#64 then (0x1594 : Word) else 0x1578) = _
    rw [hstep]
    have hm : BitVec.ofNat 64 step &&& 1#64 = BitVec.ofNat 64 (step % 2) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hstepLt.trans (by decide : 14 < 2 ^ 64)),
        Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64), Nat.and_one_is_mod,
        Nat.mod_eq_of_lt ((Nat.mod_lt step (by decide)).trans (by decide : 2 < 2 ^ 64))]
    rw [hm]
    by_cases ho : step % 2 = 1
    · rw [ho]; rfl
    · have he : step % 2 = 0 := by omega
      rw [he]; rfl
  refine ⟨hob, hpc, rfl, ⟨?_, ?_⟩, ?_⟩
  · change t.getMem (BitVec.ofNat 64 dst) = cur.1
    rw [hw, if_neg (word_neNat h0 h1 (by omega)), if_pos rfl]
  · change t.getMem (BitVec.ofNat 64 (dst + 8)) = cur.2.1
    rw [hw, if_pos rfl]
  · intro j hj hnot
    rw [hw, if_neg (word_neNat hj h1 (fun e => hnot (Or.inr e))),
      if_neg (word_neNat hj h0 (fun e => hnot (Or.inl e)))]

private theorem guardStoreBit_mem (s : MachineState) (pos : Nat) (cur : Node129)
    (hpos : MemWord s 0x24c8 (BitVec.ofNat 64 pos)) (hposLt : pos < 64)
    (htop : s.getReg .x23 = topBit64 cur.2.2) :
    let t := bgsGuardStoreBit.res.toState s
    MemWord t 0x2408 (writeWideBit (s.getMem 0x2408) pos true cur) ∧
      MemWord t 0x24c8 (BitVec.ofNat 64 (pos + 1)) ∧
      Frame s t (fun a => a = 0x2408 ∨ a = 0x24c8) := by
  have hsh : (s.getMem 0x24c8).toNat % 64 = pos := by
    rw [show s.getMem 0x24c8 = _ from hpos, word_toNat_of_lt _ (hposLt.trans (by decide)),
      Nat.mod_eq_of_lt hposLt]
  refine ⟨?_, ?_, Frame.of_constant_writes s bgsGuardStoreBit.res _ (by decide +kernel)⟩
  · change s.getMem 0x2408 ||| (s.getReg .x23 <<< ((s.getMem 0x24c8).toNat % 64)) = _
    rw [htop, hsh]; rfl
  · change s.getMem 0x24c8 + 1 = _
    rw [show s.getMem 0x24c8 = _ from hpos]
    exact word_addNat pos 1

private theorem guardDone_pc (s : MachineState) (step limit : Nat)
    (hs : s.getReg .x26 = BitVec.ofNat 64 step) (hl : s.getReg .x27 = BitVec.ofNat 64 limit)
    (hb : step ≤ limit) (hlimit : limit < 14) :
    (bgsGuardDone.res.toState s).pc = if step < limit then 0x1598 else 0x160c := by
  change (if !BitVec.ult (s.getReg .x26) (s.getReg .x27) then (0x160c : Word) else 0x1598) = _
  rw [hs, hl]
  have hx : limit < 2 ^ 64 := hlimit.trans (by decide)
  simp only [BitVec.ult, word_toNat_of_lt _ (hb.trans_lt hx), word_toNat_of_lt _ hx]
  split <;> simp_all

private theorem guardCaptureStep (h : Hash) (s : MachineState) (tree : Word)
    (ri ow lf step capture limit dst pos : Nat) (target : Bool) (cur : Node129)
    (hp : s.pc = 0x1558) (hs : BgsGuardReady tree ri ow lf step cur s)
    (hc : BgsGuardControl target capture limit dst s)
    (hpos : target = true → step = capture → MemWord s 0x24c8 (BitVec.ofNat 64 pos))
    (hposLt : pos < 64)
    (hstep : step ≤ limit) (hcap : capture ≤ limit) (hlim : limit < 14)
    (ha : dst % 8 = 0) (hd : dst + 16 ≤ 0x1000) :
    let wide := decide (capture % 2 = 1)
    ∃ t c, Segment h s t c ∧ c.Fits 16 16 0 0 ∧
      t.pc = (if step < limit then 0x1598 else 0x160c) ∧
      BgsGuardReady tree ri ow lf step cur t ∧ BgsGuardControl target capture limit dst t ∧
      (if target && decide (step = capture) then GuardSaved t dst (s.getMem 0x2408) pos wide cur else True) ∧
      Frame s t (fun a => target = true ∧ step = capture ∧ guardWrites dst a) := by
  let wide := decide (capture % 2 = 1)
  let b := bgsGuardTarget.res.toState s
  have hb := Segment.ordinary h (signBlockSteps bgsGuardTarget (s := s)
    (signSlice_code (by decide) (by decide) (by decide)) (hp ▸ SymState.init_toState s) trivial)
  have hpc : b.pc = if target then 0x155c else 0x1594 := by
    change (if s.getReg .x24 == 0#64 then (0x1594 : Word) else 0x155c) = _
    rw [hc.targetReg]
    cases target <;> rfl
  have post (u : MachineState) (c : Cost) (hseg : Segment h s u c) (hcost : c.Fits 15 15 0 0)
      (hpu : u.pc = 0x1594) (hru : BgsGuardReady tree ri ow lf step cur u)
      (hcu : BgsGuardControl target capture limit dst u)
      (hm : if target && decide (step = capture) then GuardSaved u dst (s.getMem 0x2408) pos wide cur else True)
      (hf : Frame s u (fun a => target = true ∧ step = capture ∧ guardWrites dst a)) :
      ∃ t c, Segment h s t c ∧ c.Fits 16 16 0 0 ∧
        t.pc = (if step < limit then 0x1598 else 0x160c) ∧
        BgsGuardReady tree ri ow lf step cur t ∧ BgsGuardControl target capture limit dst t ∧
        (if target && decide (step = capture) then GuardSaved t dst (s.getMem 0x2408) pos wide cur else True) ∧
        Frame s t (fun a => target = true ∧ step = capture ∧ guardWrites dst a) := by
    let t := bgsGuardDone.res.toState u
    have hu : Segment h u t ⟨1, 1, 0, 0⟩ := Segment.ordinary h
      (signBlockSteps bgsGuardDone (s := u) (signSlice_code (by decide) (by decide) (by decide))
        (hpu ▸ SymState.init_toState u) trivial)
    refine ⟨t, _, hseg.trans hu, hcost.add (show (⟨1, 1, 0, 0⟩ : Cost).Fits 1 1 0 0 by decide),
      guardDone_pc u step limit hru.stepReg hcu.limitReg hstep hlim,
      ⟨hru.treeReg, hru.roundReg, hru.ownerReg, hru.leafReg, hru.stepReg, hru.currentLo,
        hru.currentHi, hru.currentTop, hru.inputBase, hru.outputBase⟩,
      ⟨hcu.targetReg, hcu.captureReg, hcu.limitReg, hcu.sigPtr⟩, ?_, hf⟩
    by_cases hsave : (target && decide (step = capture)) = true
    · rw [if_pos hsave] at hm ⊢
      exact ⟨⟨hm.node.1, hm.node.2⟩, hm.top, hm.posMem⟩
    · rw [if_neg hsave]; trivial
  cases target with
  | false =>
    exact post b _ hb (by decide) hpc
      ⟨hs.treeReg, hs.roundReg, hs.ownerReg, hs.leafReg, hs.stepReg, hs.currentLo,
        hs.currentHi, hs.currentTop, hs.inputBase, hs.outputBase⟩
      ⟨hc.targetReg, hc.captureReg, hc.limitReg, hc.sigPtr⟩ trivial (Frame.refl _ _)
  | true =>
    have hpb : b.pc = 0x155c := hpc
    let u := bgsGuardAtCapture.res.toState b
    have hu := Segment.ordinary h (signBlockSteps bgsGuardAtCapture (s := b)
      (signSlice_code (by decide) (by decide) (by decide)) (hpb ▸ SymState.init_toState b) trivial)
    have hpu : u.pc = if step = capture then 0x1560 else 0x1594 := by
      change (if s.getReg .x26 != s.getReg .x25 then (0x1594 : Word) else 0x1560) = _
      rw [hs.stepReg, hc.captureReg]
      by_cases he : step = capture
      · simp [he]
      · have hb : limit < 2 ^ 64 := hlim.trans (by decide)
        have hn := word_neNat (hstep.trans_lt hb) (hcap.trans_lt hb) he
        simp [he, hn]
    by_cases hsame : step = capture
    · let t1 := bgsGuardStoreNode.res.toState u
      obtain ⟨hob1, hpc1, h30, hnode1, hf1⟩ := guardStoreNode_mem u dst step cur hc.sigPtr ha hd
        hs.stepReg (hstep.trans_lt hlim) hs.currentLo hs.currentHi
      have ht1 := Segment.ordinary h (signBlockSteps bgsGuardStoreNode (s := u)
        (signSlice_code (by decide) (by decide) (by decide))
        ((hpu.trans (if_pos hsame)) ▸ SymState.init_toState u) hob1)
      have hposU : MemWord u 0x24c8 (BitVec.ofNat 64 pos) := hpos rfl hsame
      have hposT1 : MemWord t1 0x24c8 (BitVec.ofNat 64 pos) :=
        (hf1 0x24c8 (by decide) (by omega)).trans hposU
      have haccT1 : t1.getMem 0x2408 = s.getMem 0x2408 :=
        hf1 0x2408 (by decide) (by omega)
      have hdstT1 : MemWord t1 0x2468 (BitVec.ofNat 64 dst) :=
        (hf1 0x2468 (by decide) (by omega)).trans hc.sigPtr
      by_cases hodd : step % 2 = 1
      · have hwide : wide = true := by dsimp [wide]; rw [← hsame]; simp [hodd]
        let t2 := bgsGuardStoreBit.res.toState t1
        have ht2 : Segment h t1 t2 ⟨7, 7, 0, 0⟩ := by
          have hr := (pathRun_sound {} Images.signImage 0x1594 t1 _ _ _ _ bgsGuardStoreBit
            ((Oblig.all_iff t1 _).mp trivial)).1
          rw [x30Base_toState t1 0x1578 (hpc1.trans (if_pos hodd)) h30] at hr
          exact Segment.ordinary h hr
        obtain ⟨htop2, hpos2, hf2⟩ := guardStoreBit_mem t1 pos cur hposT1 hposLt hs.currentTop
        rw [haccT1] at htop2
        have hnode2 : MemNode t2 dst (node129To128 cur) :=
          hf2.node ((show dst + 8 < 0x1000 by omega).trans (by decide)) (by omega) (by omega) hnode1
        have hdst2 : MemWord t2 0x2468 (BitVec.ofNat 64 dst) :=
          (hf2 0x2468 (by decide) (by decide)).trans hdstT1
        refine post t2 _ (((hb.trans hu).trans ht1).trans ht2) (by decide) rfl
          ⟨hs.treeReg, hs.roundReg, hs.ownerReg, hs.leafReg, hs.stepReg, hs.currentLo,
            hs.currentHi, hs.currentTop, hs.inputBase, hs.outputBase⟩
          ⟨hc.targetReg, hc.captureReg, hc.limitReg, hdst2⟩ ?_ ?_
        · have hm' : GuardSaved t2 dst (s.getMem 0x2408) pos wide cur := by
            rw [hwide]; exact ⟨hnode2, htop2, hpos2⟩
          simpa only [hsame, decide_true, Bool.true_and, if_true] using hm'
        · exact (hf1.weaken (fun a ha' => ⟨rfl, hsame, ha'.elim Or.inl (fun e => Or.inr (Or.inl e))⟩)).trans
            (hf2.weaken (fun a ha' => ⟨rfl, hsame, Or.inr (Or.inr ha')⟩))
      · have hwide : wide = false := by dsimp [wide]; rw [← hsame]; simp [hodd]
        refine post t1 _ ((hb.trans hu).trans ht1) (by decide) (hpc1.trans (if_neg hodd))
          ⟨hs.treeReg, hs.roundReg, hs.ownerReg, hs.leafReg, hs.stepReg, hs.currentLo,
            hs.currentHi, hs.currentTop, hs.inputBase, hs.outputBase⟩
          ⟨hc.targetReg, hc.captureReg, hc.limitReg, hdstT1⟩ ?_ ?_
        · have hm' : GuardSaved t1 dst (s.getMem 0x2408) pos wide cur := by
            rw [hwide]; exact ⟨hnode1, haccT1, hposT1⟩
          simpa only [hsame, decide_true, Bool.true_and, if_true] using hm'
        · exact hf1.weaken (fun a ha' => ⟨rfl, hsame, ha'.elim Or.inl (fun e => Or.inr (Or.inl e))⟩)
    · refine post u _ (hb.trans hu) (by decide) (hpu.trans (if_neg hsame))
        ⟨hs.treeReg, hs.roundReg, hs.ownerReg, hs.leafReg, hs.stepReg, hs.currentLo,
          hs.currentHi, hs.currentTop, hs.inputBase, hs.outputBase⟩
        ⟨hc.targetReg, hc.captureReg, hc.limitReg, hc.sigPtr⟩ ?_ (Frame.refl _ _)
      simp [hsame]

theorem bgsGuardLoop (h : Hash) (s : MachineState) (tree : Word)
    (ri ow lf capture limit dst pos : Nat) (target : Bool) (start : Node129)
    (hp : s.pc = 0x1558) (hs : BgsGuardReady tree ri ow lf 0 start s)
    (hctl : BgsGuardControl target capture limit dst s)
    (hpos : target = true → MemWord s 0x24c8 (BitVec.ofNat 64 pos)) (hposLt : pos < 64)
    (hr : ri < 8) (ho : ow < 64) (hl : lf < 64) (hcap : capture ≤ limit) (hlim : limit < 14)
    (halign : dst % 8 = 0) (hbound : dst + 16 ≤ 0x1000) :
    let node := Spec.bgsGuardChainF h ri ow lf tree start 0
    let wide := decide (capture % 2 = 1)
    ∃ t c, Segment h s t c ∧ c.Fits (45 * limit + 16) (174 * limit + 16) limit limit ∧
      t.pc = 0x160c ∧ BgsGuardReady tree ri ow lf limit (node limit) t ∧
      BgsGuardControl target capture limit dst t ∧
      (target = true → GuardSaved t dst (s.getMem 0x2408) pos wide (node capture)) ∧
      Frame s t (fun a => guardScratch a ∨ target = true ∧ guardWrites dst a) := by
  let node := Spec.bgsGuardChainF h ri ow lf tree start 0
  let wide := decide (capture % 2 = 1)
  let written := fun a => guardScratch a ∨ target = true ∧ guardWrites dst a
  let inv := fun i t =>
    t.pc = 0x1558 ∧ BgsGuardReady tree ri ow lf i (node i) t ∧
    BgsGuardControl target capture limit dst t ∧
    (target = true → capture < i → GuardSaved t dst (s.getMem 0x2408) pos wide (node capture)) ∧
    (i ≤ capture → MemWord t 0x2408 (s.getMem 0x2408) ∧ (target = true → MemWord t 0x24c8 (BitVec.ofNat 64 pos))) ∧
    Frame s t written
  have hdst : dst + 8 < 2 ^ 64 := (show dst + 8 < 0x1000 by omega).trans (by decide)
  have carry (i : Nat) (t u : MachineState) (ht : inv i t)
      (hm : if target && decide (i = capture) then GuardSaved u dst (t.getMem 0x2408) pos wide (node i) else True)
      (hf : Frame t u (fun a => target = true ∧ i = capture ∧ guardWrites dst a))
      (htgt : target = true) (hbefore : capture ≤ i) :
      GuardSaved u dst (s.getMem 0x2408) pos wide (node capture) := by
    by_cases he : i = capture
    · have hsave : (target && decide (i = capture)) = true := by simp [htgt, he]
      rw [if_pos hsave, he] at hm
      have hmask : t.getMem 0x2408 = s.getMem 0x2408 := (ht.2.2.2.2.1 (by omega)).1
      rwa [hmask] at hm
    · have hsaved := ht.2.2.2.1 htgt (by omega)
      exact ⟨hf.node hdst (fun h => he h.2.1) (fun h => he h.2.1) hsaved.node,
        (hf 0x2408 (by decide) (fun h => he h.2.1)).trans hsaved.top,
        (hf 0x24c8 (by decide) (fun h => he h.2.1)).trans hsaved.posMem⟩
  have widen {t u : MachineState} {i : Nat}
      (hf : Frame t u (fun a => target = true ∧ i = capture ∧ guardWrites dst a)) :
      Frame t u written := hf.weaken (fun _ hw => Or.inr ⟨hw.1, hw.2.2⟩)
  have advance (i : Nat) (t : MachineState) (hi : i < limit) (ht : inv i t) :
      ∃ u c, Segment h t u c ∧ c.Fits 45 174 1 1 ∧ inv (i + 1) u := by
    obtain ⟨u, ca, hca, hcosta, hpc, hready, hcontrol, hmem, hframe⟩ :=
      guardCaptureStep h t tree ri ow lf i capture limit dst pos target (node i) ht.1 ht.2.1 ht.2.2.1
        (fun htgt heq => (ht.2.2.2.2.1 (by omega)).2 htgt) hposLt hi.le hcap hlim halign hbound
    obtain ⟨v, cb, hcb, hcostb, hpv, hrv, hf0, hf1, hf2, _, _, hfv⟩ :=
      bgsGuardLink_steps h tree ri ow lf i (node i) u (hpc.trans (if_pos hi)) hready hr ho hl (hi.trans hlim)
    have hnode : stepNode (i + 1) (h (reqBgsGuard ri ow lf i tree (node i))) = node (i + 1) := by
      calc
        _ = Spec.bgsGuardChainF h ri ow lf tree (node i) i 1 := rfl
        _ = node (i + 1) := by
          simpa only [Nat.zero_add] using Spec.bgsGuardChainF_add h ri ow lf tree start 0 i 1
    have hrv' : BgsGuardReady tree ri ow lf (i + 1) (node (i + 1)) v := hnode ▸ hrv
    have hctl' : BgsGuardControl target capture limit dst v :=
      ⟨hf0.trans hcontrol.targetReg, hf1.trans hcontrol.captureReg, hf2.trans hcontrol.limitReg,
        (hfv 0x2468 (by decide) (by decide)).trans hcontrol.sigPtr⟩
    refine ⟨v, _, hca.trans hcb, hcosta.add hcostb, hpv, hrv', hctl', ?_, ?_,
      (ht.2.2.2.2.2.trans (widen hframe)).trans (hfv.weaken (fun _ hw => Or.inl hw))⟩
    · intro htgt hbefore
      have hm := carry i t u ht hmem hframe htgt (by omega)
      refine ⟨hfv.node hdst (by unfold guardScratch; omega) (by unfold guardScratch; omega) hm.node,
        (hfv 0x2408 (by decide) (by decide)).trans hm.top,
        (hfv 0x24c8 (by decide) (by decide)).trans hm.posMem⟩
    · intro hi'
      refine ⟨(hfv 0x2408 (by decide) (by decide)).trans
        ((hframe 0x2408 (by decide) (fun h => by have := h.2.1; omega)).trans (ht.2.2.2.2.1 (by omega)).1),
        fun htgt => (hfv 0x24c8 (by decide) (by decide)).trans
        ((hframe 0x24c8 (by decide) (fun h => by have := h.2.1; omega)).trans ((ht.2.2.2.2.1 (by omega)).2 htgt))⟩
  have hinit : inv 0 s :=
    ⟨hp, hs, hctl, fun _ h => False.elim (Nat.not_lt_zero _ h), fun _ => ⟨rfl, hpos⟩, Frame.refl _ _⟩
  obtain ⟨t, c, ht, hc, hdone⟩ := countedLoop h inv 45 174 1 1 advance s hinit
  obtain ⟨u, ca, ha, hcost, hpc, hready, hcontrol, hmem, hframe⟩ :=
    guardCaptureStep h t tree ri ow lf limit capture limit dst pos target (node limit)
      hdone.1 hdone.2.1 hdone.2.2.1
      (fun htgt heq => (hdone.2.2.2.2.1 (by omega)).2 htgt) hposLt le_rfl hcap hlim halign hbound
  refine ⟨u, c.add ca, ht.trans ha, ?_, hpc.trans (if_neg (Nat.lt_irrefl _)), hready, hcontrol,
    fun htgt => carry limit t u hdone hmem hframe htgt hcap, hdone.2.2.2.2.2.trans (widen hframe)⟩
  simpa only [Nat.one_mul, Nat.add_zero] using hc.add hcost

/-! ### Guard Init (`0x1524..0x1558`) & BGS Leaf Hash (`0x160c..0x169c`) -/

structure BgsLeafMeta (owner leaf limit exponent dst : Nat) (s : MachineState) : Prop where
  targetOwner : MemWord s 0x2458 (BitVec.ofNat 64 owner)
  targetLeaf : MemWord s 0x2460 (BitVec.ofNat 64 leaf)
  guardLimit : MemWord s 0x24c0 (BitVec.ofNat 64 limit)
  guardExp : MemWord s 0x2310 (BitVec.ofNat 64 exponent)
  signature : MemWord s 0x2468 (BitVec.ofNat 64 dst)

private theorem guardOwner_pc (s : MachineState) (x y : Nat)
    (hx : s.getReg .x18 = BitVec.ofNat 64 x) (hy : s.getReg .x5 = BitVec.ofNat 64 y)
    (hb : x < 64) (hc : y < 64) :
    (guardCheckOwner.res.toState s).pc = if x = y then 0x1538 else 0x1544 := by
  change (if s.getReg .x18 != s.getReg .x5 then (0x1544 : Word) else 0x1538) = _
  rw [hx, hy]
  by_cases he : x = y
  · simp [he]
  · have hn := word_neNat (hb.trans (by decide)) (hc.trans (by decide)) he
    simp [he, hn]

private theorem guardLeaf_pc (s : MachineState) (x y : Nat)
    (hx : s.getReg .x19 = BitVec.ofNat 64 x) (hym : MemWord s 0x2460 (BitVec.ofNat 64 y))
    (hb : x < 64) (hc : y < 64) :
    (guardCheckLeaf.res.toState s).pc = if x = y then 0x1540 else 0x1544 := by
  change (if s.getReg .x19 != s.getMem 0x2460 then (0x1544 : Word) else 0x1540) = _
  rw [hx, show s.getMem 0x2460 = _ from hym]
  by_cases he : x = y
  · simp [he]
  · have hn := word_neNat (hb.trans (by decide)) (hc.trans (by decide)) he
    simp [he, hn]

private theorem guardTarget_steps (h : Hash) (s : MachineState) (x y u v : Nat)
    (hp : s.pc = 0x1534) (hx : s.getReg .x18 = BitVec.ofNat 64 x)
    (hy : s.getReg .x19 = BitVec.ofNat 64 y) (hu : s.getReg .x5 = BitVec.ofNat 64 u)
    (hv : MemWord s 0x2460 (BitVec.ofNat 64 v)) (ht : s.getReg .x30 = 0x2000) (hz : s.getReg .x24 = 0)
    (hxb : x < 64) (hyb : y < 64) (hub : u < 64) (hvb : v < 64) :
    ∃ t c, Segment h s t c ∧ c.Fits 4 4 0 0 ∧ t.pc = 0x1544 ∧
      t.getReg .x24 = (if x = u ∧ y = v then 1 else 0) ∧ t.mem = s.mem ∧
      (∀ r ∈ ([.x3, .x8, .x9, .x18, .x19, .x21, .x22, .x23, .x31] : List Reg), t.getReg r = s.getReg r) := by
  let t := guardCheckOwner.res.toState s
  have ha := Segment.ordinary h (signBlockSteps guardCheckOwner (s := s)
    (signSlice_code (by decide) (by decide) (by decide)) (hp ▸ SymState.init_toState s) trivial)
  have hta := guardOwner_pc s x u hx hu hxb hub
  by_cases hoa : x = u
  · have hpt := hta.trans (if_pos hoa)
    let w := guardCheckLeaf.res.toState t
    have hb := Segment.ordinary h (signBlockSteps guardCheckLeaf (s := t)
      (signSlice_code (by decide) (by decide) (by decide)) (x30Base_toState t 0x1538 hpt ht) trivial)
    have hwb := guardLeaf_pc t y v hy hv hyb hvb
    by_cases hlf : y = v
    · let z := guardMark.res.toState w
      have hc := Segment.ordinary h (blockSteps guardMark (hwb.trans (if_pos hlf)) trivial)
      refine ⟨z, _, (ha.trans hb).trans hc, by decide, rfl, ?_, rfl, ?_⟩
      · rw [if_pos ⟨hoa, hlf⟩]; rfl
      · intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · refine ⟨w, _, ha.trans hb, by decide, hwb.trans (if_neg hlf), ?_, rfl, ?_⟩
      · rw [if_neg (fun h => hlf h.2)]; exact hz
      · intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · refine ⟨t, _, ha, by decide, hta.trans (if_neg hoa), ?_, rfl, ?_⟩
    · rw [if_neg (fun h => hoa h.1)]; exact hz
    · intro r _; cases r <;> rfl

/-- Initialize the guard loop from 128-bit leaf secret `(x21, x22)` (with `top = 0`). -/
theorem bgsGuardInit_steps (h : Hash) (s : MachineState) (tree : Word)
    (ri ow lf targetOwner targetLeaf limit exponent dst : Nat) (leafSk : Node)
    (hp : s.pc = 0x1524) (hs : BgsLeafRegs tree ri ow lf s)
    (hm : BgsLeafMeta targetOwner targetLeaf limit exponent dst s)
    (hlo : s.getReg .x21 = leafSk.1) (hhi : s.getReg .x22 = leafSk.2)
    (how : ow < 64) (hlf : lf < 64) (hto : targetOwner < 64) (htl : targetLeaf < 64)
    (he : exponent ≤ limit) :
    let target := decide (ow = targetOwner ∧ lf = targetLeaf)
    ∃ t c, Segment h s t c ∧ c.Fits 14 14 0 0 ∧ t.pc = 0x1558 ∧
      BgsGuardReady tree ri ow lf 0 (node128To129 leafSk) t ∧
      BgsGuardControl target (limit - exponent) limit dst t ∧ t.mem = s.mem := by
  let u := guardLoad.res.toState s
  have hp₁ := Segment.ordinary h (blockSteps guardLoad hp trivial)
  obtain ⟨v, c, hv, hc, hpv, htarget, hmem, hregs⟩ :=
    guardTarget_steps h u ow lf targetOwner targetLeaf rfl hs.ownerReg hs.leafReg hm.targetOwner
      hm.targetLeaf rfl rfl how hlf hto htl
  have keep (a : Word) : v.getMem a = s.getMem a := congrFun hmem a
  let t := guardInit.res.toState v
  have ht := Segment.ordinary h (blockSteps guardInit hpv trivial)
  have hlow : t.getReg .x21 = (node128To129 leafSk).1 := (hregs .x21 (by decide)).trans hlo
  have hhigh : t.getReg .x22 = (node128To129 leafSk).2.1 := (hregs .x22 (by decide)).trans hhi
  have htt : t.getReg .x23 = topBit64 (node128To129 leafSk).2.2 := (hregs .x23 (by decide)).trans rfl
  have hbound : t.getReg .x27 = BitVec.ofNat 64 limit := (keep 0x24c0).trans hm.guardLimit
  have hcap : t.getReg .x25 = BitVec.ofNat 64 (limit - exponent) := by
    change v.getMem 0x24c0 - v.getMem 0x2310 = _
    rw [keep, keep, show s.getMem 0x24c0 = _ from hm.guardLimit, show s.getMem 0x2310 = _ from hm.guardExp]
    conv_lhs => rw [show limit = limit - exponent + exponent by omega, ← word_addNat]
    exact add_sub_cancel_right _ _
  have hctl : BgsGuardControl (decide (ow = targetOwner ∧ lf = targetLeaf)) (limit - exponent) limit dst t := by
    refine ⟨?_, hcap, hbound, (keep 0x2468).trans hm.signature⟩
    change v.getReg .x24 = _
    rw [htarget]
    by_cases h' : ow = targetOwner ∧ lf = targetLeaf <;> simp [h']
  refine ⟨t, _, (hp₁.trans hv).trans ht, ?_, rfl,
    ⟨(hregs .x8 (by decide)).trans hs.treeReg, (hregs .x9 (by decide)).trans hs.roundReg,
      (hregs .x18 (by decide)).trans hs.ownerReg, (hregs .x19 (by decide)).trans hs.leafReg,
      rfl, hlow, hhigh, htt, (hregs .x31 (by decide)).trans hs.inputBase,
      (hregs .x3 (by decide)).trans hs.outputBase⟩,
    hctl, hmem⟩
  have h1 : (⟨guardLoad.res.steps, guardLoad.res.cycles, 0, 0⟩ : Cost).Fits 4 4 0 0 := by decide
  have h2 : (⟨guardInit.res.steps, guardInit.res.cycles, 0, 0⟩ : Cost).Fits 5 5 0 0 := by decide
  obtain ⟨a0, a1, a2, a3⟩ := (h1.add hc).add h2
  exact ⟨by dsimp only [Cost.add] at *; omega, by dsimp only [Cost.add] at *; omega,
    by dsimp only [Cost.add] at *; omega, by dsimp only [Cost.add] at *; omega⟩

shrincs_block bgsLeafRequest := pathRun {noAlias := true} Images.signImage 0 27 0x160c hashBases
shrincs_block bgsLeafStore := pathRun {} Images.signImage 0x1488 11 0x1674 hashBases

private def bgsLeafHeader (ri ow lf : Word) : Word :=
  8 ||| (ri <<< 8) ||| (ow <<< 12) ||| (lf <<< 18)

private theorem bgsLeafHeader_eq (ri ow lf : Nat) (hr : ri < 8) (ho : ow < 64) (hl : lf < 64) :
    bgsLeafHeader (BitVec.ofNat 64 ri) (BitVec.ofNat 64 ow) (BitVec.ofNat 64 lf) = w0BgsLeaf ri ow lf := by
  have ha : 8 + ri * 2 ^ 8 < 2 ^ 12 := by omega
  have hb : 8 + ri * 2 ^ 8 + ow * 2 ^ 12 < 2 ^ 18 := by omega
  have hc : 8 + ri * 2 ^ 8 + ow * 2 ^ 12 + lf * 2 ^ 18 < 2 ^ 24 := by omega
  change ((BitVec.ofNat 64 8 ||| (BitVec.ofNat 64 ri <<< 8)) ||| (BitVec.ofNat 64 ow <<< 12)) |||
    (BitVec.ofNat 64 lf <<< 18) = _
  rw [word_or_shift 8 ri 8 (by decide) (ha.trans (by decide)),
    word_or_shift _ ow 12 ha (hb.trans (by decide)),
    word_or_shift _ lf 18 hb (hc.trans (by decide))]
  unfold w0BgsLeaf
  rw [Nat.mod_eq_of_lt (hr.trans (by decide : 8 < 16)), Nat.mod_eq_of_lt ho, Nat.mod_eq_of_lt hl]
  simp only [Nat.mul_comm ri, Nat.mul_comm ow, Nat.mul_comm lf]

private theorem bgsLeafAddr (s : MachineState) (lf base off : Nat)
    (hl : s.getReg .x19 = BitVec.ofNat 64 lf) :
    (s.getReg .x19 <<< 5) + BitVec.ofNat 64 (base + off) =
      BitVec.ofNat 64 (base + 32 * lf + off) := by
  rw [hl, word_shiftNat, word_addNat]
  congr 1; omega

private theorem bgsLeafRequest_obligs {s : MachineState} {lf : Nat}
    (hl : s.getReg .x19 = BitVec.ofNat 64 lf) (hlt : lf < 64) :
    bgsLeafRequest.res.obligs s := by
  have ok (o : Nat) (ho : o ≤ 16) (hm : o % 8 = 0) :
      accessValid ((s.getReg .x19 <<< 5) + BitVec.ofNat 64 (0x3000 + o)) 8 = true := by
    rw [bgsLeafAddr s lf 0x3000 o hl]
    exact word_access (by change 0x3000 + 32 * lf + o + 8 ≤ 16777216; omega) (by omega)
  have distinct (o lo : Nat) (ho : o ≤ 16) (hlo : lo < 0x3000) :
      (s.getReg .x19 <<< 5) + BitVec.ofNat 64 (0x3000 + o) ≠ BitVec.ofNat 64 lo := by
    rw [bgsLeafAddr s lf 0x3000 o hl]
    have hb : 0x3000 + 32 * lf + o < 0x3800 := by omega
    exact word_neNat (hb.trans (by decide)) (hlo.trans (by decide)) (by omega)
  simp only [bgsLeafRequest.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
  repeat' apply And.intro
  · exact distinct 16 0x2000 (by decide) (by decide)
  · exact distinct 16 0x2008 (by decide) (by decide)
  · exact distinct 16 0x2010 (by decide) (by decide)
  · exact distinct 16 0x2018 (by decide) (by decide)
  · exact distinct 16 0x2020 (by decide) (by decide)
  · exact distinct 16 0x2028 (by decide) (by decide)
  · exact distinct 16 0x2030 (by decide) (by decide)
  · exact ok 16 (by decide) (by decide)
  · exact distinct 8 0x2000 (by decide) (by decide)
  · exact distinct 8 0x2008 (by decide) (by decide)
  · exact distinct 8 0x2010 (by decide) (by decide)
  · exact distinct 8 0x2018 (by decide) (by decide)
  · exact distinct 8 0x2020 (by decide) (by decide)
  · exact ok 8 (by decide) (by decide)
  · exact distinct 0 0x2000 (by decide) (by decide)
  · exact distinct 0 0x2008 (by decide) (by decide)
  · exact distinct 0 0x2010 (by decide) (by decide)
  · exact distinct 0 0x2018 (by decide) (by decide)
  · exact ok 0 (by decide) (by decide)

private theorem bgsLeafRequest_words (s : MachineState) (i : Fin 8) :
    MemWord (bgsLeafRequest.res.toState s) (0x2000 + 8 * i.val)
      (let a := s.getReg .x19 <<< 5
      ![bgsLeafHeader (s.getReg .x9) (s.getReg .x18) (s.getReg .x19), s.getReg .x8,
        s.getReg .x21, s.getReg .x22, s.getMem (a + 0x3000), s.getMem (a + 0x3008), s.getReg .x23, s.getMem (a + 0x3010)] i) := by
  fin_cases i <;> rfl

private theorem bgsLeafStore_frame (s : MachineState) (lf : Nat)
    (hi : s.getReg .x19 = BitVec.ofNat 64 lf) (hlt : lf < 64) (ans : BitVec 256)
    (hn : MemNode s 0x2200 (loNode ans)) :
    let dst := 0x4000 + 32 * lf
    let t := bgsLeafStore.res.toState s
    bgsLeafStore.res.obligs s ∧ MemNode129 t dst (node128To129 (loNode ans)) ∧
      Frame s t (fun a => a = dst ∨ a = dst + 8 ∨ a = dst + 16) := by
  let dst := 0x4000 + 32 * lf
  have ha (off : Nat) :
      (s.getReg .x19 <<< 5) + BitVec.ofNat 64 (0x4000 + off) = BitVec.ofNat 64 (dst + off) :=
    bgsLeafAddr s lf 0x4000 off hi
  have ha0 := ha 0; simp only [Nat.add_zero] at ha0
  change (s.getReg .x19 <<< 5) + 0x4000#64 = BitVec.ofNat 64 dst at ha0
  have ha8 : (s.getReg .x19 <<< 5) + 0x4008#64 = BitVec.ofNat 64 (dst + 8) := ha 8
  have ha16 : (s.getReg .x19 <<< 5) + 0x4010#64 = BitVec.ofNat 64 (dst + 16) := ha 16
  have hbound : dst + 16 < 0x4800 := by dsimp [dst]; omega
  have hb (off : Nat) (hoff : off ≤ 16) (halign : off % 8 = 0) :
      accessValid (BitVec.ofNat 64 (dst + off)) 8 = true :=
    word_access (by change dst + off + 8 ≤ 16777216; omega) (by dsimp [dst]; omega)
  have hob : bgsLeafStore.res.obligs s := by
    change accessValid ((s.getReg .x19 <<< 5) + 0x4010#64) 8 = true ∧
      accessValid ((s.getReg .x19 <<< 5) + 0x4008#64) 8 = true ∧
      accessValid ((s.getReg .x19 <<< 5) + 0x4000#64) 8 = true
    rw [ha16, ha8, ha0]
    exact ⟨hb 16 (by decide) (by decide), hb 8 (by decide) (by decide), hb 0 (by decide) (by decide)⟩
  have hw (a : Word) : (bgsLeafStore.res.toState s).getMem a =
      if a = BitVec.ofNat 64 (dst + 16) then topBit64 (node128To129 (loNode ans)).2.2
      else if a = BitVec.ofNat 64 (dst + 8) then (node128To129 (loNode ans)).2.1
      else if a = BitVec.ofNat 64 dst then (node128To129 (loNode ans)).1 else s.getMem a := by
    change (if a = (s.getReg .x19 <<< 5) + 0x4010#64 then (0 : Word)
      else if a = (s.getReg .x19 <<< 5) + 0x4008#64 then s.getMem 0x2208
      else if a = (s.getReg .x19 <<< 5) + 0x4000#64 then s.getMem 0x2200 else s.getMem a) = _
    rw [ha16, ha8, ha0, show s.getMem 0x2200 = _ from hn.1, show s.getMem 0x2208 = _ from hn.2]
    rfl
  exact ⟨hob, nodeStore129 (hbound.trans (by decide)) hw⟩

/-- Hash a leaf (narrow 128-bit output stored with `top = 0`). -/
theorem bgsLeaf_steps (h : Hash) (s : MachineState) (tree : Word) (ri ow lf step : Nat)
    (guard child : Node129) (hp : s.pc = 0x160c) (hs : BgsGuardReady tree ri ow lf step guard s)
    (hr : ri < 8) (ho : ow < 64) (hl : lf < 64)
    (hc : MemNode129 s (0x3000 + 32 * lf) child) :
    let node := node128To129 (loNode (h (reqBgsLeaf ri ow lf tree guard child)))
    ∃ t c, Segment h s t c ∧ c.Fits 36 165 1 1 ∧ t.pc = 0x1488 ∧
      BgsLeafRegs tree ri ow (lf + 1) t ∧ MemNode129 t (0x4000 + 32 * lf) node ∧
      Frame s t (fun a => guardScratch a ∨ a = 0x4000 + 32 * lf ∨
        a = 0x4000 + 32 * lf + 8 ∨ a = 0x4000 + 32 * lf + 16) := by
  let pre := bgsLeafRequest.res.toState s
  let q := reqBgsLeaf ri ow lf tree guard child
  let ans := h q
  let post := writeHash pre ans
  let t := bgsLeafStore.res.toState post
  have hobl := bgsLeafRequest_obligs hs.leafReg hl
  have hpre := Segment.ordinary h (hashBasesSteps bgsLeafRequest hp hs.inputBase hs.outputBase hobl)
  have he : Segment h pre post ⟨1, 130, 1, 1⟩ := by
    apply Segment.hash h (blocks_ecall bgsLeafRequest s hobl rfl) (by rfl)
    · exact hashArgumentsValid_one (by rfl) (by rfl) (by rfl : _ = 0x2200#64) (by decide) (by decide)
    · apply hashInput_one (a := 0x2000) (by rfl) (by rfl) (by decide) (by decide)
      intro i
      have hw := bgsLeafRequest_words s i
      have hchild0 : s.getMem ((s.getReg .x19 <<< 5) + 0x3000) = child.1 := by
        change s.getMem ((s.getReg .x19 <<< 5) + BitVec.ofNat 64 (0x3000 + 0)) = _
        rw [bgsLeafAddr s lf 0x3000 0 hs.leafReg, Nat.add_zero]; exact hc.1
      have hchild1 : s.getMem ((s.getReg .x19 <<< 5) + 0x3008) = child.2.1 := by
        change s.getMem ((s.getReg .x19 <<< 5) + BitVec.ofNat 64 (0x3000 + 8)) = _
        rw [bgsLeafAddr s lf 0x3000 8 hs.leafReg]; exact hc.2.1
      have hchild2 : s.getMem ((s.getReg .x19 <<< 5) + 0x3010) = topBit64 child.2.2 := by
        change s.getMem ((s.getReg .x19 <<< 5) + BitVec.ofNat 64 (0x3000 + 16)) = _
        rw [bgsLeafAddr s lf 0x3000 16 hs.leafReg]; exact hc.2.2
      dsimp only at hw
      rw [hchild0, hchild1, hchild2, hs.roundReg, hs.ownerReg, hs.leafReg, hs.treeReg, hs.currentLo,
        hs.currentHi, hs.currentTop, bgsLeafHeader_eq _ _ _ hr ho hl] at hw
      exact hw
  obtain ⟨hob, hn, hf⟩ := bgsLeafStore_frame post lf hs.leafReg hl ans ⟨rfl, rfl⟩
  have ht := Segment.ordinary h (hashBasesSteps bgsLeafStore (s := post) (by rfl) (by rfl) (by rfl) hob)
  have hreq := Frame.of_constant_writes s bgsLeafRequest.res guardScratch (by decide +kernel)
  have hhash : Frame pre post guardScratch := (hashOutputFrame pre ans rfl).weaken (fun _ hw => Or.inr hw)
  have hframe := (hreq.trans hhash).weaken (fun _ hw => Or.inl hw :
    ∀ a, guardScratch a → guardScratch a ∨ a = 0x4000 + 32 * lf ∨
      a = 0x4000 + 32 * lf + 8 ∨ a = 0x4000 + 32 * lf + 16)
  refine ⟨t, _, (hpre.trans he).trans ht, by decide, rfl, ⟨hs.treeReg, hs.roundReg, hs.ownerReg, ?_, rfl, rfl⟩,
    hn, hframe.trans (hf.weaken (fun _ hw => Or.inr hw))⟩
  change s.getReg .x19 + 1 = _
  rw [hs.leafReg]
  exact word_addNat lf 1

/-! ### Owner Leaves Loop (Pairwise `two_seeds`, `0x1488..0x169c`) -/

shrincs_block bgsLeafBranch := symRunAux {} (signSlice 0x1488 3) 0x1488 3 SymState.init

structure BgsOwnerLeavesReady (tree : Word) (ri ow lf n : Nat) (s : MachineState) : Prop where
  pc : s.pc = 0x1488
  regs : BgsLeafRegs tree ri ow lf s
  leafCount : MemWord s 0x24b0 (BitVec.ofNat 64 n)

private theorem bgsLeafBranch_pc (s : MachineState) (leaf n : Nat)
    (hl : s.getReg .x19 = BitVec.ofNat 64 leaf) (hm : MemWord s 0x24b0 (BitVec.ofNat 64 n))
    (hbound : leaf ≤ n) (hn : n ≤ 64) :
    (bgsLeafBranch.res.toState s).pc = if leaf < n then 0x1494 else 0x169c := by
  change (if !BitVec.ult (s.getReg .x19) (s.getMem 0x24b0) then (0x169c : Word) else 0x1494) = _
  rw [hl, show s.getMem 0x24b0 = _ from hm]
  have hb : n < 2 ^ 64 := hn.trans_lt (by decide)
  simp only [BitVec.ult, word_toNat_of_lt _ (hbound.trans_lt hb), word_toNat_of_lt _ hb]
  split <;> simp_all

private def bgsLeafWrites (ow lf target idx dst a : Nat) : Prop :=
  bgsPrfScratch a ∨ (ow = target ∧ lf = idx ∧ guardWrites dst a) ∨
    a = 0x4000 + 32 * lf ∨ a = 0x4000 + 32 * lf + 8 ∨ a = 0x4000 + 32 * lf + 16

private theorem BgsLeafMeta.keep {s t : MachineState} {target idx limit e dst : Nat} {writes : Nat → Prop}
    (h : BgsLeafMeta target idx limit e dst s) (hf : Frame s t writes)
    (h₁ : ¬ writes 0x2458) (h₂ : ¬ writes 0x2460) (h₃ : ¬ writes 0x24c0)
    (h₄ : ¬ writes 0x2310) (h₅ : ¬ writes 0x2468) :
    BgsLeafMeta target idx limit e dst t :=
  ⟨(hf _ (by decide) h₁).trans h.targetOwner, (hf _ (by decide) h₂).trans h.targetLeaf,
    (hf _ (by decide) h₃).trans h.guardLimit, (hf _ (by decide) h₄).trans h.guardExp,
    (hf _ (by decide) h₅).trans h.signature⟩

private theorem bgsLeafBody_steps (h : Hash) (s : MachineState) (tree : Word)
    (ri ow lf n target idx limit exponent dst pos : Nat) (leafSk : Node) (child : Node129)
    (hp : s.pc = 0x1524) (hregs : BgsLeafRegs tree ri ow lf s)
    (hleafCnt : MemWord s 0x24b0 (BitVec.ofNat 64 n))
    (hm : BgsLeafMeta target idx limit exponent dst s)
    (hlo : s.getReg .x21 = leafSk.1) (hhi : s.getReg .x22 = leafSk.2)
    (hpos : ow = target ∧ lf = idx → MemWord s 0x24c8 (BitVec.ofNat 64 pos)) (hposLt : pos < 64)
    (hchild : MemNode129 s (0x3000 + 32 * lf) child)
    (hr : ri < 8) (ho : ow < 64) (hlf : lf < 64)
    (hto : target < 64) (htl : idx < 64) (he : exponent ≤ limit) (hlim : limit < 14)
    (ha : dst % 8 = 0) (hd : dst + 16 ≤ 0x1000) :
    let node := Spec.bgsGuardChainF h ri ow lf tree (node128To129 leafSk) 0
    let wide := decide ((limit - exponent) % 2 = 1)
    ∃ t c, Segment h s t c ∧ c.Fits (66 + 45 * limit) (195 + 174 * limit) (limit + 1) (limit + 1) ∧
      BgsOwnerLeavesReady tree ri ow (lf + 1) n t ∧
      MemNode129 t (0x4000 + 32 * lf) (node128To129 (loNode (h (reqBgsLeaf ri ow lf tree (node limit) child)))) ∧
      (ow = target ∧ lf = idx → GuardSaved t dst (s.getMem 0x2408) pos wide (node (limit - exponent))) ∧
      Frame s t (fun a => guardScratch a ∨ (ow = target ∧ lf = idx ∧ guardWrites dst a) ∨
        a = 0x4000 + 32 * lf ∨ a = 0x4000 + 32 * lf + 8 ∨ a = 0x4000 + 32 * lf + 16) := by
  let node := Spec.bgsGuardChainF h ri ow lf tree (node128To129 leafSk) 0
  let wide := decide ((limit - exponent) % 2 = 1)
  obtain ⟨v, cv, hsv, hcv, hpv, hvReady, hvCtrl, hvMem⟩ :=
    bgsGuardInit_steps h s tree ri ow lf target idx limit exponent dst leafSk hp hregs hm hlo hhi
      ho hlf hto htl he
  let selected := decide (ow = target ∧ lf = idx)
  have hposV : selected = true → MemWord v 0x24c8 (BitVec.ofNat 64 pos) := fun hsel =>
    (congrFun hvMem 0x24c8).trans (hpos (of_decide_eq_true hsel))
  obtain ⟨w, cw, hvw, hcw, hpw, hwReady, _, hcap, hwFrame⟩ :=
    bgsGuardLoop h v tree ri ow lf (limit - exponent) limit dst pos selected (node128To129 leafSk)
      hpv hvReady hvCtrl hposV hposLt hr ho hlf (Nat.sub_le _ _) hlim ha hd
  let bodyWrites := fun a => guardScratch a ∨ (ow = target ∧ lf = idx ∧ guardWrites dst a) ∨
    a = 0x4000 + 32 * lf ∨ a = 0x4000 + 32 * lf + 8 ∨ a = 0x4000 + 32 * lf + 16
  have hf1 : Frame s v bodyWrites := fun a _ _ => congrFun hvMem (BitVec.ofNat 64 a)
  have hf2 : Frame v w bodyWrites := hwFrame.weaken (fun a h' => by
    rcases h' with h' | ⟨hsel, h'⟩
    · exact Or.inl h'
    · exact Or.inr (Or.inl ⟨(of_decide_eq_true hsel).1, (of_decide_eq_true hsel).2, h'⟩))
  have hf0 := hf1.trans hf2
  have hbound : 0x3000 + 32 * lf + 16 < 0x3800 := by omega
  have hnode := hf0.node129 (hbound.trans (by decide))
    (by unfold bodyWrites guardScratch guardWrites; omega)
    (by unfold bodyWrites guardScratch guardWrites; omega)
    (by unfold bodyWrites guardScratch guardWrites; omega) hchild
  obtain ⟨t, ct, hwt, hct, hpt, htRegs, htNode, htFrame⟩ :=
    bgsLeaf_steps h w tree ri ow lf limit (node limit) child hpw hwReady hr ho hlf hnode
  have hframe := hf0.trans (htFrame.weaken (fun _ h' => h'.elim Or.inl (fun h' => Or.inr (Or.inr h'))))
  refine ⟨t, _, (hsv.trans hvw).trans hwt, ?_,
    ⟨hpt, htRegs, (hframe 0x24b0 (by decide) (by unfold bodyWrites guardScratch guardWrites; omega)).trans hleafCnt⟩,
    htNode, ?_, hframe⟩
  · obtain ⟨h0, h1, h2, h3⟩ := (hcv.add hcw).add hct
    exact ⟨by dsimp only [Cost.add] at *; omega, by dsimp only [Cost.add] at *; omega,
      by dsimp only [Cost.add] at *; omega, by dsimp only [Cost.add] at *; omega⟩
  · intro hsel
    have hh := hcap (decide_eq_true hsel)
    have hacc : v.getMem 0x2408 = s.getMem 0x2408 := congrFun hvMem 0x2408
    rw [hacc] at hh
    have hb : dst + 8 < 0x1000 := by omega
    exact ⟨htFrame.node (hb.trans (by decide)) (by unfold guardScratch; omega) (by unfold guardScratch; omega) hh.node,
      (htFrame 0x2408 (by decide) (by unfold guardScratch; omega)).trans hh.top,
      (htFrame 0x24c8 (by decide) (by unfold guardScratch; omega)).trans hh.posMem⟩

def bgsLeavesWrites (ow target dst a : Nat) : Prop :=
  bgsPrfScratch a ∨ (ow = target ∧ guardWrites dst a) ∨ (0x4000 ≤ a ∧ a < 0x4800)

/-- Build one pair of leaves `(2*k, 2*k+1)` using a single `PRF_BGS` call. -/
private theorem bgsBuildLeafPair (h : Hash) (s : MachineState) (tree : Word)
    (ri ow k m target idx limit exponent dst pos : Nat) (seed : Node) (ch0 ch1 : Node129)
    (hs : BgsOwnerLeavesReady tree ri ow (2 * k) (2 * m) s)
    (hm : BgsLeafMeta target idx limit exponent dst s) (hk : MemNode s 0 seed)
    (hpos : ow = target → idx = 2 * k ∨ idx = 2 * k + 1 → MemWord s 0x24c8 (BitVec.ofNat 64 pos))
    (hposLt : pos < 64)
    (hc0 : MemNode129 s (0x3000 + 32 * (2 * k)) ch0)
    (hc1 : MemNode129 s (0x3000 + 32 * (2 * k + 1)) ch1)
    (hr : ri < 8) (ho : ow < 64) (hkm : k < m) (hm32 : m ≤ 32)
    (hto : target < 64) (htl : idx < 64) (he : exponent ≤ limit) (hlim : limit < 14)
    (ha : dst % 8 = 0) (hmin : 16 ≤ dst) (hd : dst + 16 ≤ 0x1000) :
    let sk0 := Spec.bgsSkLeafF h seed tree ri ow (2 * k)
    let sk1 := Spec.bgsSkLeafF h seed tree ri ow (2 * k + 1)
    let g0 := Spec.bgsGuardChainF h ri ow (2 * k) tree sk0 0
    let g1 := Spec.bgsGuardChainF h ri ow (2 * k + 1) tree sk1 0
    let wide := decide ((limit - exponent) % 2 = 1)
    ∃ t c, Segment h s t c ∧ c.Fits (179 + 90 * limit) (566 + 348 * limit) (2 * limit + 3) (2 * limit + 3) ∧
      BgsOwnerLeavesReady tree ri ow (2 * (k + 1)) (2 * m) t ∧
      MemNode129 t (0x4000 + 32 * (2 * k)) (node128To129 (loNode (h (reqBgsLeaf ri ow (2 * k) tree (g0 limit) ch0)))) ∧
      MemNode129 t (0x4000 + 32 * (2 * k + 1)) (node128To129 (loNode (h (reqBgsLeaf ri ow (2 * k + 1) tree (g1 limit) ch1)))) ∧
      (ow = target → idx = 2 * k → GuardSaved t dst (s.getMem 0x2408) pos wide (g0 (limit - exponent))) ∧
      (ow = target → idx = 2 * k + 1 → GuardSaved t dst (s.getMem 0x2408) pos wide (g1 (limit - exponent))) ∧
      Frame s t (fun a => bgsPrfScratch a ∨ (ow = target ∧ (idx = 2 * k ∨ idx = 2 * k + 1) ∧ guardWrites dst a) ∨
        (0x4000 + 32 * (2 * k) ≤ a ∧ a < 0x4000 + 32 * (2 * k) + 64)) := by
  let sk0 := Spec.bgsSkLeafF h seed tree ri ow (2 * k)
  let sk1 := Spec.bgsSkLeafF h seed tree ri ow (2 * k + 1)
  let wide := decide ((limit - exponent) % 2 = 1)
  have hsk0 : sk0 = node128To129 (loNode (h (reqPrfBgs ri ow k tree seed))) := by
    unfold sk0 Spec.bgsSkLeafF
    have hdiv : (2 * k) / 2 = k := by omega
    have hmod : (2 * k) % 2 = 0 := by omega
    dsimp only
    rw [hdiv, hmod, if_pos rfl]
  have hsk1 : sk1 = node128To129 (hiNode (h (reqPrfBgs ri ow k tree seed))) := by
    unfold sk1 Spec.bgsSkLeafF
    have hdiv : (2 * k + 1) / 2 = k := by omega
    have hmod : (2 * k + 1) % 2 = 1 := by omega
    dsimp only
    rw [hdiv, hmod, if_neg (by decide)]
  let pairWrites := fun a => bgsPrfScratch a ∨ (ow = target ∧ (idx = 2 * k ∨ idx = 2 * k + 1) ∧ guardWrites dst a) ∨
    (0x4000 + 32 * (2 * k) ≤ a ∧ a < 0x4000 + 32 * (2 * k) + 64)
  -- Leaf 2*k (even)
  let b0 := bgsLeafBranch.res.toState s
  have hpb0 : b0.pc = 0x1494 :=
    (bgsLeafBranch_pc s (2 * k) (2 * m) hs.regs.leafReg hs.leafCount (by omega) (by omega)).trans (if_pos (by omega))
  have hb0Seg : Segment h s b0 ⟨3, 3, 0, 0⟩ := Segment.ordinary h (signBlockSteps bgsLeafBranch (s := s)
    (signSlice_code (by decide) (by decide) (by decide)) (hs.pc ▸ SymState.init_toState s) trivial)
  have hb0Regs : BgsLeafRegs tree ri ow (2 * k) b0 :=
    ⟨hs.regs.treeReg, hs.regs.roundReg, hs.regs.ownerReg, hs.regs.leafReg, hs.regs.inputBase, hs.regs.outputBase⟩
  obtain ⟨u0, cu0, hu0, hcu0, hpu0, hu0Regs, hu0Lo, hu0Hi, hu0Cache, hfu0⟩ :=
    bgsPrfEven_steps h b0 tree ri ow k seed hpb0 hb0Regs hr ho (by omega) ⟨hk.1, hk.2⟩
  have hleafCntU0 : MemWord u0 0x24b0 (BitVec.ofNat 64 (2 * m)) :=
    (hfu0 0x24b0 (by decide) (by decide)).trans hs.leafCount
  have hmU0 := hm.keep hfu0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hc0U0 : MemNode129 u0 (0x3000 + 32 * (2 * k)) ch0 :=
    hfu0.node129 ((show 0x3000 + 32 * (2 * k) + 16 < 0x3800 by omega).trans (by decide))
      (by unfold bgsPrfScratch guardScratch; omega) (by unfold bgsPrfScratch guardScratch; omega)
      (by unfold bgsPrfScratch guardScratch; omega) hc0
  obtain ⟨s1, c1, hs1, hc1Cost, hs1Ready, hs1Node0, hs1Guard, hfs1⟩ :=
    bgsLeafBody_steps h u0 tree ri ow (2 * k) (2 * m) target idx limit exponent dst pos
      (loNode (h (reqPrfBgs ri ow k tree seed))) ch0 hpu0 hu0Regs hleafCntU0 hmU0 hu0Lo hu0Hi
      (fun ⟨h1, h2⟩ => (hfu0 0x24c8 (by decide) (by decide)).trans (hpos h1 (Or.inl h2.symm)))
      hposLt hc0U0 hr ho (by omega) hto htl he hlim ha hd
  have hfs1Full : Frame s s1 pairWrites :=
    (hfu0.weaken (fun _ hw => Or.inl hw)).trans (hfs1.weaken (fun a hw => by
      rcases hw with hw | ⟨h1, h2, hw⟩ | hw | hw | hw
      · exact Or.inl (Or.inl hw)
      · exact Or.inr (Or.inl ⟨h1, Or.inl h2.symm, hw⟩)
      all_goals exact Or.inr (Or.inr (by omega))))
  -- Leaf 2*k + 1 (odd)
  let b1 := bgsLeafBranch.res.toState s1
  have hpb1 : b1.pc = 0x1494 :=
    (bgsLeafBranch_pc s1 (2 * k + 1) (2 * m) hs1Ready.regs.leafReg hs1Ready.leafCount (by omega) (by omega)).trans (if_pos (by omega))
  have hb1Seg : Segment h s1 b1 ⟨3, 3, 0, 0⟩ := Segment.ordinary h (signBlockSteps bgsLeafBranch (s := s1)
    (signSlice_code (by decide) (by decide) (by decide)) (hs1Ready.pc ▸ SymState.init_toState s1) trivial)
  have hcache1 : MemNode b1 0x24d0 (hiNode (h (reqPrfBgs ri ow k tree seed))) :=
    hfs1.node (by decide) (by unfold guardScratch guardWrites; omega) (by unfold guardScratch guardWrites; omega) hu0Cache
  have hb1Regs : BgsLeafRegs tree ri ow (2 * k + 1) b1 :=
    ⟨hs1Ready.regs.treeReg, hs1Ready.regs.roundReg, hs1Ready.regs.ownerReg, hs1Ready.regs.leafReg,
      hs1Ready.regs.inputBase, hs1Ready.regs.outputBase⟩
  obtain ⟨u1, cu1, hu1, hcu1, hpu1, hu1Regs, hu1Lo, hu1Hi, hu1Mem⟩ :=
    bgsPrfOdd_steps h b1 tree ri ow k (hiNode (h (reqPrfBgs ri ow k tree seed))) hpb1 hb1Regs (by omega) hcache1
  have hfu1 : Frame s1 u1 (fun _ => False) := fun a _ _ => congrFun hu1Mem (BitVec.ofNat 64 a)
  have hmU1 := hm.keep (hfs1Full.trans (hfu1.weaken (fun _ h' => False.elim h')))
    (by unfold pairWrites bgsPrfScratch guardScratch guardWrites; omega)
    (by unfold pairWrites bgsPrfScratch guardScratch guardWrites; omega)
    (by unfold pairWrites bgsPrfScratch guardScratch guardWrites; omega)
    (by unfold pairWrites bgsPrfScratch guardScratch guardWrites; omega)
    (by unfold pairWrites bgsPrfScratch guardScratch guardWrites; omega)
  have hc1U1 : MemNode129 u1 (0x3000 + 32 * (2 * k + 1)) ch1 :=
    (hfs1Full.trans (hfu1.weaken (fun _ h' => False.elim h'))).node129
      ((show 0x3000 + 32 * (2 * k + 1) + 16 < 0x3800 by omega).trans (by decide))
      (by unfold pairWrites bgsPrfScratch guardScratch guardWrites; omega)
      (by unfold pairWrites bgsPrfScratch guardScratch guardWrites; omega)
      (by unfold pairWrites bgsPrfScratch guardScratch guardWrites; omega) hc1
  have hleafCntU1 : MemWord u1 0x24b0 (BitVec.ofNat 64 (2 * m)) :=
    (congrFun hu1Mem 0x24b0).trans hs1Ready.leafCount
  have hposU1 : ow = target ∧ 2 * k + 1 = idx → MemWord u1 0x24c8 (BitVec.ofNat 64 pos) := fun ⟨h1, h2⟩ => by
    have hneq : 2 * k ≠ idx := by omega
    have hnot : ¬ (guardScratch 0x24c8 ∨ (ow = target ∧ 2 * k = idx ∧ guardWrites dst 0x24c8) ∨
        0x24c8 = 0x4000 + 32 * (2 * k) ∨ 0x24c8 = 0x4000 + 32 * (2 * k) + 8 ∨ 0x24c8 = 0x4000 + 32 * (2 * k) + 16) := by
      unfold guardScratch; omega
    exact (congrFun hu1Mem 0x24c8).trans ((hfs1 0x24c8 (by decide) hnot).trans
      ((hfu0 0x24c8 (by decide) (by decide)).trans (hpos h1 (Or.inr h2.symm))))
  obtain ⟨t, c2, ht2, hc2Cost, htReady, htNode1, htGuard, hft⟩ :=
    bgsLeafBody_steps h u1 tree ri ow (2 * k + 1) (2 * m) target idx limit exponent dst pos
      (hiNode (h (reqPrfBgs ri ow k tree seed))) ch1 hpu1 hu1Regs hleafCntU1 hmU1 hu1Lo hu1Hi
      hposU1 hposLt hc1U1 hr ho (by omega) hto htl he hlim ha hd
  have hftFull : Frame s t pairWrites :=
    (hfs1Full.trans (hfu1.weaken (fun _ h' => False.elim h'))).trans (hft.weaken (fun a hw => by
      rcases hw with hw | ⟨h1, h2, hw⟩ | hw | hw | hw
      · exact Or.inl (Or.inl hw)
      · exact Or.inr (Or.inl ⟨h1, Or.inr h2.symm, hw⟩)
      all_goals exact Or.inr (Or.inr (by omega))))
  have hnode0Final : MemNode129 t (0x4000 + 32 * (2 * k))
      (node128To129 (loNode (h (reqBgsLeaf ri ow (2 * k) tree
        (Spec.bgsGuardChainF h ri ow (2 * k) tree sk0 0 limit) ch0)))) := by
    rw [hsk0]
    exact ((hfu1.weaken (fun _ h' => False.elim h')).trans hft).node129
      ((show 0x4000 + 32 * (2 * k) + 16 < 0x4800 by omega).trans (by decide))
      (by unfold guardScratch guardWrites; omega)
      (by unfold guardScratch guardWrites; omega)
      (by unfold guardScratch guardWrites; omega) hs1Node0
  have hnode1Final : MemNode129 t (0x4000 + 32 * (2 * k + 1))
      (node128To129 (loNode (h (reqBgsLeaf ri ow (2 * k + 1) tree
        (Spec.bgsGuardChainF h ri ow (2 * k + 1) tree sk1 0 limit) ch1)))) := by
    rw [hsk1]; exact htNode1
  have hreadyFinal : BgsOwnerLeavesReady tree ri ow (2 * (k + 1)) (2 * m) t := by
    simpa only [show 2 * k + 1 + 1 = 2 * (k + 1) by omega] using htReady
  refine ⟨t, _, ((((hb0Seg.trans hu0).trans hs1).trans hb1Seg).trans hu1).trans ht2, ?_,
    hreadyFinal, hnode0Final, hnode1Final, ?_, ?_, hftFull⟩
  · have hb0C : (⟨3, 3, 0, 0⟩ : Cost).Fits 3 3 0 0 := by decide
    obtain ⟨h0, h1, h2, h3⟩ := ((((hb0C.add hcu0).add hc1Cost).add hb0C).add hcu1).add hc2Cost
    exact ⟨by dsimp only [Cost.add] at *; omega, by dsimp only [Cost.add] at *; omega,
      by dsimp only [Cost.add] at *; omega, by dsimp only [Cost.add] at *; omega⟩
  · intro how hidx0
    have hg0 := hs1Guard ⟨how, hidx0.symm⟩
    have hu0Acc : u0.getMem 0x2408 = s.getMem 0x2408 := hfu0 0x2408 (by decide) (by decide)
    rw [hu0Acc] at hg0
    have hneq : 2 * k + 1 ≠ idx := by omega
    have hnot : ∀ a, a = dst ∨ a = dst + 8 ∨ a = 0x2408 ∨ a = 0x24c8 →
        ¬ (guardScratch a ∨ (ow = target ∧ 2 * k + 1 = idx ∧ guardWrites dst a) ∨
          a = 0x4000 + 32 * (2 * k + 1) ∨ a = 0x4000 + 32 * (2 * k + 1) + 8 ∨ a = 0x4000 + 32 * (2 * k + 1) + 16) := by
      intro a ha'; unfold guardScratch; omega
    have hfr := (hfu1.weaken (fun _ h' => False.elim h')).trans hft
    change GuardSaved t dst (s.getMem 0x2408) pos wide (Spec.bgsGuardChainF h ri ow (2 * k) tree sk0 0 (limit - exponent))
    rw [hsk0]
    exact ⟨hfr.node ((show dst + 8 < 0x1000 by omega).trans (by decide)) (hnot _ (Or.inl rfl)) (hnot _ (Or.inr (Or.inl rfl))) hg0.node,
      (hfr 0x2408 (by decide) (hnot _ (Or.inr (Or.inr (Or.inl rfl))))).trans hg0.top,
      (hfr 0x24c8 (by decide) (hnot _ (Or.inr (Or.inr (Or.inr rfl))))).trans hg0.posMem⟩
  · intro how hidx1
    have hg1 := htGuard ⟨how, hidx1.symm⟩
    have hneq : 2 * k ≠ idx := by omega
    have hnot : ¬ (guardScratch 0x2408 ∨ (ow = target ∧ 2 * k = idx ∧ guardWrites dst 0x2408) ∨
        0x2408 = 0x4000 + 32 * (2 * k) ∨ 0x2408 = 0x4000 + 32 * (2 * k) + 8 ∨ 0x2408 = 0x4000 + 32 * (2 * k) + 16) := by
      unfold guardScratch; omega
    have hu1Acc : u1.getMem 0x2408 = s.getMem 0x2408 :=
      (congrFun hu1Mem 0x2408).trans ((hfs1 0x2408 (by decide) hnot).trans (hfu0 0x2408 (by decide) (by decide)))
    rw [hu1Acc] at hg1
    change GuardSaved t dst (s.getMem 0x2408) pos wide (Spec.bgsGuardChainF h ri ow (2 * k + 1) tree sk1 0 (limit - exponent))
    rw [hsk1]; exact hg1

/-- Build all `2 ^ bgsDepth ri` raw leaf nodes of an owner tree (using `two_seeds` pairwise PRF). -/
theorem bgsOwnerLeaves (h : Hash) (s : MachineState) (tree : Word)
    (ri ow target idx exponent dst pos : Nat) (seed : Node) (children : Nat → Node129)
    (hs : BgsOwnerLeavesReady tree ri ow 0 (2 ^ Spec.bgsDepth ri) s)
    (hm : BgsLeafMeta target idx (Spec.bgsCAt ri (Spec.bgsDepth ri)) exponent dst s)
    (hk : MemNode s 0 seed) (hc : NodeRow129 s 0x3000 (2 ^ Spec.bgsDepth ri) children)
    (hpos : ow = target → MemWord s 0x24c8 (BitVec.ofNat 64 pos)) (hposLt : pos < 64)
    (hr : ri < 8) (ho : ow < 64) (hto : target < 64) (htl : idx < 2 ^ Spec.bgsDepth ri)
    (he : exponent ≤ Spec.bgsCAt ri (Spec.bgsDepth ri)) (ha : dst % 8 = 0) (hmin : 16 ≤ dst)
    (hbound : dst + 16 ≤ 0x1000) :
    let m := 2 ^ (Spec.bgsDepth ri - 1)
    let n := 2 ^ Spec.bgsDepth ri
    let limit := Spec.bgsCAt ri (Spec.bgsDepth ri)
    let guard := Spec.bgsGuardChainF h ri ow idx tree (Spec.bgsSkLeafF h seed tree ri ow idx) 0 (limit - exponent)
    let wide := decide ((limit - exponent) % 2 = 1)
    ∃ t c, Segment h s t c ∧ c.Fits ((179 + 90 * limit) * m + 3)
      ((566 + 348 * limit) * m + 3) ((2 * limit + 3) * m) ((2 * limit + 3) * m) ∧
      t.pc = 0x169c ∧ BgsLeafRegs tree ri ow n t ∧
      NodeRow129 t 0x4000 n (Spec.bgsOwnerNodeF h seed tree ri ow children (Spec.bgsDepth ri)) ∧
      (ow = target → GuardSaved t dst (s.getMem 0x2408) pos wide guard) ∧
      Frame s t (bgsLeavesWrites ow target dst) := by
  let m := 2 ^ (Spec.bgsDepth ri - 1)
  let n := 2 ^ Spec.bgsDepth ri
  have hnm : n = 2 * m := by
    unfold n m Spec.bgsDepth; split_ifs <;> decide
  have hm32 : m ≤ 32 := by unfold m Spec.bgsDepth; split_ifs <;> decide
  have hnum : n ≤ 64 := by omega
  let limit := Spec.bgsCAt ri (Spec.bgsDepth ri)
  let guard := Spec.bgsGuardChainF h ri ow idx tree (Spec.bgsSkLeafF h seed tree ri ow idx) 0 (limit - exponent)
  let wide := decide ((limit - exponent) % 2 = 1)
  let nodes := Spec.bgsOwnerNodeF h seed tree ri ow children (Spec.bgsDepth ri)
  have hlim : limit < 14 := by
    by_cases h7 : ri = 7
    · subst ri; decide
    · simp [limit, Spec.bgsDepth, Spec.bgsCAt, h7, bgsC6]
  let inv := fun k t =>
    BgsOwnerLeavesReady tree ri ow (2 * k) (2 * m) t ∧ NodeRow129 t 0x4000 (2 * k) nodes ∧
    (ow = target → idx < 2 * k → GuardSaved t dst (s.getMem 0x2408) pos wide guard) ∧
    (2 * k ≤ idx → t.getMem 0x2408 = s.getMem 0x2408 ∧ (ow = target → MemWord t 0x24c8 (BitVec.ofNat 64 pos))) ∧
    Frame s t (bgsLeavesWrites ow target dst)
  have advance (k : Nat) (t : MachineState) (hklt : k < m) (ht : inv k t) :
      ∃ u c, Segment h t u c ∧ c.Fits (179 + 90 * limit) (566 + 348 * limit) (2 * limit + 3) (2 * limit + 3) ∧
        inv (k + 1) u := by
    have hmeta := hm.keep ht.2.2.2.2
      (by unfold bgsLeavesWrites bgsPrfScratch guardScratch guardWrites; omega)
      (by unfold bgsLeavesWrites bgsPrfScratch guardScratch guardWrites; omega)
      (by unfold bgsLeavesWrites bgsPrfScratch guardScratch guardWrites; omega)
      (by unfold bgsLeavesWrites bgsPrfScratch guardScratch guardWrites; omega)
      (by unfold bgsLeavesWrites bgsPrfScratch guardScratch guardWrites; omega)
    have hseed := ht.2.2.2.2.node (by decide)
      (by unfold bgsLeavesWrites bgsPrfScratch guardScratch guardWrites; omega)
      (by unfold bgsLeavesWrites bgsPrfScratch guardScratch guardWrites; omega) hk
    have hch0 := ht.2.2.2.2.node129 ((show 0x3000 + 32 * (2 * k) + 16 < 0x3800 by omega).trans (by decide))
      (by unfold bgsLeavesWrites bgsPrfScratch guardScratch guardWrites; omega)
      (by unfold bgsLeavesWrites bgsPrfScratch guardScratch guardWrites; omega)
      (by unfold bgsLeavesWrites bgsPrfScratch guardScratch guardWrites; omega) (hc (2 * k) (by omega))
    have hch1 := ht.2.2.2.2.node129 ((show 0x3000 + 32 * (2 * k + 1) + 16 < 0x3800 by omega).trans (by decide))
      (by unfold bgsLeavesWrites bgsPrfScratch guardScratch guardWrites; omega)
      (by unfold bgsLeavesWrites bgsPrfScratch guardScratch guardWrites; omega)
      (by unfold bgsLeavesWrites bgsPrfScratch guardScratch guardWrites; omega) (hc (2 * k + 1) (by omega))
    obtain ⟨u, c, hu, hcost, hready, hnode0, hnode1, hsave0, hsave1, hf⟩ :=
      bgsBuildLeafPair h t tree ri ow k m target idx limit exponent dst pos seed (children (2 * k)) (children (2 * k + 1))
        ht.1 hmeta hseed
        (fun how hix => (ht.2.2.2.1 (by omega)).2 how) hposLt hch0 hch1
        hr ho hklt hm32 hto (htl.trans_le hnum) he hlim ha hmin hbound
    refine ⟨u, c, hu, hcost, hready, ?_, ?_, ?_, ht.2.2.2.2.trans (hf.weaken ?_)⟩
    · intro j hj
      by_cases hj0 : j = 2 * k
      · subst j
        change MemNode129 u _ (Spec.bgsOwnerNodeF h seed tree ri ow children (Spec.bgsDepth ri) (2 * k))
        rw [Spec.bgsOwnerNodeF, dif_pos rfl]; exact hnode0
      · by_cases hj1 : j = 2 * k + 1
        · subst j
          change MemNode129 u _ (Spec.bgsOwnerNodeF h seed tree ri ow children (Spec.bgsDepth ri) (2 * k + 1))
          rw [Spec.bgsOwnerNodeF, dif_pos rfl]; exact hnode1
        · exact hf.node129 ((show 0x4000 + 32 * j + 16 < 0x4800 by omega).trans (by decide))
            (by unfold bgsPrfScratch guardScratch guardWrites; omega)
            (by unfold bgsPrfScratch guardScratch guardWrites; omega)
            (by unfold bgsPrfScratch guardScratch guardWrites; omega) (ht.2.1 j (by omega))
    · intro hown hix
      by_cases he0 : idx = 2 * k
      · have hcap := hsave0 hown he0
        have hword : t.getMem 0x2408 = s.getMem 0x2408 := (ht.2.2.2.1 (by omega)).1
        rw [hword] at hcap
        simpa only [he0, guard] using hcap
      · by_cases he1 : idx = 2 * k + 1
        · have hcap := hsave1 hown he1
          have hword : t.getMem 0x2408 = s.getMem 0x2408 := (ht.2.2.2.1 (by omega)).1
          rw [hword] at hcap
          simpa only [he1, guard] using hcap
        · have hcap := ht.2.2.1 hown (by omega)
          have hb : dst + 8 < 0x1000 := by omega
          exact ⟨hf.node (hb.trans (by decide))
            (by unfold bgsPrfScratch guardScratch guardWrites; omega)
            (by unfold bgsPrfScratch guardScratch guardWrites; omega) hcap.node,
            (hf 0x2408 (by decide) (by unfold bgsPrfScratch guardScratch guardWrites; omega)).trans hcap.top,
            (hf 0x24c8 (by decide) (by unfold bgsPrfScratch guardScratch guardWrites; omega)).trans hcap.posMem⟩
    · intro hix
      have hnot0 : ¬ (idx = 2 * k ∨ idx = 2 * k + 1) := by omega
      exact ⟨(hf 0x2408 (by decide) (by unfold bgsPrfScratch guardScratch guardWrites; omega)).trans (ht.2.2.2.1 (by omega)).1,
        fun how => (hf 0x24c8 (by decide) (by unfold bgsPrfScratch guardScratch guardWrites; omega)).trans
          ((ht.2.2.2.1 (by omega)).2 how)⟩
    · intro a ha'
      rcases ha' with hw | ⟨how, _, hw⟩ | hw
      · exact Or.inl hw
      · exact Or.inr (Or.inl ⟨how, hw⟩)
      · exact Or.inr (Or.inr (by omega))
  have hinit : inv 0 s := ⟨hnm ▸ hs, fun _ h' => (Nat.not_lt_zero _ h').elim,
    fun _ h' => (Nat.not_lt_zero _ h').elim, fun _ => ⟨rfl, hpos⟩, Frame.refl _ _⟩
  obtain ⟨u, c, hu, hcost, hdone⟩ := countedLoop h inv _ _ _ _ advance s hinit
  let t := bgsLeafBranch.res.toState u
  have ht : Segment h u t ⟨3, 3, 0, 0⟩ :=
    Segment.ordinary h (signBlockSteps bgsLeafBranch (s := u)
      (signSlice_code (by decide) (by decide) (by decide)) (hdone.1.pc ▸ SymState.init_toState u) trivial)
  have hleafN : t.getReg .x19 = BitVec.ofNat 64 n := by rw [hnm]; exact hdone.1.regs.leafReg
  refine ⟨t, _, hu.trans ht, ?_,
    (bgsLeafBranch_pc u (2 * m) (2 * m) hdone.1.regs.leafReg hdone.1.leafCount le_rfl (by omega)).trans (if_neg (Nat.lt_irrefl _)),
    ⟨hdone.1.regs.treeReg, hdone.1.regs.roundReg, hdone.1.regs.ownerReg, hleafN,
      hdone.1.regs.inputBase, hdone.1.regs.outputBase⟩,
    fun i hi => by have h' := hdone.2.1 i (hnm ▸ hi); exact ⟨h'.1, h'.2.1, h'.2.2⟩,
    ?_, hdone.2.2.2.2⟩
  · simpa only [Nat.add_zero] using hcost.add (by decide : (⟨3, 3, 0, 0⟩ : Cost).Fits 3 3 0 0)
  · intro he'
    have h' := hdone.2.2.1 he' (hnm ▸ htl)
    exact ⟨⟨h'.node.1, h'.node.2⟩, h'.top, h'.posMem⟩

end ShrincsGolfCandidate.V3.SignBgsLeaves
