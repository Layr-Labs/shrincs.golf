import ShrincsGolfCandidate.V3.SignFtsRefinement
import ShrincsGolfCandidate.V3.R2aSigner

set_option Elab.async false

namespace ShrincsGolfCandidate.V3.SignBgsRefinement

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp Rv SignCommon
open Requests SignFtsRefinement R2aSigner
open R2a.BgsCode

shrincs_block unpackFts := pathRun {} Images.signImage 0x1240 125 0x1164 SymState.init

structure BgsInputs (dec : HMsgDecoded) (ctr : Nat) (s : MachineState) : Prop where
  pc : s.pc = 0x1240
  tree : MemWord s 0x2440 (BitVec.ofNat 64 dec.treeIdx.val)
  owner : MemWord s 0x2448 (BitVec.ofNat 64 dec.uIdx.val)
  leaves : ∀ i : Fin 8, MemWord s (0x2260 + 8 * i.val) (BitVec.ofNat 64 (dec.leafAt i))
  codewords6 : ∀ i : Fin 7, MemWord s (0x22a0 + 8 * i.val) (BitVec.ofNat 64 (dec.cws6 i).val)
  codeword5 : MemWord s 0x22d8 (BitVec.ofNat 64 dec.cw7.val)
  counter : MemWord s 0x2400 (BitVec.ofNat 64 ctr)
  zeroPtr : s.getReg .x5 = 0x3000
  zeroCount : s.getReg .x6 = 256
  inputBase : s.getReg .x10 = 0x2000
  outputBase : s.getReg .x12 = 0x2200

private theorem shift_add (x : Word) (i j : Nat) : x >>> i >>> j = x >>> (i + j) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, pow_add]

private theorem accept_index3 {d : BitVec 256} (h : hmsgAccept d = true) :
    ((d.extractLsb' 0 64).toNat / 2 ^ 32) % 512 < 448 := by
  unfold hmsgAccept at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.2

private theorem accept_codeword5 {d : BitVec 256} (h : hmsgAccept d = true) :
    (d.extractLsb' 192 64).toNat % 2 ^ 51 / BGS_N6 ^ 3 < BGS_N5 := by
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
  have h3 : i3 < 448 := accept_index3 ha
  have hx : s.getMem 0x2220 = x := hd.word0
  have hy : s.getMem 0x2228 = y := hd.word1
  change (((s.getMem 0x2228 &&& 511#64) |||
      (((s.getMem 0x2220 >>> 50) &&& 1023#64) <<< 9)) |||
      (((s.getMem 0x2220 >>> 41) &&& 511#64) <<< 19)) |||
      (s.getReg .x3 <<< 28) = _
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
  | i + 1, x => rv64_divu (divBgsN i x) 7640

private theorem divBgsN_toNat (i : Nat) (x : Word) :
    (divBgsN i x).toNat = x.toNat / BGS_N6 ^ i := by
  induction i with
  | zero => simp [divBgsN]
  | succ i ih =>
    change (divBgsN i x / (7640 : Word)).toNat = _
    rw [BitVec.toNat_udiv, ih, Nat.div_div_eq_div_mul, Nat.pow_succ]
    rfl

private theorem cwWord (x : Word) (i : Nat) :
    rv64_remu (divBgsN i x) 7640 = BitVec.ofNat 64 ((x.toNat / BGS_N6 ^ i) % BGS_N6) := by
  apply BitVec.eq_of_toNat_eq
  have hm := Nat.mod_lt (x.toNat / BGS_N6 ^ i) (by decide : 0 < BGS_N6)
  change (divBgsN i x % (7640 : Word)).toNat = _
  rw [word_toNat_of_lt _ (hm.trans (by decide : BGS_N6 < 2 ^ 64)), BitVec.toNat_umod, divBgsN_toNat]
  rfl

private theorem unpackFts_codewords6 (s : MachineState) {d : BitVec 256} (hd : DigestRegs s d)
    (i : Fin 7) :
    MemWord (unpackFts.res.toState s) (0x22a0 + 8 * i.val) (BitVec.ofNat 64 ((decodeHMsg d).cws6 i).val) := by
  have h2 : (s.getReg .x28).toNat = (d.extractLsb' 128 64).toNat % 2 ^ 52 := by
    rw [hd.word2]
    exact low_toNat _ 52 (by decide)
  have h3 : (s.getReg .x29).toNat = (d.extractLsb' 192 64).toNat % 2 ^ 51 := by
    rw [hd.word3]
    exact low_toNat _ 51 (by decide)
  fin_cases i
  · change rv64_remu (divBgsN 0 (s.getReg .x28)) 7640 = _
    rw [cwWord, h2]
    rfl
  · change rv64_remu (divBgsN 1 (s.getReg .x28)) 7640 = _
    rw [cwWord, h2]
    rfl
  · change rv64_remu (divBgsN 2 (s.getReg .x28)) 7640 = _
    rw [cwWord, h2]
    rfl
  · change rv64_remu (divBgsN 3 (s.getReg .x28)) 7640 = _
    rw [cwWord, h2]
    rfl
  · change rv64_remu (divBgsN 0 (s.getReg .x29)) 7640 = _
    rw [cwWord, h3]
    rfl
  · change rv64_remu (divBgsN 1 (s.getReg .x29)) 7640 = _
    rw [cwWord, h3]
    rfl
  · change rv64_remu (divBgsN 2 (s.getReg .x29)) 7640 = _
    rw [cwWord, h3]
    rfl

private theorem unpackFts_codeword5 (s : MachineState) {d : BitVec 256}
    (hd : DigestRegs s d) (ha : hmsgAccept d = true) :
    MemWord (unpackFts.res.toState s) 0x22d8 (BitVec.ofNat 64 (decodeHMsg d).cw7.val) := by
  change divBgsN 3 (s.getReg .x29) = _
  have h3 : (s.getReg .x29).toNat = (d.extractLsb' 192 64).toNat % 2 ^ 51 := by
    rw [hd.word3]
    exact low_toNat _ 51 (by decide)
  have hc := accept_codeword5 ha
  apply BitVec.eq_of_toNat_eq
  rw [divBgsN_toNat, h3]
  change _ = (BitVec.ofNat 64 (((d.extractLsb' 192 64).toNat % 2 ^ 51 / BGS_N6 ^ 3) % BGS_N5)).toNat
  rw [Nat.mod_eq_of_lt hc, word_toNat_of_lt _ (hc.trans (by decide))]

/-- Store the salt bits of the counter field (at `0x2400`) and the folded salt word (the signature's `rand`
low word at `0x80`), decode the accepted H_MSG answer and set up the zero-fill loop. -/
theorem unpackFts_steps {h : Hash} {r : Node} {f : Nat} {msg : Message} {ctr : Nat} {s : MachineState}
    (hs : FtsAccepted h r f msg ctr s) (hf : f < 2 ^ 17) :
    let t := unpackFts.res.toState s
    Steps Images.signImage s 118 160 t ∧
      BgsInputs (decodeHMsg (h (reqHMsg f (foldSalt r ctr) msg))) f t ∧
      MemWord t 0x80 (foldSalt r ctr).1 ∧
      Frame s t (fun a => (0x2260 ≤ a ∧ a < 0x22e0) ∨ a = 0x80 ∨ a = 0x2400 ∨ a = 0x2440 ∨ a = 0x2448) := by
  refine ⟨blockSteps unpackFts hs.pc trivial, ⟨rfl, unpackFts_tree s hs.digest hs.regs hs.accept,
    unpackFts_owner s hs.digest, unpackFts_leaves s hs.digest, unpackFts_codewords6 s hs.regs,
    unpackFts_codeword5 s hs.regs hs.accept, ?_, rfl, rfl, hs.inputBase, hs.outputBase⟩, ?_,
    Frame.of_constant_writes s unpackFts.res _ (by decide +kernel)⟩
  · change s.getReg .x24 >>> 8 = _
    rw [hs.header, header_shift f hf]
  · change s.getReg .x8 ^^^ s.getReg .x18 = _
    rw [hs.randLo, hs.counter]
    rfl

shrincs_block zeroBranch := symRunAux {} (signSlice 0x1240 1) 0x1240 1 SymState.init
shrincs_block zeroWrite := pathRun {} Images.signImage 0x1240 5 0x1244 SymState.init
shrincs_block bgsInit := pathRun {} Images.signImage 0x125c 5 0x1254 hashBases

abbrev zeroWrites (a : Nat) : Prop := 0x3000 ≤ a ∧ a < 0x3800

private structure ZeroReady (i : Nat) (s : MachineState) : Prop where
  pc : s.pc = 0x1240
  ptr : s.getReg .x5 = BitVec.ofNat 64 (0x3000 + 8 * i)
  left : s.getReg .x6 = BitVec.ofNat 64 (256 - i)
  inputBase : s.getReg .x10 = 0x2000
  outputBase : s.getReg .x12 = 0x2200
  cleared : ∀ j < i, MemWord s (0x3000 + 8 * j) 0

private theorem zeroBranch_pc (i : Nat) (s : MachineState) (hi : i ≤ 256)
    (hs : ZeroReady i s) :
    (zeroBranch.res.toState s).pc = if i = 256 then 0x1254 else 0x1244 := by
  change (if s.getReg .x6 == 0#64 then (0x1254 : Word) else 0x1244) = _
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
  have hp : u.pc = 0x1244 := (zeroBranch_pc _ _ (by omega) hs).trans (if_neg (by omega))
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
    ∃ t c, Segment h s t c ∧ c.Fits 1285 1285 0 0 ∧ t.pc = 0x125c ∧
      MemWord t 0x2450 7 ∧ t.getReg .x10 = 0x2000 ∧ t.getReg .x12 = 0x2200 ∧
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
  have hinitSteps := hashBasesSteps bgsInit ((zeroBranch_pc 256 t le_rfl hdone).trans (if_pos rfl)) hdone.inputBase hdone.outputBase trivial
  have hframe : Frame t v (fun a => a = 0x2450) :=
    (Frame.refl t _ : Frame t u _).trans (Frame.of_constant_writes u _ _ (by decide +kernel))
  refine ⟨v, _, ht.trans (Segment.ordinary h (hbranch.trans hinitSteps)), ?_, rfl, rfl,
    rfl, rfl, ?_,
    (hf.weaken (fun _ => Or.inl)).trans (hframe.weaken (fun _ => Or.inr))⟩
  · exact hc.add (by decide : (⟨3, 3, 0, 0⟩ : Cost).Fits 5 5 0 0)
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

shrincs_block bgsPrfRequest := pathRun {} Images.signImage 0 23 0x14a4 hashBases

private def bgsPrfHeader (ri ow leaf : Word) : Word :=
  1 ||| (ri <<< 8) ||| (ow <<< 12) ||| (leaf <<< 18)

private theorem bgsPrfHeader_eq (ri ow leaf : Nat) (hr : ri < 8) (ho : ow < 64) (hp : leaf < 64) :
    bgsPrfHeader (BitVec.ofNat 64 ri) (BitVec.ofNat 64 ow) (BitVec.ofNat 64 leaf) = w0PrfBgs ri ow leaf := by
  have ha : 1 + ri * 2 ^ 8 < 2 ^ 12 := by omega
  have hb : 1 + ri * 2 ^ 8 + ow * 2 ^ 12 < 2 ^ 18 := by omega
  have hc : 1 + ri * 2 ^ 8 + ow * 2 ^ 12 + leaf * 2 ^ 18 < 2 ^ 24 := by omega
  change ((BitVec.ofNat 64 1 ||| (BitVec.ofNat 64 ri <<< 8)) ||| (BitVec.ofNat 64 ow <<< 12)) |||
    (BitVec.ofNat 64 leaf <<< 18) = _
  rw [word_or_shift 1 ri 8 (by decide) (ha.trans (by decide)),
    word_or_shift _ ow 12 ha (hb.trans (by decide)),
    word_or_shift _ leaf 18 hb (hc.trans (by decide))]
  unfold w0PrfBgs
  rw [Nat.mod_eq_of_lt (hr.trans (by decide : 8 < 16)), Nat.mod_eq_of_lt ho,
    Nat.mod_eq_of_lt hp]
  simp only [Nat.mul_comm ri, Nat.mul_comm ow, Nat.mul_comm leaf]

private theorem bgsPrfRequest_words (s : MachineState) (i : Fin 8) :
    MemWord (bgsPrfRequest.res.toState s) (0x2000 + 8 * i.val)
      (![bgsPrfHeader (s.getReg .x9) (s.getReg .x18) (s.getReg .x19), s.getReg .x8,
        s.getMem 0, s.getMem 8, 0, 0, 0, 0] i) := by
  fin_cases i <;> rfl

structure BgsLeafRegs (tree : Word) (ri ow leaf : Nat) (s : MachineState) : Prop where
  treeReg : s.getReg .x8 = tree
  roundReg : s.getReg .x9 = BitVec.ofNat 64 ri
  ownerReg : s.getReg .x18 = BitVec.ofNat 64 ow
  leafReg : s.getReg .x19 = BitVec.ofNat 64 leaf
  inputBase : s.getReg .x10 = 0x2000
  outputBase : s.getReg .x12 = 0x2200

private abbrev bgsPrfScratch (a : Nat) :=
  (0x2000 ≤ a ∧ a < 0x2040) ∨ (0x2200 ≤ a ∧ a < 0x2220)

/-- Derive the 129-bit secret at the current BGS leaf. -/
theorem bgsPrf_steps (h : Hash) (s : MachineState) (tree : Word) (ri ow leaf : Nat) (seed : Node)
    (hp : s.pc = 0x14a4) (hs : BgsLeafRegs tree ri ow leaf s)
    (hr : ri < 8) (ho : ow < 64) (hleaf : leaf < 64) (hk : MemNode s 0 seed) :
    let q := reqPrfBgs ri ow leaf tree seed
    let t := writeHash (bgsPrfRequest.res.toState s) (h q)
    Segment h s t ⟨21, 150, 1, 1⟩ ∧ t.pc = 0x14f8 ∧
      BgsLeafRegs tree ri ow leaf t ∧
      MemNode t 0x2200 (loNode (h q)) ∧ MemWord t 0x2210 ((h q).extractLsb' 128 64) ∧ Frame s t bgsPrfScratch := by
  dsimp only
  have hpre := Segment.ordinary h (hashBasesSteps bgsPrfRequest hp hs.inputBase hs.outputBase trivial)
  have he : Segment h (bgsPrfRequest.res.toState s)
      (writeHash (bgsPrfRequest.res.toState s) (h (reqPrfBgs ri ow leaf tree seed))) ⟨1, 130, 1, 1⟩ := by
    apply Segment.hash h (blocks_ecall bgsPrfRequest s trivial rfl) (by rfl)
    · exact hashArgumentsValid_one (by rfl) (by rfl) (by rfl : _ = 0x2200#64)
        (by decide) (by decide)
    · apply hashInput_one (a := 0x2000) (by rfl) (by rfl) (by decide) (by decide)
      intro i
      have hw := bgsPrfRequest_words s i
      have hk0 : s.getMem 0 = seed.1 := hk.1
      have hk1 : s.getMem 8 = seed.2 := hk.2
      rw [hs.roundReg, hs.ownerReg, hs.leafReg, hs.treeReg, hk0, hk1,
        bgsPrfHeader_eq _ _ _ hr ho hleaf] at hw
      exact hw
  have hf₁ := Frame.of_constant_writes s bgsPrfRequest.res bgsPrfScratch (by decide +kernel)
  have hf₂ : Frame (bgsPrfRequest.res.toState s)
      (writeHash (bgsPrfRequest.res.toState s) (h (reqPrfBgs ri ow leaf tree seed))) bgsPrfScratch := by
    apply Frame.of_hash
    intro i
    change bgsPrfScratch ((0x2200 : Word) + BitVec.ofNat 64 (8 * i.val)).toNat
    fin_cases i <;> decide
  exact ⟨hpre.trans he, rfl, ⟨hs.treeReg, hs.roundReg, hs.ownerReg, hs.leafReg, rfl, rfl⟩,
    ⟨rfl, rfl⟩, rfl, hf₁.trans hf₂⟩

shrincs_block bgsGuardRequest := pathRun {} Images.signImage 0 22 0x1578 hashBases
shrincs_block bgsGuardReturn := pathRun {} Images.signImage 0x1538 16 0x15c8 hashBases

structure BgsGuardReady (tree : Word) (ri ow lf step : Nat) (cur : Node129) (s : MachineState) : Prop where
  treeReg : s.getReg .x8 = tree
  roundReg : s.getReg .x9 = BitVec.ofNat 64 ri
  ownerReg : s.getReg .x18 = BitVec.ofNat 64 ow
  leafReg : s.getReg .x19 = BitVec.ofNat 64 lf
  stepReg : s.getReg .x26 = BitVec.ofNat 64 step
  currentLo : s.getReg .x21 = cur.1
  currentHi : s.getReg .x22 = cur.2.1
  currentTop : s.getReg .x23 = topBit64 cur.2.2
  inputBase : s.getReg .x10 = 0x2000
  outputBase : s.getReg .x12 = 0x2200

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

abbrev guardScratch (a : Nat) := (0x2000 ≤ a ∧ a < 0x2040) ∨ (0x2200 ≤ a ∧ a < 0x2220)

/-- Hash a BGS guard link, advance its step counter, and return to the capture test. -/
theorem bgsGuardLink_steps (h : Hash) (tree : Word) (ri ow lf step : Nat) (cur : Node129) (s : MachineState)
    (hpc : s.pc = 0x1578) (hs : BgsGuardReady tree ri ow lf step cur s)
    (hr : ri < 8) (ho : ow < 64) (hl : lf < 64) (hstep : step < 14) :
    ∃ t c, Segment h s t c ∧ c.Fits 37 169 1 1 ∧ t.pc = 0x1538 ∧
      BgsGuardReady tree ri ow lf (step + 1) (R2a.Requests.loNode129 (h (reqBgsGuard ri ow lf step tree cur))) t ∧
      t.getReg .x24 = s.getReg .x24 ∧ t.getReg .x25 = s.getReg .x25 ∧
      t.getReg .x27 = s.getReg .x27 ∧ t.getReg .x19 = s.getReg .x19 ∧
      t.getReg .x20 = s.getReg .x20 ∧ Frame s t (fun a => (0x2000 ≤ a ∧ a < 0x2040) ∨ (0x2200 ≤ a ∧ a < 0x2220)) := by
  let pre := bgsGuardRequest.res.toState s
  let q := reqBgsGuard ri ow lf step tree cur
  let post := writeHash pre (h q)
  let t := bgsGuardReturn.res.toState post
  have hp := Segment.ordinary h (hashBasesSteps bgsGuardRequest hpc hs.inputBase hs.outputBase trivial)
  have he : Segment h pre post ⟨1, 130, 1, 1⟩ := by
    apply Segment.hash h (blocks_ecall bgsGuardRequest s trivial rfl) (by rfl)
    · exact hashArgumentsValid_one (by rfl) (by rfl) (by rfl : _ = 0x2200#64)
        (by decide) (by decide)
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
  refine ⟨t, _, (hp.trans he).trans ht, by decide, rfl,
    ⟨hs.treeReg, hs.roundReg, hs.ownerReg, hs.leafReg, ?_, rfl, chainHelper_hi (h q), chainHelper_top (h q), rfl, rfl⟩,
    rfl, rfl, rfl, rfl, rfl, hpFrame.trans heFrame⟩
  change s.getReg .x26 + 1 = _
  rw [hs.stepReg]
  exact word_addNat step 1

shrincs_block bgsGuardTarget := symRunAux {} (signSlice 0x1538 1) 0x1538 1 SymState.init
shrincs_block bgsGuardAtCapture := symRunAux {} (signSlice 0x153c 1) 0x153c 1 SymState.init
shrincs_block bgsGuardCapture := pathRun {noAlias := true} Images.signImage 0x1574 14 0x1540 SymState.init
shrincs_block bgsGuardDone := symRunAux {} (signSlice 0x1574 1) 0x1574 1 SymState.init

structure BgsGuardControl (target : Bool) (capture limit dst : Nat) (s : MachineState) : Prop where
  targetReg : s.getReg .x24 = if target then 1 else 0
  captureReg : s.getReg .x25 = BitVec.ofNat 64 capture
  limitReg : s.getReg .x27 = BitVec.ofNat 64 limit
  sigPtr : MemWord s 0x2468 (BitVec.ofNat 64 dst)

def guardWrites (dst a : Nat) : Prop := a = dst ∨ a = dst + 8 ∨ a = 0x2408

def guardTop (acc : Word) (ri : Nat) (cur : Node129) : Word :=
  acc ||| (topBit64 cur.2.2 <<< (7 * ri))

structure GuardSaved (s : MachineState) (dst : Nat) (acc : Word) (ri : Nat) (cur : Node129) : Prop where
  node : MemNode s dst (node129To128 cur)
  top : MemWord s 0x2408 (guardTop acc ri cur)

private theorem guardCapture_mem (s : MachineState) (ri dst : Nat) (cur : Node129)
    (hr : ri < 8) (hd : MemWord s 0x2468 (BitVec.ofNat 64 dst))
    (halign : dst % 8 = 0) (hbound : dst + 16 ≤ 0x1000)
    (hround : s.getReg .x9 = BitVec.ofNat 64 ri)
    (hlo : s.getReg .x21 = cur.1) (hhi : s.getReg .x22 = cur.2.1)
    (htop : s.getReg .x23 = topBit64 cur.2.2) :
    let t := bgsGuardCapture.res.toState s
    bgsGuardCapture.res.obligs s ∧ GuardSaved t dst (s.getMem 0x2408) ri cur ∧ Frame s t (guardWrites dst) := by
  let t := bgsGuardCapture.res.toState s
  have hd0 : s.getMem 0x2468#64 = BitVec.ofNat 64 dst := hd
  have hdz : s.getMem 0x2468#64 + 0#64 = s.getMem 0x2468#64 := add_zero _
  have hd1 : s.getMem 0x2468#64 + 8#64 = BitVec.ofNat 64 (dst + 8) := by
    rw [hd0]
    exact word_addNat dst 8
  have h0 : dst < 2 ^ 64 := (show dst < 0x1000 by omega).trans (by decide)
  have h1 : dst + 8 < 2 ^ 64 := (show dst + 8 < 0x1000 by omega).trans (by decide)
  have hne (off : Nat) (ho : off ≤ 8) : 0x2408#64 ≠ BitVec.ofNat 64 (dst + off) := by
    have hsmall : dst + off < 0x1000 := by omega
    exact word_neNat (a := 0x2408) (by decide) (hsmall.trans (by decide))
      (Nat.ne_of_gt (hsmall.trans (by decide)))
  have hshift : ((s.getReg .x9 * 7#64).toNat % 64) = 7 * ri := by
    have hb : 7 * ri < 64 := by omega
    rw [hround, mul_comm, show (7#64 : Word) * BitVec.ofNat 64 ri = BitVec.ofNat 64 (7 * ri) from
      (BitVec.ofNat_mul _ _).symm, word_toNat_of_lt _ (hb.trans (by decide)), Nat.mod_eq_of_lt hb]
  have hw (a : Word) : t.getMem a =
      if a = 0x2408#64 then guardTop (s.getMem 0x2408) ri cur
      else if a = BitVec.ofNat 64 (dst + 8) then cur.2.1
      else if a = BitVec.ofNat 64 dst then cur.1 else s.getMem a := by
    change (if a = 0x2408#64 then
      s.getMem 0x2408 ||| (s.getReg .x23 <<< ((s.getReg .x9 * 7#64).toNat % 64))
      else if a = s.getMem 0x2468#64 + 8#64 then s.getReg .x22
      else if a = s.getMem 0x2468#64 + 0#64 then s.getReg .x21 else s.getMem a) = _
    rw [hdz, hd1, hd0, hlo, hhi, htop, hshift]
    rfl
  have hob : bgsGuardCapture.res.obligs s := by
    simp only [bgsGuardCapture.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    rw [hdz, hd1, hd0]
    have hn0 : 0x2408#64 ≠ BitVec.ofNat 64 dst := hne 0 (by decide)
    exact ⟨hn0, hne 8 (by decide), word_access (hbound.trans (by decide)) (by omega),
      word_access ((show dst + 8 ≤ 0x1000 by omega).trans (by decide)) halign⟩
  refine ⟨hob, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · change t.getMem (BitVec.ofNat 64 dst) = cur.1
    have hn0 : BitVec.ofNat 64 dst ≠ 0x2408#64 := (hne 0 (by decide)).symm
    rw [hw, if_neg hn0, if_neg (word_neNat h0 h1 (by omega)), if_pos rfl]
  · change t.getMem (BitVec.ofNat 64 (dst + 8)) = cur.2.1
    rw [hw, if_neg (hne 8 (by decide)).symm, if_pos rfl]
  · change t.getMem 0x2408#64 = _
    rw [hw, if_pos rfl]
  · intro j hj hnot
    rw [hw, if_neg (word_neNat hj (by decide) (fun e => hnot (Or.inr (Or.inr e)))),
      if_neg (word_neNat hj h1 (fun e => hnot (Or.inr (Or.inl e)))),
      if_neg (word_neNat hj h0 (fun e => hnot (Or.inl e)))]

private theorem guardDone_pc (s : MachineState) (step limit : Nat)
    (hs : s.getReg .x26 = BitVec.ofNat 64 step) (hl : s.getReg .x27 = BitVec.ofNat 64 limit)
    (hb : step ≤ limit) (hlimit : limit < 14) :
    (bgsGuardDone.res.toState s).pc = if step < limit then 0x1578 else 0x15e0 := by
  change (if !BitVec.ult (s.getReg .x26) (s.getReg .x27) then (0x15e0 : Word) else 0x1578) = _
  rw [hs, hl]
  have hx : limit < 2 ^ 64 := hlimit.trans (by decide)
  simp only [BitVec.ult, word_toNat_of_lt _ (hb.trans_lt hx), word_toNat_of_lt _ hx]
  split <;> simp_all

private theorem guardCaptureStep (h : Hash) (s : MachineState) (tree : Word)
    (ri ow lf step capture limit dst : Nat) (target : Bool) (cur : Node129)
    (hp : s.pc = 0x1538) (hs : BgsGuardReady tree ri ow lf step cur s)
    (hc : BgsGuardControl target capture limit dst s)
    (hr : ri < 8) (hstep : step ≤ limit) (hcap : capture ≤ limit) (hlim : limit < 14)
    (ha : dst % 8 = 0) (hd : dst + 16 ≤ 0x1000) :
    ∃ t c, Segment h s t c ∧ c.Fits 19 22 0 0 ∧
      t.pc = (if step < limit then 0x1578 else 0x15e0) ∧
      BgsGuardReady tree ri ow lf step cur t ∧ BgsGuardControl target capture limit dst t ∧
      (if target && decide (step = capture) then GuardSaved t dst (s.getMem 0x2408) ri cur else True) ∧
      Frame s t (fun a => target = true ∧ step = capture ∧ guardWrites dst a) := by
  let b := bgsGuardTarget.res.toState s
  have hb := Segment.ordinary h (signBlockSteps bgsGuardTarget (s := s)
    (signSlice_code (by decide) (by decide) (by decide)) (hp ▸ SymState.init_toState s) trivial)
  have hpc : b.pc = if target then 0x153c else 0x1574 := by
    change (if s.getReg .x24 == 0#64 then (0x1574 : Word) else 0x153c) = _
    rw [hc.targetReg]
    cases target <;> rfl
  have post (u : MachineState) (c : Cost) (hseg : Segment h s u c) (hcost : c.Fits 18 21 0 0)
      (hpu : u.pc = 0x1574) (hru : BgsGuardReady tree ri ow lf step cur u)
      (hcu : BgsGuardControl target capture limit dst u)
      (hm : if target && decide (step = capture) then GuardSaved u dst (s.getMem 0x2408) ri cur else True)
      (hf : Frame s u (fun a => target = true ∧ step = capture ∧ guardWrites dst a)) :
      ∃ t c, Segment h s t c ∧ c.Fits 19 22 0 0 ∧
        t.pc = (if step < limit then 0x1578 else 0x15e0) ∧
        BgsGuardReady tree ri ow lf step cur t ∧ BgsGuardControl target capture limit dst t ∧
        (if target && decide (step = capture) then GuardSaved t dst (s.getMem 0x2408) ri cur else True) ∧
        Frame s t (fun a => target = true ∧ step = capture ∧ guardWrites dst a) := by
    let t := bgsGuardDone.res.toState u
    have hu : Segment h u t ⟨1, 1, 0, 0⟩ := Segment.ordinary h
      (signBlockSteps bgsGuardDone (s := u) (signSlice_code (by decide) (by decide) (by decide))
        (hpu ▸ SymState.init_toState u) trivial)
    refine ⟨t, _, hseg.trans hu, hcost.add (show (⟨1, 1, 0, 0⟩ : Cost).Fits 1 1 0 0 by decide), guardDone_pc u step limit hru.stepReg hcu.limitReg hstep hlim,
      ⟨hru.treeReg, hru.roundReg, hru.ownerReg, hru.leafReg, hru.stepReg, hru.currentLo,
        hru.currentHi, hru.currentTop, hru.inputBase, hru.outputBase⟩,
      ⟨hcu.targetReg, hcu.captureReg, hcu.limitReg, hcu.sigPtr⟩, ?_, hf⟩
    by_cases hsave : (target && decide (step = capture)) = true
    · rw [if_pos hsave] at hm ⊢
      exact ⟨⟨hm.node.1, hm.node.2⟩, hm.top⟩
    · rw [if_neg hsave]
      trivial
  cases target with
  | false =>
    exact post b _ hb (by decide) hpc
      ⟨hs.treeReg, hs.roundReg, hs.ownerReg, hs.leafReg, hs.stepReg, hs.currentLo,
        hs.currentHi, hs.currentTop, hs.inputBase, hs.outputBase⟩
      ⟨hc.targetReg, hc.captureReg, hc.limitReg, hc.sigPtr⟩ trivial (Frame.refl _ _)
  | true =>
    have hpb : b.pc = 0x153c := hpc
    let u := bgsGuardAtCapture.res.toState b
    have hu := Segment.ordinary h (signBlockSteps bgsGuardAtCapture (s := b)
      (signSlice_code (by decide) (by decide) (by decide)) (hpb ▸ SymState.init_toState b) trivial)
    have hpu : u.pc = if step = capture then 0x1540 else 0x1574 := by
      change (if s.getReg .x26 != s.getReg .x25 then (0x1574 : Word) else 0x1540) = _
      rw [hs.stepReg, hc.captureReg]
      by_cases he : step = capture
      · simp [he]
      · have hb : limit < 2 ^ 64 := hlim.trans (by decide)
        have hn := word_neNat (hstep.trans_lt hb) (hcap.trans_lt hb) he
        simp [he, hn]
    by_cases hsame : step = capture
    · let t := bgsGuardCapture.res.toState u
      obtain ⟨hob, hm, hf⟩ := guardCapture_mem u ri dst cur hr hc.sigPtr ha hd hs.roundReg
        hs.currentLo hs.currentHi hs.currentTop
      have ht := Segment.ordinary h (blockSteps bgsGuardCapture (hpu.trans (if_pos hsame)) hob)
      have hd' : MemWord t 0x2468 (BitVec.ofNat 64 dst) :=
        (hf 0x2468 (by decide) (by unfold guardWrites; omega)).trans hc.sigPtr
      refine post t _ ((hb.trans hu).trans ht) (by decide) rfl
        ⟨hs.treeReg, hs.roundReg, hs.ownerReg, hs.leafReg, hs.stepReg, hs.currentLo,
          hs.currentHi, hs.currentTop, hs.inputBase, hs.outputBase⟩
        ⟨hc.targetReg, hc.captureReg, hc.limitReg, hd'⟩ ?_ ?_
      · have hm' : GuardSaved t dst (s.getMem 0x2408) ri cur := ⟨hm.node, hm.top⟩
        simpa only [hsame, decide_true, Bool.true_and, if_true] using hm'
      · exact fun a ha hnot => hf a ha (fun e => hnot ⟨rfl, hsame, e⟩)
    · refine post u _ (hb.trans hu) (by decide) (hpu.trans (if_neg hsame))
        ⟨hs.treeReg, hs.roundReg, hs.ownerReg, hs.leafReg, hs.stepReg, hs.currentLo,
          hs.currentHi, hs.currentTop, hs.inputBase, hs.outputBase⟩
        ⟨hc.targetReg, hc.captureReg, hc.limitReg, hc.sigPtr⟩ ?_ (Frame.refl _ _)
      simp [hsame]

theorem bgsGuardLoop (h : Hash) (s : MachineState) (tree : Word)
    (ri ow lf capture limit dst : Nat) (target : Bool) (start : Node129)
    (hp : s.pc = 0x1538) (hs : BgsGuardReady tree ri ow lf 0 start s)
    (hctl : BgsGuardControl target capture limit dst s)
    (hr : ri < 8) (ho : ow < 64) (hl : lf < 64) (hcap : capture ≤ limit) (hlim : limit < 14)
    (halign : dst % 8 = 0) (hbound : dst + 16 ≤ 0x1000) :
    let node := R2a.Spec.bgsGuardChainF h ri ow lf tree start 0
    ∃ t c, Segment h s t c ∧ c.Fits (56 * limit + 19) (191 * limit + 22) limit limit ∧
      t.pc = 0x15e0 ∧ BgsGuardReady tree ri ow lf limit (node limit) t ∧
      BgsGuardControl target capture limit dst t ∧
      (target = true → GuardSaved t dst (s.getMem 0x2408) ri (node capture)) ∧
      Frame s t (fun a => guardScratch a ∨ target = true ∧ guardWrites dst a) := by
  let node := R2a.Spec.bgsGuardChainF h ri ow lf tree start 0
  let written := fun a => guardScratch a ∨ target = true ∧ guardWrites dst a
  let inv := fun i t =>
    t.pc = 0x1538 ∧ BgsGuardReady tree ri ow lf i (node i) t ∧
    BgsGuardControl target capture limit dst t ∧
    (target = true → capture < i → GuardSaved t dst (s.getMem 0x2408) ri (node capture)) ∧
    (capture ≥ i → MemWord t 0x2408 (s.getMem 0x2408)) ∧ Frame s t written
  have hdst : dst + 8 < 2 ^ 64 := (show dst + 8 < 0x1000 by omega).trans (by decide)
  have carry (i : Nat) (t u : MachineState) (ht : inv i t)
      (hm : if target && decide (i = capture) then GuardSaved u dst (t.getMem 0x2408) ri (node i) else True)
      (hf : Frame t u (fun a => target = true ∧ i = capture ∧ guardWrites dst a))
      (htgt : target = true) (hbefore : capture ≤ i) :
      GuardSaved u dst (s.getMem 0x2408) ri (node capture) := by
    by_cases he : i = capture
    · have hsave : (target && decide (i = capture)) = true := by simp [htgt, he]
      rw [if_pos hsave, he] at hm
      have hmask : t.getMem 0x2408 = s.getMem 0x2408 := ht.2.2.2.2.1 (by omega)
      rwa [hmask] at hm
    · have hsaved := ht.2.2.2.1 htgt (by omega)
      exact ⟨hf.node hdst (fun h => he h.2.1) (fun h => he h.2.1) hsaved.node,
        (hf 0x2408 (by decide) (fun h => he h.2.1)).trans hsaved.top⟩
  have widen {t u : MachineState} {i : Nat}
      (hf : Frame t u (fun a => target = true ∧ i = capture ∧ guardWrites dst a)) :
      Frame t u written := hf.weaken (fun _ hw => Or.inr ⟨hw.1, hw.2.2⟩)
  have advance (i : Nat) (t : MachineState) (hi : i < limit) (ht : inv i t) :
      ∃ u c, Segment h t u c ∧ c.Fits 56 191 1 1 ∧ inv (i + 1) u := by
    obtain ⟨u, ca, hca, hcosta, hpc, hready, hcontrol, hmem, hframe⟩ :=
      guardCaptureStep h t tree ri ow lf i capture limit dst target (node i) ht.1 ht.2.1 ht.2.2.1
        hr hi.le hcap hlim halign hbound
    obtain ⟨v, cb, hcb, hcostb, hpv, hrv, hf0, hf1, hf2, _, _, hfv⟩ :=
      bgsGuardLink_steps h tree ri ow lf i (node i) u (hpc.trans (if_pos hi)) hready hr ho hl (hi.trans hlim)
    have hnode : R2a.Requests.loNode129 (h (reqBgsGuard ri ow lf i tree (node i))) = node (i + 1) := by
      calc
        _ = R2a.Spec.bgsGuardChainF h ri ow lf tree (node i) i 1 := rfl
        _ = node (i + 1) := by
          simpa only [Nat.zero_add] using R2a.Spec.bgsGuardChainF_add h ri ow lf tree start 0 i 1
    have hrv' : BgsGuardReady tree ri ow lf (i + 1) (node (i + 1)) v := hnode ▸ hrv
    have hctl' : BgsGuardControl target capture limit dst v :=
      ⟨hf0.trans hcontrol.targetReg, hf1.trans hcontrol.captureReg, hf2.trans hcontrol.limitReg,
        (hfv 0x2468 (by decide) (by decide)).trans hcontrol.sigPtr⟩
    refine ⟨v, _, hca.trans hcb, hcosta.add hcostb, hpv, hrv', hctl', ?_, ?_,
      (ht.2.2.2.2.2.trans (widen hframe)).trans (hfv.weaken (fun _ hw => Or.inl hw))⟩
    · intro htgt hbefore
      have hm := carry i t u ht hmem hframe htgt (by omega)
      refine ⟨hfv.node hdst ?_ ?_ hm.node, (hfv 0x2408 (by decide) (by decide)).trans hm.top⟩
      · change ¬ guardScratch dst
        omega
      · change ¬ guardScratch (dst + 8)
        omega
    · intro hi'
      exact (hfv 0x2408 (by decide) (by decide)).trans
        ((hframe 0x2408 (by decide) (fun h => by have := h.2.1; omega)).trans (ht.2.2.2.2.1 (by omega)))
  have hinit : inv 0 s :=
    ⟨hp, hs, hctl, fun _ h => False.elim (Nat.not_lt_zero _ h), fun _ => rfl, Frame.refl _ _⟩
  obtain ⟨t, c, ht, hc, hdone⟩ := countedLoop h inv 56 191 1 1 advance s hinit
  obtain ⟨u, ca, ha, hcost, hpc, hready, hcontrol, hmem, hframe⟩ :=
    guardCaptureStep h t tree ri ow lf limit capture limit dst target (node limit)
      hdone.1 hdone.2.1 hdone.2.2.1 hr le_rfl hcap hlim halign hbound
  refine ⟨u, c.add ca, ht.trans ha, ?_, hpc.trans (if_neg (Nat.lt_irrefl _)), hready, hcontrol,
    fun htgt => carry limit t u hdone hmem hframe htgt hcap, hdone.2.2.2.2.2.trans (widen hframe)⟩
  simpa only [Nat.one_mul, Nat.add_zero] using hc.add hcost

def roundCodeword (d : HMsgDecoded) (ri : Fin 8) : Nat :=
  if hi : ri.val < 7 then (d.cws6 ⟨ri.val, hi⟩).val else d.cw7.val

def roundRankBase (ri : Fin 8) : Nat := if ri.val = 7 then 90 else 382

def roundRankPc (ri : Fin 8) : Word := if ri.val = 7 then 0x13cc else 0x1300

structure BgsRoundInput (dec : HMsgDecoded) (ri : Fin 8) (s : MachineState) : Prop where
  pc : s.pc = 0x125c
  round : MemWord s 0x2450 (BitVec.ofNat 64 ri.val)
  tree : MemWord s 0x2440 (BitVec.ofNat 64 dec.treeIdx.val)
  owner : MemWord s 0x2448 (BitVec.ofNat 64 dec.uIdx.val)
  leaves : ∀ i : Fin 8, MemWord s (0x2260 + 8 * i.val) (BitVec.ofNat 64 (dec.leafAt i))
  codewords : ∀ i : Fin 8, MemWord s (0x22a0 + 8 * i.val) (BitVec.ofNat 64 (roundCodeword dec i))

private def bgsRoundStart (ri : Fin 8) : SymState :=
  { SymState.init with
    regs := (RegFile.init.set .x12 (.c 0x2200))
    mem := [(⟨none, 0x2450⟩, .c (BitVec.ofNat 64 ri.val))] }

private theorem bgsRoundStart_toState (s : MachineState) (ri : Fin 8)
    (hp : s.pc = 0x125c) (hr : MemWord s 0x2450 (BitVec.ofNat 64 ri.val))
    (hg : s.getReg .x12 = 0x2200) :
    (bgsRoundStart ri).toState s 0x125c = s := by
  rw [← hp]
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | rfl | exact hg.symm
  · funext a
    change (if a = (0x2450 : Word) then BitVec.ofNat 64 ri.val else s.getMem a) = s.getMem a
    split
    · rename_i he
      rw [he]
      exact hr.symm
    · rfl

shrincs_block bgsMeta0 := pathRun {} Images.signImage 0x1300 65 0x125c (bgsRoundStart 0)
shrincs_block bgsMeta1 := pathRun {} Images.signImage 0x1300 65 0x125c (bgsRoundStart 1)
shrincs_block bgsMeta2 := pathRun {} Images.signImage 0x1300 65 0x125c (bgsRoundStart 2)
shrincs_block bgsMeta3 := pathRun {} Images.signImage 0x1300 65 0x125c (bgsRoundStart 3)
shrincs_block bgsMeta4 := pathRun {} Images.signImage 0x1300 65 0x125c (bgsRoundStart 4)
shrincs_block bgsMeta5 := pathRun {} Images.signImage 0x1300 65 0x125c (bgsRoundStart 5)
shrincs_block bgsMeta6 := pathRun {} Images.signImage 0x1300 65 0x125c (bgsRoundStart 6)
shrincs_block bgsMeta7 := pathRun {} Images.signImage 0x13cc 65 0x125c (bgsRoundStart 7)

def bgsMetaResult (ri : Fin 8) : Result :=
  ![bgsMeta0.res, bgsMeta1.res, bgsMeta2.res, bgsMeta3.res, bgsMeta4.res, bgsMeta5.res,
    bgsMeta6.res, bgsMeta7.res] ri

private theorem bgsMeta_checked (ri : Fin 8) :
    pathRun {} Images.signImage (roundRankPc ri) 65 0x125c (bgsRoundStart ri) = some (bgsMetaResult ri) := by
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
  leafCount : MemWord s 0x24b0 (BitVec.ofNat 64 (2 ^ R2a.Spec.bgsDepth ri.val))
  edgeDepth : MemWord s 0x24b8 (BitVec.ofNat 64 (R2a.Spec.bgsDepth ri.val - 1))
  guardLimit : MemWord s 0x24c0 (BitVec.ofNat 64 (R2a.Spec.bgsCAt ri.val (R2a.Spec.bgsDepth ri.val)))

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
  refine ⟨hTree.trans hs.tree, hRound, ?_, hLeaf.trans (hs.leaves ri), ?_, ?_, ?_, ?_, ?_⟩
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

/-- Load the round's metadata and split the codeword into its two ranks. -/
theorem roundMeta_steps (s : MachineState) (d : HMsgDecoded) (ri : Fin 8) (hs : BgsRoundInput d ri s)
    (hg : s.getReg .x12 = 0x2200) :
    let t := (bgsMetaResult ri).toState s
    let r := bgsMetaResult ri
    Steps Images.signImage s r.steps r.cycles t ∧ r.steps ≤ 40 ∧ r.cycles ≤ 60 ∧
      t.pc = roundRankPc ri ∧ BgsRoundMeta d ri t ∧
      t.getReg .x6 = BitVec.ofNat 64 (roundCodeword d ri / roundRankBase ri) ∧
      t.getReg .x7 = BitVec.ofNat 64 (roundCodeword d ri % roundRankBase ri) ∧
      Frame s t (fun a => (0x2450 ≤ a ∧ a ≤ 0x2470) ∨ (0x24b0 ≤ a ∧ a ≤ 0x24c0)) := by
  have ho : (bgsMetaResult ri).obligs s := by fin_cases ri <;> trivial
  have hr := (pathRun_sound {} Images.signImage (roundRankPc ri) s _ _ _ _ (bgsMeta_checked ri)
    ((Oblig.all_iff s _).mp ho)).1
  rw [bgsRoundStart_toState s ri hs.pc hs.round hg] at hr
  refine ⟨hr, by fin_cases ri <;> decide, by fin_cases ri <;> decide,
    by fin_cases ri <;> rfl, roundMeta_written d ri s hs,
    (bgsMeta_codeword d ri s hs).1, (bgsMeta_codeword d ri s hs).2, ?_⟩
  apply Frame.of_constant_writes
  fin_cases ri <;> decide +kernel

shrincs_block bgsLeafRequest := pathRun {noAlias := true} Images.signImage 0 26 0x15e0 hashBases
shrincs_block bgsLeafStore := pathRun {} Images.signImage 0x1494 22 0x1640 hashBases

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
  congr 1
  omega

private theorem bgsLeafRequest_obligs {s : MachineState} {lf : Nat}
    (hl : s.getReg .x19 = BitVec.ofNat 64 lf) (hlt : lf < 64) :
    bgsLeafRequest.res.obligs s := by
  have ok (o : Nat) (ho : o ≤ 16) (hm : o % 8 = 0) :
      accessValid ((s.getReg .x19 <<< 5) + BitVec.ofNat 64 (0x3000 + o)) 8 = true := by
    rw [bgsLeafAddr s lf 0x3000 o hl]
    apply word_access
    · change 0x3000 + 32 * lf + o + 8 ≤ 16777216
      omega
    · omega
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
    (hn : MemNode s 0x2200 (loNode ans)) (ht : MemWord s 0x2210 (ans.extractLsb' 128 64)) :
    let dst := 0x4000 + 32 * lf
    let t := bgsLeafStore.res.toState s
    bgsLeafStore.res.obligs s ∧ MemNode129 t dst (R2a.Requests.loNode129 ans) ∧
      Frame s t (fun a => a = dst ∨ a = dst + 8 ∨ a = dst + 16) := by
  let dst := 0x4000 + 32 * lf
  have ha (off : Nat) :
      (s.getReg .x19 <<< 5) + BitVec.ofNat 64 (0x4000 + off) = BitVec.ofNat 64 (dst + off) := by
    exact bgsLeafAddr s lf 0x4000 off hi
  have ha0 := ha 0
  simp only [Nat.add_zero] at ha0
  change (s.getReg .x19 <<< 5) + 0x4000#64 = BitVec.ofNat 64 dst at ha0
  have ha8 : (s.getReg .x19 <<< 5) + 0x4008#64 = BitVec.ofNat 64 (dst + 8) := ha 8
  have ha16 : (s.getReg .x19 <<< 5) + 0x4010#64 = BitVec.ofNat 64 (dst + 16) := ha 16
  have hbound : dst + 16 < 0x4800 := by dsimp [dst]; omega
  have hb (off : Nat) (hoff : off ≤ 16) (halign : off % 8 = 0) :
      accessValid (BitVec.ofNat 64 (dst + off)) 8 = true := by
    apply word_access
    · change dst + off + 8 ≤ 16777216
      omega
    · dsimp [dst]
      omega
  have hob : bgsLeafStore.res.obligs s := by
    change accessValid ((s.getReg .x19 <<< 5) + 0x4010#64) 8 = true ∧
      accessValid ((s.getReg .x19 <<< 5) + 0x4008#64) 8 = true ∧
      accessValid ((s.getReg .x19 <<< 5) + 0x4000#64) 8 = true
    rw [ha16, ha8, ha0]
    exact ⟨hb 16 (by decide) (by decide), hb 8 (by decide) (by decide), hb 0 (by decide) (by decide)⟩
  have hw (a : Word) : (bgsLeafStore.res.toState s).getMem a =
      if a = BitVec.ofNat 64 (dst + 16) then topBit64 (R2a.Requests.loNode129 ans).2.2
      else if a = BitVec.ofNat 64 (dst + 8) then (R2a.Requests.loNode129 ans).2.1
      else if a = BitVec.ofNat 64 dst then (R2a.Requests.loNode129 ans).1 else s.getMem a := by
    change (if a = (s.getReg .x19 <<< 5) + 0x4010#64 then chainTop (s.getMem 0x2210)
      else if a = (s.getReg .x19 <<< 5) + 0x4008#64 then chainHi (s.getMem 0x2208) (s.getMem 0x2210)
      else if a = (s.getReg .x19 <<< 5) + 0x4000#64 then s.getMem 0x2200 else s.getMem a) = _
    rw [ha16, ha8, ha0, show s.getMem 0x2210 = _ from ht,
      show s.getMem 0x2208 = ans.extractLsb' 64 64 from hn.2,
      chainHelper_top, chainHelper_hi, show s.getMem 0x2200 = _ from hn.1]
    rfl
  exact ⟨hob, nodeStore129 (hbound.trans (by decide)) hw⟩

/-- Hash a leaf from its guard endpoint and the associated next-round root. -/
theorem bgsLeaf_steps (h : Hash) (s : MachineState) (tree : Word) (ri ow lf step : Nat)
    (guard child : Node129) (hp : s.pc = 0x15e0) (hs : BgsGuardReady tree ri ow lf step guard s)
    (hr : ri < 8) (ho : ow < 64) (hl : lf < 64)
    (hc : MemNode129 s (0x3000 + 32 * lf) child) :
    let node := R2a.Requests.loNode129 (h (reqBgsLeaf ri ow lf tree guard child))
    ∃ t c, Segment h s t c ∧ c.Fits 47 179 1 1 ∧ t.pc = 0x1494 ∧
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
    · exact hashArgumentsValid_one (by rfl) (by rfl) (by rfl : _ = 0x2200#64)
        (by decide) (by decide)
    · apply hashInput_one (a := 0x2000) (by rfl) (by rfl) (by decide) (by decide)
      intro i
      have hw := bgsLeafRequest_words s i
      have hchild0 : s.getMem ((s.getReg .x19 <<< 5) + 0x3000) = child.1 := by
        change s.getMem ((s.getReg .x19 <<< 5) + BitVec.ofNat 64 (0x3000 + 0)) = _
        rw [bgsLeafAddr s lf 0x3000 0 hs.leafReg, Nat.add_zero]
        exact hc.1
      have hchild1 : s.getMem ((s.getReg .x19 <<< 5) + 0x3008) = child.2.1 := by
        change s.getMem ((s.getReg .x19 <<< 5) + BitVec.ofNat 64 (0x3000 + 8)) = _
        rw [bgsLeafAddr s lf 0x3000 8 hs.leafReg]
        exact hc.2.1
      have hchild2 : s.getMem ((s.getReg .x19 <<< 5) + 0x3010) = topBit64 child.2.2 := by
        change s.getMem ((s.getReg .x19 <<< 5) + BitVec.ofNat 64 (0x3000 + 16)) = _
        rw [bgsLeafAddr s lf 0x3000 16 hs.leafReg]
        exact hc.2.2
      dsimp only at hw
      rw [hchild0, hchild1, hchild2, hs.roundReg, hs.ownerReg, hs.leafReg, hs.treeReg, hs.currentLo,
        hs.currentHi, hs.currentTop, bgsLeafHeader_eq _ _ _ hr ho hl] at hw
      exact hw
  obtain ⟨hob, hn, hf⟩ := bgsLeafStore_frame post lf hs.leafReg hl ans ⟨rfl, rfl⟩ rfl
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

shrincs_block guardLoad := pathRun {} Images.signImage 0x1518 18 0x14f8 hashBases
shrincs_block guardCheckOwner := symRunAux {} (signSlice 0x1518 1) 0x1518 1 SymState.init
shrincs_block guardCheckLeaf := symRunAux {} (signSlice 0x151c 2) 0x151c 2 SymState.init
shrincs_block guardMark := pathRun {} Images.signImage 0x1528 2 0x1524 SymState.init
shrincs_block guardInit := pathRun {} Images.signImage 0x1538 9 0x1528 hashBases

structure BgsLeafMeta (owner leaf limit exponent dst : Nat) (s : MachineState) : Prop where
  targetOwner : MemWord s 0x2458 (BitVec.ofNat 64 owner)
  targetLeaf : MemWord s 0x2460 (BitVec.ofNat 64 leaf)
  guardLimit : MemWord s 0x24c0 (BitVec.ofNat 64 limit)
  guardExp : MemWord s 0x2310 (BitVec.ofNat 64 exponent)
  signature : MemWord s 0x2468 (BitVec.ofNat 64 dst)

private theorem guardOwner_pc (s : MachineState) (x y : Nat)
    (hx : s.getReg .x18 = BitVec.ofNat 64 x) (hy : s.getReg .x5 = BitVec.ofNat 64 y)
    (hb : x < 64) (hc : y < 64) :
    (guardCheckOwner.res.toState s).pc = if x = y then 0x151c else 0x1528 := by
  change (if s.getReg .x18 != s.getReg .x5 then (0x1528 : Word) else 0x151c) = _
  rw [hx, hy]
  by_cases he : x = y
  · simp [he]
  · have hn := word_neNat (hb.trans (by decide)) (hc.trans (by decide)) he
    simp [he, hn]

private theorem guardLeaf_pc (s : MachineState) (x y : Nat)
    (hx : s.getReg .x19 = BitVec.ofNat 64 x) (hy : s.getReg .x30 = 0x2458)
    (hym : MemWord s 0x2460 (BitVec.ofNat 64 y))
    (hb : x < 64) (hc : y < 64) :
    (guardCheckLeaf.res.toState s).pc = if x = y then 0x1524 else 0x1528 := by
  change (if s.getReg .x19 != s.getMem (s.getReg .x30 + 8) then (0x1528 : Word) else 0x1524) = _
  rw [hx, hy, show (0x2458 : Word) + 8 = 0x2460 from rfl, show s.getMem 0x2460 = _ from hym]
  by_cases he : x = y
  · simp [he]
  · have hn := word_neNat (hb.trans (by decide)) (hc.trans (by decide)) he
    simp [he, hn]

private theorem guardTarget_steps (h : Hash) (s : MachineState) (x y u v : Nat)
    (hp : s.pc = 0x1518) (hx : s.getReg .x18 = BitVec.ofNat 64 x)
    (hy : s.getReg .x19 = BitVec.ofNat 64 y) (hu : s.getReg .x5 = BitVec.ofNat 64 u)
    (hv : MemWord s 0x2460 (BitVec.ofNat 64 v)) (ht : s.getReg .x30 = 0x2458) (hz : s.getReg .x24 = 0)
    (hxb : x < 64) (hyb : y < 64) (hub : u < 64) (hvb : v < 64) :
    ∃ t c, Segment h s t c ∧ c.Fits 4 4 0 0 ∧ t.pc = 0x1528 ∧
      t.getReg .x24 = (if x = u ∧ y = v then 1 else 0) ∧ t.mem = s.mem ∧
      (∀ r ∈ ([.x12, .x8, .x9, .x18, .x19, .x21, .x22, .x23, .x10] : List Reg), t.getReg r = s.getReg r) := by
  let t := guardCheckOwner.res.toState s
  have ha := Segment.ordinary h (signBlockSteps guardCheckOwner (s := s)
    (signSlice_code (by decide) (by decide) (by decide)) (hp ▸ SymState.init_toState s) trivial)
  have hta := guardOwner_pc s x u hx hu hxb hub
  by_cases hoa : x = u
  · have hpt := hta.trans (if_pos hoa)
    let w := guardCheckLeaf.res.toState t
    have hob : guardCheckLeaf.res.obligs t := by
      change accessValid (s.getReg .x30 + 8) 8 = true
      rw [ht]
      decide
    have hb := Segment.ordinary h (signBlockSteps guardCheckLeaf (s := t)
      (signSlice_code (by decide) (by decide) (by decide)) (hpt ▸ SymState.init_toState t) hob)
    have hwb := guardLeaf_pc t y v hy ht hv hyb hvb
    by_cases hlf : y = v
    · let z := guardMark.res.toState w
      have hc := Segment.ordinary h (blockSteps guardMark (hwb.trans (if_pos hlf)) trivial)
      refine ⟨z, _, (ha.trans hb).trans hc, by decide, rfl, ?_, rfl, ?_⟩
      · rw [if_pos ⟨hoa, hlf⟩]
        rfl
      · intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · refine ⟨w, _, ha.trans hb, by decide, hwb.trans (if_neg hlf), ?_, rfl, ?_⟩
      · rw [if_neg (fun h => hlf h.2)]
        exact hz
      · intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · refine ⟨t, _, ha, by decide, hta.trans (if_neg hoa), ?_, rfl, ?_⟩
    · rw [if_neg (fun h => hoa h.1)]
      exact hz
    · intro r hr
      cases r <;> rfl

/-- Load the secret digest and initialize the guard loop's target and capture step. -/
theorem bgsGuardInit_steps (h : Hash) (s : MachineState) (tree : Word)
    (ri ow lf targetOwner targetLeaf limit exponent dst : Nat) (ans : BitVec 256)
    (hp : s.pc = 0x14f8) (hs : BgsLeafRegs tree ri ow lf s)
    (hm : BgsLeafMeta targetOwner targetLeaf limit exponent dst s)
    (hlo : MemNode s 0x2200 (loNode ans)) (htop : MemWord s 0x2210 (ans.extractLsb' 128 64))
    (how : ow < 64) (hlf : lf < 64) (hto : targetOwner < 64) (htl : targetLeaf < 64)
    (he : exponent ≤ limit) :
    let target := decide (ow = targetOwner ∧ lf = targetLeaf)
    ∃ t c, Segment h s t c ∧ c.Fits 29 32 0 0 ∧ t.pc = 0x1538 ∧
      BgsGuardReady tree ri ow lf 0 (R2a.Requests.loNode129 ans) t ∧
      BgsGuardControl target (limit - exponent) limit dst t ∧ t.mem = s.mem := by
  let u := guardLoad.res.toState s
  have hp₁ := Segment.ordinary h (hashBasesSteps guardLoad hp hs.inputBase hs.outputBase trivial)
  obtain ⟨v, c, hv, hc, hpv, htarget, hmem, hregs⟩ :=
    guardTarget_steps h u ow lf targetOwner targetLeaf rfl hs.ownerReg hs.leafReg hm.targetOwner
      hm.targetLeaf rfl rfl how hlf hto htl
  have keep (a : Word) : v.getMem a = s.getMem a := by
    change v.mem a = s.mem a
    exact congrFun hmem a
  let t := guardInit.res.toState v
  have ht := Segment.ordinary h (hashBasesSteps guardInit hpv
    ((hregs .x10 (by decide)).trans rfl) ((hregs .x12 (by decide)).trans rfl) trivial)
  have hhi : t.getReg .x22 = (R2a.Requests.loNode129 ans).2.1 := by
    change v.getReg .x22 = _
    rw [hregs .x22 (by decide)]
    change chainHi (s.getMem 0x2208) (s.getMem 0x2210) = _
    rw [show s.getMem 0x2208 = _ from hlo.2, show s.getMem 0x2210 = _ from htop]
    exact chainHelper_hi ans
  have hlow : t.getReg .x21 = (R2a.Requests.loNode129 ans).1 := by
    change v.getReg .x21 = _
    rw [hregs .x21 (by decide)]
    exact hlo.1
  have htt : t.getReg .x23 = topBit64 (R2a.Requests.loNode129 ans).2.2 := by
    change v.getReg .x23 = _
    rw [hregs .x23 (by decide)]
    change chainTop (s.getMem 0x2210) = _
    rw [show s.getMem 0x2210 = _ from htop]
    exact chainHelper_top ans
  have hbound : t.getReg .x27 = BitVec.ofNat 64 limit :=
    (keep 0x24c0).trans hm.guardLimit
  have hcap : t.getReg .x25 = BitVec.ofNat 64 (limit - exponent) := by
    change v.getMem 0x24c0 - v.getMem 0x2310 = _
    rw [keep, keep, show s.getMem 0x24c0 = _ from hm.guardLimit, show s.getMem 0x2310 = _ from hm.guardExp]
    conv_lhs => rw [show limit = limit - exponent + exponent by omega, ← word_addNat]
    exact add_sub_cancel_right _ _
  have hctl : BgsGuardControl (decide (ow = targetOwner ∧ lf = targetLeaf)) (limit - exponent) limit dst t := by
    refine ⟨?_, hcap, hbound, (keep 0x2468).trans hm.signature⟩
    change v.getReg .x24 = _
    simpa only [decide_eq_true_eq] using htarget
  refine ⟨t, _, (hp₁.trans hv).trans ht, ?_, rfl,
    ⟨(hregs .x8 (by decide)).trans hs.treeReg, (hregs .x9 (by decide)).trans hs.roundReg,
      (hregs .x18 (by decide)).trans hs.ownerReg, (hregs .x19 (by decide)).trans hs.leafReg, rfl,
      hlow, hhi, htt, rfl, rfl⟩, hctl, hmem⟩
  exact ((show (⟨17, 20, 0, 0⟩ : Cost).Fits 17 20 0 0 by decide).add hc).add
    (show (⟨4, 4, 0, 0⟩ : Cost).Fits 8 8 0 0 by decide)

shrincs_block bgsEdgeRequest := pathRun {} Images.signImage 0 24 0x178c hashBases
shrincs_block bgsEdgeReturn := pathRun {} Images.signImage 0x171c 16 0x17e4 hashBases

structure BgsEdgeReady (tree : Word) (ri ow depth idx step : Nat) (cur : Node129) (s : MachineState) : Prop where
  treeReg : s.getReg .x8 = tree
  roundReg : s.getReg .x9 = BitVec.ofNat 64 ri
  ownerReg : s.getReg .x18 = BitVec.ofNat 64 ow
  depthReg : s.getReg .x19 = BitVec.ofNat 64 depth
  indexReg : s.getReg .x24 = BitVec.ofNat 64 idx
  stepReg : s.getReg .x27 = BitVec.ofNat 64 step
  currentLo : s.getReg .x25 = cur.1
  currentHi : s.getReg .x26 = cur.2.1
  currentTop : s.getReg .x13 = topBit64 cur.2.2
  inputBase : s.getReg .x10 = 0x2000
  outputBase : s.getReg .x12 = 0x2200

private def bgsEdgeHeader (ri ow d i st : Word) : Word :=
  12 ||| (ri <<< 8) ||| (ow <<< 12) ||| (d <<< 18) ||| (i <<< 21) ||| (st <<< 28)

private theorem bgsEdgeHeader_eq (ri ow d i st : Nat)
    (hr : ri < 8) (ho : ow < 64) (hd : d < 6) (hi : i < 64) (hs : st < 16) :
    bgsEdgeHeader (BitVec.ofNat 64 ri) (BitVec.ofNat 64 ow) (BitVec.ofNat 64 d)
      (BitVec.ofNat 64 i) (BitVec.ofNat 64 st) = w0BgsEdge ri ow d i st := by
  have ha : 12 + ri * 2 ^ 8 < 2 ^ 12 := by omega
  have hb : 12 + ri * 2 ^ 8 + ow * 2 ^ 12 < 2 ^ 18 := by omega
  have hc : 12 + ri * 2 ^ 8 + ow * 2 ^ 12 + d * 2 ^ 18 < 2 ^ 21 := by omega
  have he : 12 + ri * 2 ^ 8 + ow * 2 ^ 12 + d * 2 ^ 18 + i * 2 ^ 21 < 2 ^ 28 := by omega
  have hh : 12 + ri * 2 ^ 8 + ow * 2 ^ 12 + d * 2 ^ 18 + i * 2 ^ 21 + st * 2 ^ 28 < 2 ^ 32 := by omega
  change ((((BitVec.ofNat 64 12 ||| (BitVec.ofNat 64 ri <<< 8)) ||| (BitVec.ofNat 64 ow <<< 12)) |||
    (BitVec.ofNat 64 d <<< 18)) ||| (BitVec.ofNat 64 i <<< 21)) ||| (BitVec.ofNat 64 st <<< 28) = _
  rw [word_or_shift 12 ri 8 (by decide) (ha.trans (by decide)),
    word_or_shift _ ow 12 ha (hb.trans (by decide)), word_or_shift _ d 18 hb (hc.trans (by decide)),
    word_or_shift _ i 21 hc (he.trans (by decide)), word_or_shift _ st 28 he (hh.trans (by decide))]
  unfold w0BgsEdge
  rw [Nat.mod_eq_of_lt (hr.trans (by decide : 8 < 16)), Nat.mod_eq_of_lt ho,
    Nat.mod_eq_of_lt (hd.trans (by decide : 6 < 8)), Nat.mod_eq_of_lt (hi.trans (by decide : 64 < 128)),
    Nat.mod_eq_of_lt hs]
  simp only [Nat.mul_comm ri, Nat.mul_comm ow, Nat.mul_comm d, Nat.mul_comm i, Nat.mul_comm st]

private theorem bgsEdgeRequest_words (s : MachineState) (i : Fin 8) :
    MemWord (bgsEdgeRequest.res.toState s) (0x2000 + 8 * i.val)
      (![bgsEdgeHeader (s.getReg .x9) (s.getReg .x18) (s.getReg .x19) (s.getReg .x24) (s.getReg .x27),
        s.getReg .x8, s.getReg .x25, s.getReg .x26, 0, 0, s.getReg .x13, 0] i) := by
  fin_cases i <;> rfl

/-- Hash a BGS edge link and advance its step counter. -/
theorem bgsEdgeLink_steps (h : Hash) (s : MachineState) (tree : Word) (ri ow d i st : Nat) (cur : Node129)
    (hp : s.pc = 0x178c) (hs : BgsEdgeReady tree ri ow d i st cur s)
    (hr : ri < 8) (ho : ow < 64) (hd : d < 6) (hi : i < 64) (hst : st < 16) :
    ∃ t c, Segment h s t c ∧ c.Fits 39 171 1 1 ∧ t.pc = 0x171c ∧
      BgsEdgeReady tree ri ow d i (st + 1) (R2a.Requests.loNode129 (h (reqBgsEdge ri ow d i st tree cur))) t ∧
      t.getReg .x20 = s.getReg .x20 ∧ t.getReg .x21 = s.getReg .x21 ∧
      t.getReg .x22 = s.getReg .x22 ∧ t.getReg .x23 = s.getReg .x23 ∧ Frame s t bgsPrfScratch := by
  let pre := bgsEdgeRequest.res.toState s
  let q := reqBgsEdge ri ow d i st tree cur
  let post := writeHash pre (h q)
  let t := bgsEdgeReturn.res.toState post
  have hpre := Segment.ordinary h (hashBasesSteps bgsEdgeRequest hp hs.inputBase hs.outputBase trivial)
  have he : Segment h pre post ⟨1, 130, 1, 1⟩ := by
    apply Segment.hash h (blocks_ecall bgsEdgeRequest s trivial rfl) (by rfl)
    · exact hashArgumentsValid_one (by rfl) (by rfl) (by rfl : _ = 0x2200#64)
        (by decide) (by decide)
    · apply hashInput_one (a := 0x2000) (by rfl) (by rfl) (by decide) (by decide)
      intro j
      have hw := bgsEdgeRequest_words s j
      rw [hs.roundReg, hs.ownerReg, hs.depthReg, hs.indexReg, hs.stepReg, hs.treeReg, hs.currentLo,
        hs.currentHi, hs.currentTop, bgsEdgeHeader_eq _ _ _ _ _ hr ho hd hi hst] at hw
      exact hw
  have ht := Segment.ordinary h (hashBasesSteps bgsEdgeReturn (s := post) (by rfl) (by rfl) (by rfl) trivial)
  have hf₁ := Frame.of_constant_writes s bgsEdgeRequest.res bgsPrfScratch (by decide +kernel)
  have hf₂ : Frame pre post bgsPrfScratch := by
    apply Frame.of_hash
    intro i
    change bgsPrfScratch ((0x2200 : Word) + BitVec.ofNat 64 (8 * i.val)).toNat
    fin_cases i <;> decide
  refine ⟨t, _, (hpre.trans he).trans ht, by decide, rfl,
    ⟨hs.treeReg, hs.roundReg, hs.ownerReg, hs.depthReg, hs.indexReg, ?_, rfl, chainHelper_hi (h q), chainHelper_top (h q), rfl, rfl⟩,
    rfl, rfl, rfl, rfl, hf₁.trans hf₂⟩
  change s.getReg .x27 + 1 = _
  rw [hs.stepReg]
  exact word_addNat st 1

shrincs_block bgsMergeBranch := symRunAux {} (signSlice 0x1824 1) 0x1824 1 SymState.init
shrincs_block bgsMergeRequest := pathRun {noAlias := true} Images.signImage 0 31 0x1828 hashBases
shrincs_block bgsMergeStore := pathRun {} Images.signImage 0x1824 22 0x189c hashBases

structure BgsMergeReady (tree : Word) (ri ow d p count : Nat) (s : MachineState) : Prop where
  treeReg : s.getReg .x8 = tree
  roundReg : s.getReg .x9 = BitVec.ofNat 64 ri
  ownerReg : s.getReg .x18 = BitVec.ofNat 64 ow
  depthReg : s.getReg .x19 = BitVec.ofNat 64 d
  parent : s.getReg .x24 = BitVec.ofNat 64 p
  countReg : s.getReg .x21 = BitVec.ofNat 64 count
  inputBase : s.getReg .x10 = 0x2000
  outputBase : s.getReg .x12 = 0x2200
private def bgsMergeHeader (ri ow d p : Word) : Word :=
  16 ||| (ri <<< 8) ||| (ow <<< 12) ||| (d <<< 18) ||| (p <<< 21)

private theorem bgsMergeHeader_eq (ri ow d p : Nat)
    (hr : ri < 8) (ho : ow < 64) (hd : d < 6) (hp : p < 32) :
    bgsMergeHeader (BitVec.ofNat 64 ri) (BitVec.ofNat 64 ow) (BitVec.ofNat 64 d)
      (BitVec.ofNat 64 p) = w0BgsMerge ri ow d p := by
  have ha : 16 + ri * 2 ^ 8 < 2 ^ 12 := by omega
  have hb : 16 + ri * 2 ^ 8 + ow * 2 ^ 12 < 2 ^ 18 := by omega
  have hc : 16 + ri * 2 ^ 8 + ow * 2 ^ 12 + d * 2 ^ 18 < 2 ^ 21 := by omega
  have he : 16 + ri * 2 ^ 8 + ow * 2 ^ 12 + d * 2 ^ 18 + p * 2 ^ 21 < 2 ^ 28 := by omega
  change (((BitVec.ofNat 64 16 ||| (BitVec.ofNat 64 ri <<< 8)) ||| (BitVec.ofNat 64 ow <<< 12)) |||
    (BitVec.ofNat 64 d <<< 18)) ||| (BitVec.ofNat 64 p <<< 21) = _
  rw [word_or_shift 16 ri 8 (by decide) (ha.trans (by decide)),
    word_or_shift _ ow 12 ha (hb.trans (by decide)), word_or_shift _ d 18 hb (hc.trans (by decide)),
    word_or_shift _ p 21 hc (he.trans (by decide))]
  unfold w0BgsMerge
  rw [Nat.mod_eq_of_lt (hr.trans (by decide : 8 < 16)), Nat.mod_eq_of_lt ho,
    Nat.mod_eq_of_lt (hd.trans (by decide : 6 < 8)), Nat.mod_eq_of_lt (hp.trans (by decide : 32 < 64))]
  simp only [Nat.mul_comm ri, Nat.mul_comm ow, Nat.mul_comm d, Nat.mul_comm p]

private theorem bgsMergeAddress (s : MachineState) (p shift off : Nat)
    (hp : s.getReg .x24 = BitVec.ofNat 64 p) :
    (s.getReg .x24 <<< shift) + BitVec.ofNat 64 (0x4000 + off) =
      BitVec.ofNat 64 (0x4000 + p * 2 ^ shift + off) := by
  rw [hp, word_shiftNat, word_addNat]
  congr 1
  omega

private theorem bgsMergeBranch_pc (s : MachineState) (p count : Nat)
    (hp : s.getReg .x24 = BitVec.ofNat 64 p) (hc : s.getReg .x21 = BitVec.ofNat 64 count)
    (hsmall : p ≤ count) (hcount : count ≤ 32) :
    (bgsMergeBranch.res.toState s).pc = if p < count then 0x1828 else 0x18cc := by
  change (if !BitVec.ult (s.getReg .x24) (s.getReg .x21) then (0x18cc : Word) else 0x1828) = _
  have hb : count < 2 ^ 64 := hcount.trans_lt (by decide)
  rw [hp, hc]
  simp only [BitVec.ult, word_toNat_of_lt _ (hsmall.trans_lt hb), word_toNat_of_lt _ hb]
  split <;> simp_all

private theorem bgsMergeStore_frame (s : MachineState) (p : Nat)
    (hi : s.getReg .x24 = BitVec.ofNat 64 p) (hlt : p < 32) (ans : BitVec 256)
    (hn : MemNode s 0x2200 (loNode ans)) (ht : MemWord s 0x2210 (ans.extractLsb' 128 64)) :
    let dst := 0x4000 + 32 * p
    let t := bgsMergeStore.res.toState s
    bgsMergeStore.res.obligs s ∧ MemNode129 t dst (R2a.Requests.loNode129 ans) ∧
      Frame s t (fun a => a = dst ∨ a = dst + 8 ∨ a = dst + 16) := by
  let dst := 0x4000 + 32 * p
  have ha (off : Nat) :
      (s.getReg .x24 <<< 5) + BitVec.ofNat 64 (0x4000 + off) = BitVec.ofNat 64 (dst + off) := by
    simpa only [dst, Nat.reducePow, Nat.mul_comm p 32] using bgsMergeAddress s p 5 off hi
  have ha0 := ha 0
  simp only [Nat.add_zero] at ha0
  change (s.getReg .x24 <<< 5) + 0x4000#64 = BitVec.ofNat 64 dst at ha0
  have ha8 : (s.getReg .x24 <<< 5) + 0x4008#64 = BitVec.ofNat 64 (dst + 8) := ha 8
  have ha16 : (s.getReg .x24 <<< 5) + 0x4010#64 = BitVec.ofNat 64 (dst + 16) := ha 16
  have hbound : dst + 16 < 0x4800 := by dsimp [dst]; omega
  have hb (off : Nat) (hoff : off ≤ 16) (halign : off % 8 = 0) :
      accessValid (BitVec.ofNat 64 (dst + off)) 8 = true := by
    apply word_access
    · change dst + off + 8 ≤ 16777216
      omega
    · dsimp [dst]
      omega
  have hob : bgsMergeStore.res.obligs s := by
    change accessValid ((s.getReg .x24 <<< 5) + 0x4010#64) 8 = true ∧
      accessValid ((s.getReg .x24 <<< 5) + 0x4008#64) 8 = true ∧
      accessValid ((s.getReg .x24 <<< 5) + 0x4000#64) 8 = true
    rw [ha16, ha8, ha0]
    exact ⟨hb 16 (by decide) (by decide), hb 8 (by decide) (by decide), hb 0 (by decide) (by decide)⟩
  have hw (a : Word) : (bgsMergeStore.res.toState s).getMem a =
      if a = BitVec.ofNat 64 (dst + 16) then topBit64 (R2a.Requests.loNode129 ans).2.2
      else if a = BitVec.ofNat 64 (dst + 8) then (R2a.Requests.loNode129 ans).2.1
      else if a = BitVec.ofNat 64 dst then (R2a.Requests.loNode129 ans).1 else s.getMem a := by
    change (if a = (s.getReg .x24 <<< 5) + 0x4010#64 then chainTop (s.getMem 0x2210)
      else if a = (s.getReg .x24 <<< 5) + 0x4008#64 then chainHi (s.getMem 0x2208) (s.getMem 0x2210)
      else if a = (s.getReg .x24 <<< 5) + 0x4000#64 then s.getMem 0x2200 else s.getMem a) = _
    rw [ha16, ha8, ha0, show s.getMem 0x2210 = _ from ht,
      show s.getMem 0x2208 = ans.extractLsb' 64 64 from hn.2,
      chainHelper_top, chainHelper_hi, show s.getMem 0x2200 = _ from hn.1]
    rfl
  exact ⟨hob, nodeStore129 (hbound.trans (by decide)) hw⟩

private theorem bgsMergeRequest_obligs {s : MachineState} {p : Nat}
    (hp : s.getReg .x24 = BitVec.ofNat 64 p) (hsmall : p < 32) :
    bgsMergeRequest.res.obligs s := by
  have valid (o : Nat) (ho : o ≤ 48) (hm : o % 8 = 0) :
      accessValid ((s.getReg .x24 <<< 6) + BitVec.ofNat 64 (0x4000 + o)) 8 = true := by
    rw [bgsMergeAddress s p 6 o hp]
    exact word_access (by unfold MEMORY_BYTES; omega) (by omega)
  have separate (o low : Nat) (ho : o ≤ 48) (hlow : low < 0x4000) :
      ((s.getReg .x24 <<< 6) + BitVec.ofNat 64 (0x4000 + o)) ≠ BitVec.ofNat 64 low := by
    rw [bgsMergeAddress s p 6 o hp]
    have hb : 0x4000 + p * 2 ^ 6 + o < 0x4800 := by omega
    exact word_neNat (hb.trans (by decide)) (hlow.trans (by decide)) (by omega)
  simp only [bgsMergeRequest.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
  change ((s.getReg .x24 <<< 6) + BitVec.ofNat 64 (0x4000 + 48)) ≠ BitVec.ofNat 64 0x2000 ∧
    ((s.getReg .x24 <<< 6) + BitVec.ofNat 64 (0x4000 + 48)) ≠ BitVec.ofNat 64 0x2008 ∧
    ((s.getReg .x24 <<< 6) + BitVec.ofNat 64 (0x4000 + 48)) ≠ BitVec.ofNat 64 0x2010 ∧
    ((s.getReg .x24 <<< 6) + BitVec.ofNat 64 (0x4000 + 48)) ≠ BitVec.ofNat 64 0x2018 ∧
    ((s.getReg .x24 <<< 6) + BitVec.ofNat 64 (0x4000 + 48)) ≠ BitVec.ofNat 64 0x2020 ∧
    ((s.getReg .x24 <<< 6) + BitVec.ofNat 64 (0x4000 + 48)) ≠ BitVec.ofNat 64 0x2028 ∧
    ((s.getReg .x24 <<< 6) + BitVec.ofNat 64 (0x4000 + 48)) ≠ BitVec.ofNat 64 0x2030 ∧
    accessValid ((s.getReg .x24 <<< 6) + BitVec.ofNat 64 (0x4000 + 48)) 8 = true ∧
    ((s.getReg .x24 <<< 6) + BitVec.ofNat 64 (0x4000 + 16)) ≠ BitVec.ofNat 64 0x2000 ∧
    ((s.getReg .x24 <<< 6) + BitVec.ofNat 64 (0x4000 + 16)) ≠ BitVec.ofNat 64 0x2008 ∧
    ((s.getReg .x24 <<< 6) + BitVec.ofNat 64 (0x4000 + 16)) ≠ BitVec.ofNat 64 0x2010 ∧
    ((s.getReg .x24 <<< 6) + BitVec.ofNat 64 (0x4000 + 16)) ≠ BitVec.ofNat 64 0x2018 ∧
    ((s.getReg .x24 <<< 6) + BitVec.ofNat 64 (0x4000 + 16)) ≠ BitVec.ofNat 64 0x2020 ∧
    ((s.getReg .x24 <<< 6) + BitVec.ofNat 64 (0x4000 + 16)) ≠ BitVec.ofNat 64 0x2028 ∧
    accessValid ((s.getReg .x24 <<< 6) + BitVec.ofNat 64 (0x4000 + 16)) 8 = true ∧
    ((s.getReg .x24 <<< 6) + BitVec.ofNat 64 (0x4000 + 40)) ≠ BitVec.ofNat 64 0x2000 ∧
    ((s.getReg .x24 <<< 6) + BitVec.ofNat 64 (0x4000 + 40)) ≠ BitVec.ofNat 64 0x2008 ∧
    ((s.getReg .x24 <<< 6) + BitVec.ofNat 64 (0x4000 + 40)) ≠ BitVec.ofNat 64 0x2010 ∧
    ((s.getReg .x24 <<< 6) + BitVec.ofNat 64 (0x4000 + 40)) ≠ BitVec.ofNat 64 0x2018 ∧
    ((s.getReg .x24 <<< 6) + BitVec.ofNat 64 (0x4000 + 40)) ≠ BitVec.ofNat 64 0x2020 ∧
    accessValid ((s.getReg .x24 <<< 6) + BitVec.ofNat 64 (0x4000 + 40)) 8 = true ∧
    ((s.getReg .x24 <<< 6) + BitVec.ofNat 64 (0x4000 + 32)) ≠ BitVec.ofNat 64 0x2000 ∧
    ((s.getReg .x24 <<< 6) + BitVec.ofNat 64 (0x4000 + 32)) ≠ BitVec.ofNat 64 0x2008 ∧
    ((s.getReg .x24 <<< 6) + BitVec.ofNat 64 (0x4000 + 32)) ≠ BitVec.ofNat 64 0x2010 ∧
    ((s.getReg .x24 <<< 6) + BitVec.ofNat 64 (0x4000 + 32)) ≠ BitVec.ofNat 64 0x2018 ∧
    accessValid ((s.getReg .x24 <<< 6) + BitVec.ofNat 64 (0x4000 + 32)) 8 = true ∧
    ((s.getReg .x24 <<< 6) + BitVec.ofNat 64 (0x4000 + 8)) ≠ BitVec.ofNat 64 0x2000 ∧
    ((s.getReg .x24 <<< 6) + BitVec.ofNat 64 (0x4000 + 8)) ≠ BitVec.ofNat 64 0x2008 ∧
    ((s.getReg .x24 <<< 6) + BitVec.ofNat 64 (0x4000 + 8)) ≠ BitVec.ofNat 64 0x2010 ∧
    accessValid ((s.getReg .x24 <<< 6) + BitVec.ofNat 64 (0x4000 + 8)) 8 = true ∧
    ((s.getReg .x24 <<< 6) + BitVec.ofNat 64 (0x4000 + 0)) ≠ BitVec.ofNat 64 0x2000 ∧
    ((s.getReg .x24 <<< 6) + BitVec.ofNat 64 (0x4000 + 0)) ≠ BitVec.ofNat 64 0x2008 ∧
    accessValid ((s.getReg .x24 <<< 6) + BitVec.ofNat 64 (0x4000 + 0)) 8 = true
  repeat' apply And.intro
  · exact separate 48 0x2000 (by decide) (by decide)
  · exact separate 48 0x2008 (by decide) (by decide)
  · exact separate 48 0x2010 (by decide) (by decide)
  · exact separate 48 0x2018 (by decide) (by decide)
  · exact separate 48 0x2020 (by decide) (by decide)
  · exact separate 48 0x2028 (by decide) (by decide)
  · exact separate 48 0x2030 (by decide) (by decide)
  · exact valid 48 (by decide) (by decide)
  · exact separate 16 0x2000 (by decide) (by decide)
  · exact separate 16 0x2008 (by decide) (by decide)
  · exact separate 16 0x2010 (by decide) (by decide)
  · exact separate 16 0x2018 (by decide) (by decide)
  · exact separate 16 0x2020 (by decide) (by decide)
  · exact separate 16 0x2028 (by decide) (by decide)
  · exact valid 16 (by decide) (by decide)
  · exact separate 40 0x2000 (by decide) (by decide)
  · exact separate 40 0x2008 (by decide) (by decide)
  · exact separate 40 0x2010 (by decide) (by decide)
  · exact separate 40 0x2018 (by decide) (by decide)
  · exact separate 40 0x2020 (by decide) (by decide)
  · exact valid 40 (by decide) (by decide)
  · exact separate 32 0x2000 (by decide) (by decide)
  · exact separate 32 0x2008 (by decide) (by decide)
  · exact separate 32 0x2010 (by decide) (by decide)
  · exact separate 32 0x2018 (by decide) (by decide)
  · exact valid 32 (by decide) (by decide)
  · exact separate 8 0x2000 (by decide) (by decide)
  · exact separate 8 0x2008 (by decide) (by decide)
  · exact separate 8 0x2010 (by decide) (by decide)
  · exact valid 8 (by decide) (by decide)
  · exact separate 0 0x2000 (by decide) (by decide)
  · exact separate 0 0x2008 (by decide) (by decide)
  · exact valid 0 (by decide) (by decide)


private theorem bgsMergeRequest_words (s : MachineState) (i : Fin 8) :
    MemWord (bgsMergeRequest.res.toState s) (0x2000 + 8 * i.val)
      (let a := s.getReg .x24 <<< 6
      ![bgsMergeHeader (s.getReg .x9) (s.getReg .x18) (s.getReg .x19) (s.getReg .x24), s.getReg .x8,
        s.getMem (a + 0x4000), s.getMem (a + 0x4008), s.getMem (a + 0x4020),
        s.getMem (a + 0x4028), s.getMem (a + 0x4010), s.getMem (a + 0x4030)] i) := by
  fin_cases i <;> rfl

private theorem bgsMergeRequest_hash (h : Hash) (s : MachineState) (tree : Word)
    (ri ow d p count : Nat) (left right : Node129)
    (hs : BgsMergeReady tree ri ow d p count s)
    (hr : ri < 8) (ho : ow < 64) (hd : d < 6) (hp : p < 32)
    (hm₀ : MemNode129 s (0x4000 + 32 * (2 * p)) left)
    (hm₁ : MemNode129 s (0x4000 + 32 * (2 * p + 1)) right) :
    let pre := bgsMergeRequest.res.toState s
    let query := reqBgsMerge ri ow d p tree left right
    Segment h pre (writeHash pre (h query)) ⟨1, 130, 1, 1⟩ := by
  dsimp only
  apply Segment.hash h (blocks_ecall bgsMergeRequest s (bgsMergeRequest_obligs hs.parent hp) rfl) (by rfl)
  · exact hashArgumentsValid_one (by rfl) (by rfl) (by rfl : _ = 0x2200#64)
      (by decide) (by decide)
  · apply hashInput_one (a := 0x2000) (by rfl) (by rfl) (by decide) (by decide)
    intro i
    have hu := bgsMergeRequest_words s i
    have hword (o : Nat) : (s.getReg .x24 <<< 6) + BitVec.ofNat 64 (0x4000 + o) =
        BitVec.ofNat 64 (0x4000 + 64 * p + o) := by
      simpa only [Nat.reducePow, Nat.mul_comm 64 p] using bgsMergeAddress s p 6 o hs.parent
    have he0 : s.getMem ((s.getReg .x24 <<< 6) + 0x4000) = left.1 := by
      change s.getMem ((s.getReg .x24 <<< 6) + BitVec.ofNat 64 (0x4000 + 0)) = _
      rw [hword 0, show 0x4000 + 64 * p + 0 = 0x4000 + 32 * (2 * p) by omega]
      exact hm₀.1
    have he1 : s.getMem ((s.getReg .x24 <<< 6) + 0x4008) = left.2.1 := by
      change s.getMem ((s.getReg .x24 <<< 6) + BitVec.ofNat 64 (0x4000 + 8)) = _
      rw [hword 8, show 0x4000 + 64 * p + 8 = 0x4000 + 32 * (2 * p) + 8 by omega]
      exact hm₀.2.1
    have he2 : s.getMem ((s.getReg .x24 <<< 6) + 0x4020) = right.1 := by
      change s.getMem ((s.getReg .x24 <<< 6) + BitVec.ofNat 64 (0x4000 + 32)) = _
      rw [hword 32, show 0x4000 + 64 * p + 32 = 0x4000 + 32 * (2 * p + 1) by omega]
      exact hm₁.1
    have he3 : s.getMem ((s.getReg .x24 <<< 6) + 0x4028) = right.2.1 := by
      change s.getMem ((s.getReg .x24 <<< 6) + BitVec.ofNat 64 (0x4000 + 40)) = _
      rw [hword 40, show 0x4000 + 64 * p + 40 = 0x4000 + 32 * (2 * p + 1) + 8 by omega]
      exact hm₁.2.1
    have he4 : s.getMem ((s.getReg .x24 <<< 6) + 0x4010) = topBit64 left.2.2 := by
      change s.getMem ((s.getReg .x24 <<< 6) + BitVec.ofNat 64 (0x4000 + 16)) = _
      rw [hword 16, show 0x4000 + 64 * p + 16 = 0x4000 + 32 * (2 * p) + 16 by omega]
      exact hm₀.2.2
    have he5 : s.getMem ((s.getReg .x24 <<< 6) + 0x4030) = topBit64 right.2.2 := by
      change s.getMem ((s.getReg .x24 <<< 6) + BitVec.ofNat 64 (0x4000 + 48)) = _
      rw [hword 48, show 0x4000 + 64 * p + 48 = 0x4000 + 32 * (2 * p + 1) + 16 by omega]
      exact hm₁.2.2
    dsimp only at hu
    rw [he0, he1, he2, he3, he4, he5, hs.roundReg, hs.ownerReg, hs.depthReg, hs.parent, hs.treeReg,
      bgsMergeHeader_eq _ _ _ _ hr ho hd hp] at hu
    exact hu

theorem bgsMergeStep (h : Hash) (tree : Word) (ri ow d p count : Nat) (s : MachineState)
    (hs : BgsMergeReady tree ri ow d p count s) (hentry : s.pc = 0x1824) (hr : ri < 8) (ho : ow < 64) (hd : d < 6)
    (hp : p < count) (hc : count ≤ 32) (left right : Node129)
    (hleft : MemNode129 s (0x4000 + 32 * (2 * p)) left)
    (hright : MemNode129 s (0x4000 + 32 * (2 * p + 1)) right) :
    let node := R2a.Requests.loNode129 (h (reqBgsMerge ri ow d p tree left right))
    ∃ t c, Segment h s t c ∧ c.Fits 53 185 1 1 ∧ t.pc = 0x1824 ∧ BgsMergeReady tree ri ow d (p + 1) count t ∧
      MemNode129 t (0x4000 + 32 * p) node ∧
      Frame s t (fun a => guardScratch a ∨ a = 0x4000 + 32 * p ∨
        a = 0x4000 + 32 * p + 8 ∨ a = 0x4000 + 32 * p + 16) := by
  let b := bgsMergeBranch.res.toState s
  have hb : b.pc = 0x1828 := (bgsMergeBranch_pc s p count hs.parent hs.countReg hp.le hc).trans (if_pos hp)
  have h₁ := Segment.ordinary h (signBlockSteps bgsMergeBranch (s := s)
    (signSlice_code (by decide) (by decide) (by decide)) (hentry ▸ SymState.init_toState s) trivial)
  have hsmall := hp.trans_le hc
  have hreg : BgsMergeReady tree ri ow d p count b :=
    ⟨hs.treeReg, hs.roundReg, hs.ownerReg, hs.depthReg, hs.parent, hs.countReg, hs.inputBase, hs.outputBase⟩
  have h₂ := Segment.ordinary h (hashBasesSteps bgsMergeRequest hb hs.inputBase hs.outputBase
    (bgsMergeRequest_obligs hs.parent hsmall))
  have h₃ := bgsMergeRequest_hash h b tree ri ow d p count left right hreg hr ho hd hsmall
    ⟨hleft.1, hleft.2.1, hleft.2.2⟩ ⟨hright.1, hright.2.1, hright.2.2⟩
  let pre := bgsMergeRequest.res.toState b
  let ans := h (reqBgsMerge ri ow d p tree left right)
  let post := writeHash pre ans
  let t := bgsMergeStore.res.toState post
  obtain ⟨hob, hnode, hframe⟩ := bgsMergeStore_frame post p hs.parent hsmall ans ⟨rfl, rfl⟩ rfl
  have h₄ := Segment.ordinary h (hashBasesSteps bgsMergeStore (s := post) (by rfl) (by rfl) (by rfl) hob)
  have hpre : Frame s pre guardScratch :=
    Frame.of_constant_writes b bgsMergeRequest.res guardScratch (by decide +kernel)
  have hpost : Frame pre post guardScratch := (hashOutputFrame pre ans rfl).weaken (fun _ hw => Or.inr hw)
  have hn : t.getReg .x24 = BitVec.ofNat 64 (p + 1) := by
    change s.getReg .x24 + 1 = _
    rw [hs.parent]
    exact word_addNat p 1
  refine ⟨t, _, ((h₁.trans h₂).trans h₃).trans h₄, by decide, rfl,
    ⟨hs.treeReg, hs.roundReg, hs.ownerReg, hs.depthReg, hn, hs.countReg, rfl, rfl⟩, hnode,
    ((hpre.trans hpost).weaken (fun _ hw => Or.inl hw)).trans (hframe.weaken (fun _ hw => Or.inr hw))⟩

private def BgsFoldRow (s : MachineState) (count pos : Nat) (children parents : Nat → Node129) : Prop :=
  ∀ i < 2 * count, MemNode129 s (0x4000 + 32 * i) (if i < pos then parents i else children i)

private theorem BgsFoldRow.next {s t : MachineState} {count pos : Nat} {children parents : Nat → Node129}
    (_hi : pos < count) (hc : count ≤ 32) (hrow : BgsFoldRow s count pos children parents)
    (hnode : MemNode129 t (0x4000 + 32 * pos) (parents pos))
    (hf : Frame s t (fun a => guardScratch a ∨ a = 0x4000 + 32 * pos ∨
      a = 0x4000 + 32 * pos + 8 ∨ a = 0x4000 + 32 * pos + 16)) :
    BgsFoldRow t count (pos + 1) children parents := by
  intro i hj
  by_cases he : i = pos
  · subst i
    simpa only [if_pos (Nat.lt_succ_self _)] using hnode
  · have hl : i < pos + 1 ↔ i < pos := by omega
    simp only [hl]
    have hb : 0x4000 + 32 * i + 16 < 0x4800 := by omega
    apply hf.node129 (hb.trans (by decide)) _ _ _ (hrow i hj)
    all_goals unfold guardScratch; omega

/-- Merge a row of 129-bit BGS children into the first half of the same workspace. -/
theorem bgsMergeRow (h : Hash) (tree : Word) (ri ow d count : Nat) (s : MachineState)
    (hs : BgsMergeReady tree ri ow d 0 count s) (hpc : s.pc = 0x1824)
    (hr : ri < 8) (ho : ow < 64) (hd : d < 6) (hc : count ≤ 32)
    (children : Nat → Node129) (hm : NodeRow129 s 0x4000 (2 * count) children) :
    let parents := fun i => R2a.Requests.loNode129 (h (reqBgsMerge ri ow d i tree (children (2 * i)) (children (2 * i + 1))))
    ∃ t c, Segment h s t c ∧ c.Fits (53 * count + 1) (185 * count + 1) count count ∧
      t.pc = 0x18cc ∧ t.getReg .x8 = tree ∧ t.getReg .x9 = BitVec.ofNat 64 ri ∧
      t.getReg .x18 = BitVec.ofNat 64 ow ∧ t.getReg .x19 = BitVec.ofNat 64 d ∧
      t.getReg .x10 = 0x2000 ∧ t.getReg .x12 = 0x2200 ∧
      NodeRow129 t 0x4000 count parents ∧
      Frame s t (fun a => guardScratch a ∨ (0x4000 ≤ a ∧ a < 0x4000 + 32 * count)) := by
  let parents := fun i => R2a.Requests.loNode129 (h (reqBgsMerge ri ow d i tree (children (2 * i)) (children (2 * i + 1))))
  let writes := fun a => guardScratch a ∨ (0x4000 ≤ a ∧ a < 0x4000 + 32 * count)
  let inv := fun p t => BgsMergeReady tree ri ow d p count t ∧ t.pc = 0x1824 ∧
    BgsFoldRow t count p children parents ∧ Frame s t writes
  have step (i : Nat) (t : MachineState) (hi : i < count) (ht : inv i t) :
      ∃ u c, Segment h t u c ∧ c.Fits 53 185 1 1 ∧ inv (i + 1) u := by
    have hl := ht.2.2.1 (2 * i) (by omega)
    have hr' := ht.2.2.1 (2 * i + 1) (by omega)
    rw [if_neg (by omega : ¬ 2 * i < i)] at hl
    rw [if_neg (by omega : ¬ 2 * i + 1 < i)] at hr'
    obtain ⟨u, c, hu, hcost, hpc', hready, hnode, hf⟩ :=
      bgsMergeStep h tree ri ow d i count t ht.1 ht.2.1 hr ho hd hi hc _ _ hl hr'
    refine ⟨u, c, hu, hcost, hready, hpc', ht.2.2.1.next hi hc hnode hf, ht.2.2.2.trans (hf.weaken ?_)⟩
    intro a ha
    rcases ha with ha | ha | ha | ha
    · exact Or.inl ha
    · exact Or.inr ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩
  have init : inv 0 s := ⟨hs, hpc, by intro i hi; simpa using hm i hi, Frame.refl _ _⟩
  obtain ⟨u, c, hu, hcost, hdone⟩ := countedLoop h inv 53 185 1 1 step s init
  let t := bgsMergeBranch.res.toState u
  have hpt : t.pc = 0x18cc :=
    (bgsMergeBranch_pc u count count hdone.1.parent hdone.1.countReg le_rfl hc).trans (if_neg (Nat.lt_irrefl _))
  have ht : Segment h u t ⟨1, 1, 0, 0⟩ := Segment.ordinary h (signBlockSteps bgsMergeBranch (s := u)
    (signSlice_code (by decide) (by decide) (by decide)) (hdone.2.1 ▸ SymState.init_toState u) trivial)
  refine ⟨t, _, hu.trans ht, ?_, hpt, hdone.1.treeReg, hdone.1.roundReg, hdone.1.ownerReg,
    hdone.1.depthReg, hdone.1.inputBase, hdone.1.outputBase, ?_, hdone.2.2.2⟩
  · simpa only [Nat.one_mul, Nat.add_zero] using hcost.add (by decide : (⟨1, 1, 0, 0⟩ : Cost).Fits 1 1 0 0)
  · intro j hj
    have hm := hdone.2.2.1 j (by omega)
    rw [if_pos hj] at hm
    exact ⟨hm.1, hm.2.1, hm.2.2⟩

shrincs_block bgsLeafBranch := symRunAux {} (signSlice 0x1494 4) 0x1494 4 SymState.init

structure BgsOwnerLeavesReady (tree : Word) (ri ow lf n : Nat) (s : MachineState) : Prop where
  pc : s.pc = 0x1494
  regs : BgsLeafRegs tree ri ow lf s
  leafCount : MemWord s 0x24b0 (BitVec.ofNat 64 n)

private theorem bgsLeafBranch_pc (s : MachineState) (leaf n : Nat)
    (hl : s.getReg .x19 = BitVec.ofNat 64 leaf) (hm : MemWord s 0x24b0 (BitVec.ofNat 64 n))
    (hbound : leaf ≤ n) (hn : n ≤ 64) :
    (bgsLeafBranch.res.toState s).pc = if leaf < n then 0x14a4 else 0x1670 := by
  change (if !BitVec.ult (s.getReg .x19) (s.getMem 0x24b0) then (0x1670 : Word) else 0x14a4) = _
  rw [hl, show s.getMem 0x24b0 = _ from hm]
  have hb : n < 2 ^ 64 := hn.trans_lt (by decide)
  simp only [BitVec.ult, word_toNat_of_lt _ (hbound.trans_lt hb), word_toNat_of_lt _ hb]
  split <;> simp_all

private def bgsLeafWrites (ow lf target idx dst a : Nat) : Prop :=
  guardScratch a ∨ (ow = target ∧ lf = idx ∧ guardWrites dst a) ∨
    a = 0x4000 + 32 * lf ∨ a = 0x4000 + 32 * lf + 8 ∨ a = 0x4000 + 32 * lf + 16

private theorem BgsLeafMeta.keep {s t : MachineState} {target idx limit e dst : Nat} {writes : Nat → Prop}
    (h : BgsLeafMeta target idx limit e dst s) (hf : Frame s t writes)
    (h₁ : ¬ writes 0x2458) (h₂ : ¬ writes 0x2460) (h₃ : ¬ writes 0x24c0)
    (h₄ : ¬ writes 0x2310) (h₅ : ¬ writes 0x2468) :
    BgsLeafMeta target idx limit e dst t :=
  ⟨(hf _ (by decide) h₁).trans h.targetOwner, (hf _ (by decide) h₂).trans h.targetLeaf,
    (hf _ (by decide) h₃).trans h.guardLimit, (hf _ (by decide) h₄).trans h.guardExp,
    (hf _ (by decide) h₅).trans h.signature⟩

/-- Execute one iteration of the BGS leaf loop, preserving its scratch bounds. -/
theorem bgsBuildLeaf (h : Hash) (s : MachineState) (tree : Word)
    (ri ow lf n target idx limit exponent dst : Nat) (seed : Node) (child : Node129)
    (hs : BgsOwnerLeavesReady tree ri ow lf n s)
    (hm : BgsLeafMeta target idx limit exponent dst s) (hk : MemNode s 0 seed)
    (hchild : MemNode129 s (0x3000 + 32 * lf) child)
    (hr : ri < 8) (ho : ow < 64) (hlt : lf < n) (hn : n ≤ 64)
    (hto : target < 64) (htl : idx < 64) (he : exponent ≤ limit) (hlim : limit < 14)
    (ha : dst % 8 = 0) (hd : dst + 16 ≤ 0x1000) :
    let start := R2a.Spec.bgsSkLeafF h seed tree ri ow lf
    let node := R2a.Spec.bgsGuardChainF h ri ow lf tree start 0
    ∃ t c, Segment h s t c ∧ c.Fits (122 + 56 * limit) (389 + 191 * limit) (limit + 2) (limit + 2) ∧
      BgsOwnerLeavesReady tree ri ow (lf + 1) n t ∧
      MemNode129 t (0x4000 + 32 * lf) (R2a.Requests.loNode129 (h (reqBgsLeaf ri ow lf tree (node limit) child))) ∧
      (ow = target ∧ lf = idx → GuardSaved t dst (s.getMem 0x2408) ri (node (limit - exponent))) ∧
      Frame s t (bgsLeafWrites ow lf target idx dst) := by
  let b := bgsLeafBranch.res.toState s
  have hp := (bgsLeafBranch_pc s lf n hs.regs.leafReg hs.leafCount hlt.le hn).trans (if_pos hlt)
  have hb : Segment h s b ⟨4, 4, 0, 0⟩ :=
    Segment.ordinary h (signBlockSteps bgsLeafBranch (s := s)
      (signSlice_code (by decide) (by decide) (by decide)) (hs.pc ▸ SymState.init_toState s) trivial)
  let q := reqPrfBgs ri ow lf tree seed
  let ans := h q
  let u := writeHash (bgsPrfRequest.res.toState b) ans
  have hlf := hlt.trans_le hn
  obtain ⟨hu, hpu, huRegs, huLo, huTop, huFrame⟩ :=
    bgsPrf_steps h b tree ri ow lf seed hp
      ⟨hs.regs.treeReg, hs.regs.roundReg, hs.regs.ownerReg, hs.regs.leafReg, hs.regs.inputBase, hs.regs.outputBase⟩
      hr ho hlf ⟨hk.1, hk.2⟩
  have hmeta : BgsLeafMeta target idx limit exponent dst u :=
    BgsLeafMeta.keep (show BgsLeafMeta target idx limit exponent dst b from
      ⟨hm.targetOwner, hm.targetLeaf, hm.guardLimit, hm.guardExp, hm.signature⟩)
      huFrame (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨v, cv, huv, hcv, hpv, hvReady, hvCtrl, hvMem⟩ :=
    bgsGuardInit_steps h u tree ri ow lf target idx limit exponent dst ans hpu huRegs hmeta huLo huTop
      ho hlf hto htl he
  let selected := decide (ow = target ∧ lf = idx)
  let node := R2a.Spec.bgsGuardChainF h ri ow lf tree (R2a.Spec.bgsSkLeafF h seed tree ri ow lf) 0
  obtain ⟨w, cw, hvw, hcw, hpw, hwReady, hwCtrl, hcap, hwFrame⟩ :=
    bgsGuardLoop h v tree ri ow lf (limit - exponent) limit dst selected _ hpv hvReady hvCtrl
      hr ho hlf (Nat.sub_le _ _) hlim ha hd
  have hf₁ : Frame s v guardScratch := fun a ha hn =>
    (congrFun hvMem (BitVec.ofNat 64 a)).trans (huFrame a ha hn)
  have hf₂ : Frame v w (bgsLeafWrites ow lf target idx dst) :=
    hwFrame.weaken (fun a h => by
      rcases h with h | h
      · exact Or.inl h
      · have hb : decide (ow = target ∧ lf = idx) = true := h.1
        exact Or.inr (Or.inl ⟨(of_decide_eq_true hb).1, (of_decide_eq_true hb).2, h.2⟩))
  have hf₀ : Frame s w (bgsLeafWrites ow lf target idx dst) :=
    (hf₁.weaken (fun _ hw => Or.inl hw)).trans hf₂
  have hbound : 0x3000 + 32 * lf + 16 < 0x3800 := by omega
  have hnode := hf₀.node129 (hbound.trans (by decide))
    (by unfold bgsLeafWrites guardScratch guardWrites; omega)
    (by unfold bgsLeafWrites guardScratch guardWrites; omega)
    (by unfold bgsLeafWrites guardScratch guardWrites; omega) hchild
  obtain ⟨t, ct, hwt, hct, hpt, htRegs, htNode, htFrame⟩ :=
    bgsLeaf_steps h w tree ri ow lf limit (node limit) child hpw hwReady hr ho hlf hnode
  have hframe := hf₀.trans (htFrame.weaken (fun _ h => h.elim Or.inl (fun h => Or.inr (Or.inr h))))
  refine ⟨t, _, (((hb.trans hu).trans huv).trans hvw).trans hwt, ?_,
    ⟨hpt, htRegs, (hframe 0x24b0 (by decide) (by unfold bgsLeafWrites guardScratch guardWrites; omega)).trans hs.leafCount⟩,
    htNode, ?_, hframe⟩
  · have hbC : (⟨4, 4, 0, 0⟩ : Cost).Fits 4 4 0 0 := by decide
    have huC : (⟨21, 150, 1, 1⟩ : Cost).Fits 21 150 1 1 := by decide
    obtain ⟨h₀, h₁, h₂, h₃⟩ := ((((hbC.add huC).add hcv).add hcw).add hct)
    exact ⟨by dsimp only [Cost.add] at *; omega, by dsimp only [Cost.add] at *; omega,
      by dsimp only [Cost.add] at *; omega, by dsimp only [Cost.add] at *; omega⟩
  · intro hsel
    have hh := hcap (decide_eq_true hsel)
    have hacc : v.getMem 0x2408 = s.getMem 0x2408 := hf₁ _ (by decide) (by decide)
    rw [hacc] at hh
    have hb : dst + 8 < 0x1000 := by omega
    exact ⟨htFrame.node (hb.trans (by decide))
      (by unfold guardScratch; omega) (by unfold guardScratch; omega) hh.node,
      (htFrame 0x2408 (by decide) (by unfold guardScratch; omega)).trans hh.top⟩

private def bgsLeavesWrites (ow target dst a : Nat) : Prop :=
  guardScratch a ∨ (ow = target ∧ guardWrites dst a) ∨ 0x4000 ≤ a ∧ a < 0x4800

/-- Build all raw leaf nodes of the owner tree, at the appropriate round depth. -/
theorem bgsOwnerLeaves (h : Hash) (s : MachineState) (tree : Word)
    (ri ow target idx exponent dst : Nat) (seed : Node) (children : Nat → Node129)
    (hs : BgsOwnerLeavesReady tree ri ow 0 (2 ^ R2a.Spec.bgsDepth ri) s)
    (hm : BgsLeafMeta target idx (R2a.Spec.bgsCAt ri (R2a.Spec.bgsDepth ri)) exponent dst s)
    (hk : MemNode s 0 seed) (hc : NodeRow129 s 0x3000 (2 ^ R2a.Spec.bgsDepth ri) children)
    (hr : ri < 8) (ho : ow < 64) (hto : target < 64) (htl : idx < 2 ^ R2a.Spec.bgsDepth ri)
    (he : exponent ≤ R2a.Spec.bgsCAt ri (R2a.Spec.bgsDepth ri)) (ha : dst % 8 = 0) (hmin : 16 ≤ dst)
    (hbound : dst + 16 ≤ 0x1000) :
    let n := 2 ^ R2a.Spec.bgsDepth ri
    let limit := R2a.Spec.bgsCAt ri (R2a.Spec.bgsDepth ri)
    let guard := R2a.Spec.bgsGuardChainF h ri ow idx tree (R2a.Spec.bgsSkLeafF h seed tree ri ow idx) 0 (limit - exponent)
    ∃ t c, Segment h s t c ∧ c.Fits ((122 + 56 * limit) * n + 4)
      ((389 + 191 * limit) * n + 4) ((limit + 2) * n) ((limit + 2) * n) ∧
      t.pc = 0x1670 ∧ BgsLeafRegs tree ri ow n t ∧
      NodeRow129 t 0x4000 n (R2a.Spec.bgsOwnerNodeF h seed tree ri ow children (R2a.Spec.bgsDepth ri)) ∧
      (ow = target → GuardSaved t dst (s.getMem 0x2408) ri guard) ∧ Frame s t (bgsLeavesWrites ow target dst) := by
  let n := 2 ^ R2a.Spec.bgsDepth ri
  let limit := R2a.Spec.bgsCAt ri (R2a.Spec.bgsDepth ri)
  let guard := R2a.Spec.bgsGuardChainF h ri ow idx tree (R2a.Spec.bgsSkLeafF h seed tree ri ow idx) 0 (limit - exponent)
  let nodes := R2a.Spec.bgsOwnerNodeF h seed tree ri ow children (R2a.Spec.bgsDepth ri)
  let inv := fun i t =>
    BgsOwnerLeavesReady tree ri ow i n t ∧ NodeRow129 t 0x4000 i nodes ∧
    (ow = target → idx < i → GuardSaved t dst (s.getMem 0x2408) ri guard) ∧
    (i ≤ idx → t.getMem 0x2408 = s.getMem 0x2408) ∧ Frame s t (bgsLeavesWrites ow target dst)
  have hnum : n ≤ 64 := by unfold n R2a.Spec.bgsDepth; split <;> decide
  have hlim : limit < 14 := by
    by_cases h : ri = 7
    · subst ri; decide
    · simp [limit, R2a.Spec.bgsDepth, R2a.Spec.bgsCAt, h, bgsC6]
  have advance (i : Nat) (t : MachineState) (hi : i < n) (ht : inv i t) :
      ∃ u c, Segment h t u c ∧ c.Fits (122 + 56 * limit) (389 + 191 * limit) (limit + 2) (limit + 2) ∧ inv (i + 1) u := by
    have hmeta := hm.keep ht.2.2.2.2
      (by unfold bgsLeavesWrites guardScratch guardWrites; omega)
      (by unfold bgsLeavesWrites guardScratch guardWrites; omega)
      (by unfold bgsLeavesWrites guardScratch guardWrites; omega)
      (by unfold bgsLeavesWrites guardScratch guardWrites; omega)
      (by unfold bgsLeavesWrites guardScratch guardWrites; omega)
    have hseed := ht.2.2.2.2.node (by decide) (by unfold bgsLeavesWrites guardScratch guardWrites; omega)
      (by unfold bgsLeavesWrites guardScratch guardWrites; omega) hk
    have ub : 0x3000 + 32 * i + 16 < 0x3800 := by omega
    have hch := ht.2.2.2.2.node129 (ub.trans (by decide))
      (by unfold bgsLeavesWrites guardScratch guardWrites; omega)
      (by unfold bgsLeavesWrites guardScratch guardWrites; omega)
      (by unfold bgsLeavesWrites guardScratch guardWrites; omega) (hc i hi)
    obtain ⟨u, c, hu, hcost, hready, hnode, hsave, hf⟩ :=
      bgsBuildLeaf h t tree ri ow i n target idx limit exponent dst seed (children i)
        ht.1 hmeta hseed hch hr ho hi hnum hto (htl.trans_le hnum) he hlim ha hbound
    refine ⟨u, c, hu, hcost, hready, ?_, ?_, ?_, ht.2.2.2.2.trans (hf.weaken ?_)⟩
    · intro j hj
      by_cases hj' : j = i
      · subst j
        change MemNode129 u _ (R2a.Spec.bgsOwnerNodeF h seed tree ri ow children (R2a.Spec.bgsDepth ri) i)
        rw [R2a.Spec.bgsOwnerNodeF, dif_pos rfl]
        exact hnode
      · have hb : 0x4000 + 32 * j + 16 < 0x4800 := by omega
        exact hf.node129 (hb.trans (by decide))
          (by unfold bgsLeafWrites guardScratch guardWrites; omega)
          (by unfold bgsLeafWrites guardScratch guardWrites; omega)
          (by unfold bgsLeafWrites guardScratch guardWrites; omega) (ht.2.1 j (by omega))
    · intro hown hix
      by_cases he' : i = idx
      · subst i
        have hcap := hsave ⟨hown, rfl⟩
        have hword : t.getMem 0x2408 = s.getMem 0x2408 := ht.2.2.2.1 le_rfl
        rwa [hword] at hcap
      · have hcap := ht.2.2.1 hown (by omega)
        have hb : dst + 8 < 0x1000 := by omega
        exact ⟨hf.node (hb.trans (by decide))
          (by unfold bgsLeafWrites guardScratch guardWrites; omega)
          (by unfold bgsLeafWrites guardScratch guardWrites; omega) hcap.node,
          (hf 0x2408 (by decide) (by unfold bgsLeafWrites guardScratch guardWrites; omega)).trans hcap.top⟩
    · intro hix
      exact (hf 0x2408 (by decide) (by unfold bgsLeafWrites guardScratch guardWrites; omega)).trans
        (ht.2.2.2.1 (by omega))
    · intro a ha'
      unfold bgsLeafWrites bgsLeavesWrites guardWrites at *
      omega
  have init : inv 0 s := ⟨hs, fun i h => (Nat.not_lt_zero i h).elim,
    fun _ h => (Nat.not_lt_zero _ h).elim, fun _ => rfl, Frame.refl _ _⟩
  obtain ⟨u, c, hu, hcost, hdone⟩ := countedLoop h inv _ _ _ _ advance s init
  let t := bgsLeafBranch.res.toState u
  have ht : Segment h u t ⟨4, 4, 0, 0⟩ :=
    Segment.ordinary h (signBlockSteps bgsLeafBranch (s := u)
      (signSlice_code (by decide) (by decide) (by decide)) (hdone.1.pc ▸ SymState.init_toState u) trivial)
  refine ⟨t, _, hu.trans ht, ?_,
    (bgsLeafBranch_pc u n n hdone.1.regs.leafReg hdone.1.leafCount le_rfl hnum).trans (if_neg (Nat.lt_irrefl _)),
    ⟨hdone.1.regs.treeReg, hdone.1.regs.roundReg, hdone.1.regs.ownerReg, hdone.1.regs.leafReg,
      hdone.1.regs.inputBase, hdone.1.regs.outputBase⟩,
    fun i hi => ⟨(hdone.2.1 i hi).1, (hdone.2.1 i hi).2.1, (hdone.2.1 i hi).2.2⟩,
    ?_, hdone.2.2.2.2⟩
  · simpa only [Nat.add_zero] using hcost.add (by decide : (⟨4, 4, 0, 0⟩ : Cost).Fits 4 4 0 0)
  · intro he'
    have h := hdone.2.2.1 he' htl
    exact ⟨⟨h.node.1, h.node.2⟩, h.top⟩

shrincs_block bgsEdgeAtCapture := symRunAux {} (signSlice 0x171c 1) 0x171c 1 SymState.init
shrincs_block bgsEdgeSibling := symRunAux {} (signSlice 0x1720 1) 0x1720 1 SymState.init
shrincs_block bgsEdgeOwner := symRunAux {} (signSlice 0x1724 4) 0x1724 4 SymState.init
shrincs_block bgsEdgeSave := pathRun {noAlias := true} Images.signImage 0x1788 22 0x1734 SymState.init
shrincs_block bgsEdgeDone := symRunAux {} (signSlice 0x1788 1) 0x1788 1 SymState.init

structure BgsEdgeControl (ri lim count sib capture target sig : Nat) (s : MachineState) : Prop where
  limitReg : s.getReg .x20 = BitVec.ofNat 64 lim
  countReg : s.getReg .x21 = BitVec.ofNat 64 count
  sibling : s.getReg .x22 = BitVec.ofNat 64 sib
  captureReg : s.getReg .x23 = BitVec.ofNat 64 capture
  targetMem : MemWord s 0x2458 (BitVec.ofNat 64 target)
  sigMem : MemWord s 0x2468 (BitVec.ofNat 64 sig)
  maxDepth : MemWord s 0x24b8 (BitVec.ofNat 64 (R2a.Spec.bgsDepth ri - 1))

def bgsEdgeDst (sig ri depth : Nat) : Nat := sig + 16 * (R2a.Spec.bgsDepth ri - depth)

def edgeTop (acc : Word) (ri d : Nat) (cur : Node129) : Word :=
  acc ||| (topBit64 cur.2.2 <<< (7 * ri + (R2a.Spec.bgsDepth ri - d)))

structure EdgeSaved (s : MachineState) (dst : Nat) (acc : Word) (ri d : Nat) (cur : Node129) : Prop where
  node : MemNode s dst (node129To128 cur)
  top : MemWord s 0x2408 (edgeTop acc ri d cur)

private theorem edgeSave_mem (s : MachineState) (tree : Word) (ri ow d i step sig : Nat) (node : Node129)
    (hs : BgsEdgeReady tree ri ow d i step node s)
    (hptr : MemWord s 0x2468 (BitVec.ofNat 64 sig))
    (hdepth : MemWord s 0x24b8 (BitVec.ofNat 64 (R2a.Spec.bgsDepth ri - 1)))
    (hd : d < R2a.Spec.bgsDepth ri) (hr : ri < 8)
    (ha : sig % 8 = 0) (hb : sig + 16 * (R2a.Spec.bgsDepth ri - d) + 16 ≤ 0x1000) :
    let dst := sig + 16 * (R2a.Spec.bgsDepth ri - d)
    let t := bgsEdgeSave.res.toState s
    bgsEdgeSave.res.obligs s ∧ EdgeSaved t dst (s.getMem 0x2408) ri d node ∧
      Frame s t (guardWrites dst) := by
  let k := R2a.Spec.bgsDepth ri - d
  let dst := sig + 16 * k
  let t := bgsEdgeSave.res.toState s
  have hD : R2a.Spec.bgsDepth ri ≤ 6 := by unfold R2a.Spec.bgsDepth; split <;> decide
  have hD' : 0 < R2a.Spec.bgsDepth ri := by omega
  have hsub : s.getMem 0x24b8#64 + 1#64 - s.getReg .x19 = BitVec.ofNat 64 k := by
    rw [show s.getMem 0x24b8#64 = _ from hdepth, hs.depthReg, word_addNat,
      Nat.sub_add_cancel hD']
    apply sub_eq_iff_eq_add.mpr
    rw [word_addNat, Nat.sub_add_cancel hd.le]
  let ptr := s.getMem 0x2468#64 + ((s.getMem 0x24b8#64 + 1#64 - s.getReg .x19) <<< 4)
  have hadd : ptr = BitVec.ofNat 64 dst := by
    unfold ptr
    rw [show s.getMem 0x2468#64 = _ from hptr, hsub, word_shiftNat, word_addNat]
    congr 1
    unfold dst
    omega
  have hd0 : ptr + 0#64 = BitVec.ofNat 64 dst := (add_zero _).trans hadd
  have hd1 : ptr + 8#64 = BitVec.ofNat 64 (dst + 8) := hadd ▸ word_addNat dst 8
  have h0 : dst < 2 ^ 64 := (show dst < 0x1000 by dsimp [dst, k]; omega).trans (by decide)
  have h1 : dst + 8 < 2 ^ 64 := (show dst + 8 < 0x1000 by dsimp [dst, k]; omega).trans (by decide)
  have hne (off : Nat) (ho : off ≤ 8) : 0x2408#64 ≠ BitVec.ofNat 64 (dst + off) := by
    have hsmall : dst + off < 0x1000 := by dsimp [dst, k]; omega
    exact word_neNat (a := 0x2408) (by decide) (hsmall.trans (by decide))
      (Nat.ne_of_gt (hsmall.trans (by decide)))
  have hshift : ((s.getReg .x9 * 7#64 + (s.getMem 0x24b8#64 + 1#64 - s.getReg .x19)).toNat % 64) =
      7 * ri + k := by
    have hb' : 7 * ri + k < 64 := by dsimp [k]; omega
    rw [hs.roundReg, hsub, mul_comm, show (7#64 : Word) * BitVec.ofNat 64 ri = BitVec.ofNat 64 (7 * ri) from
      (BitVec.ofNat_mul _ _).symm, word_addNat, word_toNat_of_lt _ (hb'.trans (by decide)), Nat.mod_eq_of_lt hb']
  have hw (a : Word) : t.getMem a =
      if a = 0x2408#64 then edgeTop (s.getMem 0x2408) ri d node
      else if a = BitVec.ofNat 64 (dst + 8) then node.2.1
      else if a = BitVec.ofNat 64 dst then node.1 else s.getMem a := by
    change (if a = 0x2408#64 then
      s.getMem 0x2408 ||| (s.getReg .x13 <<< ((s.getReg .x9 * 7#64 + (s.getMem 0x24b8#64 + 1#64 - s.getReg .x19)).toNat % 64))
      else if a = ptr + 8#64 then s.getReg .x26
      else if a = ptr + 0#64 then s.getReg .x25 else s.getMem a) = _
    rw [hd1, hd0, hs.currentLo, hs.currentHi, hs.currentTop, hshift]
    rfl
  have hob : bgsEdgeSave.res.obligs s := by
    change 0x2408#64 ≠ ptr + 0#64 ∧ 0x2408#64 ≠ ptr + 8#64 ∧
      accessValid (ptr + 8#64) 8 = true ∧ accessValid (ptr + 0#64) 8 = true
    rw [hd1, hd0]
    have hn0 : 0x2408#64 ≠ BitVec.ofNat 64 dst := hne 0 (by decide)
    have hda : dst % 8 = 0 := by dsimp [dst]; omega
    exact ⟨hn0, hne 8 (by decide), word_access (by change dst + 8 + 8 ≤ 16777216; dsimp [dst, k]; omega) (by omega),
      word_access (by change dst + 8 ≤ 16777216; dsimp [dst, k]; omega) hda⟩
  refine ⟨hob, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · change t.getMem (BitVec.ofNat 64 dst) = node.1
    have hn0 : BitVec.ofNat 64 dst ≠ 0x2408#64 := (hne 0 (by decide)).symm
    rw [hw, if_neg hn0, if_neg (word_neNat h0 h1 (by omega)), if_pos rfl]
  · change t.getMem (BitVec.ofNat 64 (dst + 8)) = node.2.1
    rw [hw, if_neg (hne 8 (by decide)).symm, if_pos rfl]
  · change t.getMem 0x2408#64 = _
    rw [hw, if_pos rfl]
  · intro j hj hnot
    rw [hw, if_neg (word_neNat hj (by decide) (fun e => hnot (Or.inr (Or.inr e)))),
      if_neg (word_neNat hj h1 (fun e => hnot (Or.inr (Or.inl e)))),
      if_neg (word_neNat hj h0 (fun e => hnot (Or.inl e)))]

private theorem branch_neNat (a b : Word) (i j : Nat) (x y : Word)
    (ha : a = BitVec.ofNat 64 i) (hb : b = BitVec.ofNat 64 j)
    (hi : i < 2 ^ 64) (hj : j < 2 ^ 64) :
    (if a != b then x else y) = if i = j then y else x := by
  rw [ha, hb]
  by_cases he : i = j
  · simp [he]
  · simp [he, word_neNat hi hj he]

private def edgeSelected (ow i step target sib capture : Nat) : Prop :=
  step = capture ∧ i = sib ∧ ow = target

private def edgeCaptureWrites (ow i step target sib capture dst a : Nat) : Prop :=
  edgeSelected ow i step target sib capture ∧ guardWrites dst a

set_option maxRecDepth 8192 in
/-- Capture the selected sibling at its required chain step and test the edge limit. -/
theorem bgsEdgeCapture_steps (h : Hash) (s : MachineState) (tree : Word) (ri ow d i step : Nat)
    (lim count sib capture target sig : Nat) (node : Node129)
    (hp : s.pc = 0x171c) (hs : BgsEdgeReady tree ri ow d i step node s)
    (hc : BgsEdgeControl ri lim count sib capture target sig s)
    (hlim : lim ≤ 10) (hstep : step ≤ lim) (hcap : capture ≤ lim)
    (hr : ri < 8) (hi : i < 64) (hsib : sib < 64) (ho : ow < 64) (htarget : target < 64) (hd : d < R2a.Spec.bgsDepth ri)
    (ha : sig % 8 = 0) (hb : bgsEdgeDst sig ri d + 16 ≤ 0x1000) :
    ∃ t c, Segment h s t c ∧ c.Fits 29 32 0 0 ∧
      t.pc = (if step < lim then 0x178c else 0x17fc) ∧
      BgsEdgeReady tree ri ow d i step node t ∧ BgsEdgeControl ri lim count sib capture target sig t ∧
      (edgeSelected ow i step target sib capture → EdgeSaved t (bgsEdgeDst sig ri d) (s.getMem 0x2408) ri d node) ∧
      Frame s t (edgeCaptureWrites ow i step target sib capture (bgsEdgeDst sig ri d)) := by
  have hsmall : 64 < 2 ^ 64 := by decide
  have hdst : sig + 16 * (R2a.Spec.bgsDepth ri - d) + 16 ≤ 0x1000 := hb
  let written := edgeCaptureWrites ow i step target sib capture (bgsEdgeDst sig ri d)
  let a := bgsEdgeAtCapture.res.toState s
  have hsa := Segment.ordinary h (signBlockSteps bgsEdgeAtCapture (s := s)
    (signSlice_code (by decide) (by decide) (by decide)) (hp ▸ SymState.init_toState s) trivial)
  have hpa : a.pc = if step = capture then 0x1720 else 0x1788 :=
    branch_neNat _ _ _ _ _ _ hs.stepReg hc.captureReg (by omega) (by omega)
  have finish (u : MachineState) (c : Cost) (hseg : Segment h s u c) (hcost : c.Fits 28 31 0 0)
      (hpu : u.pc = 0x1788) (hru : BgsEdgeReady tree ri ow d i step node u)
      (hcu : BgsEdgeControl ri lim count sib capture target sig u)
      (hmem : edgeSelected ow i step target sib capture → EdgeSaved u (bgsEdgeDst sig ri d) (s.getMem 0x2408) ri d node)
      (hf : Frame s u written) :
      ∃ t c, Segment h s t c ∧ c.Fits 29 32 0 0 ∧ t.pc = (if step < lim then 0x178c else 0x17fc) ∧
        BgsEdgeReady tree ri ow d i step node t ∧ BgsEdgeControl ri lim count sib capture target sig t ∧
        (edgeSelected ow i step target sib capture → EdgeSaved t (bgsEdgeDst sig ri d) (s.getMem 0x2408) ri d node) ∧ Frame s t written := by
    let t := bgsEdgeDone.res.toState u
    have hut : Segment h u t ⟨1, 1, 0, 0⟩ := Segment.ordinary h
      (signBlockSteps bgsEdgeDone (s := u) (signSlice_code (by decide) (by decide) (by decide))
        (hpu ▸ SymState.init_toState u) trivial)
    have hpt : t.pc = if step < lim then 0x178c else 0x17fc := by
      change (if !BitVec.ult (u.getReg .x27) (u.getReg .x20) then (0x17fc : Word) else 0x178c) = _
      rw [hru.stepReg, hcu.limitReg]
      have hlim64 : lim < 2 ^ 64 := hlim.trans_lt (by decide)
      simp only [BitVec.ult, word_toNat_of_lt step (hstep.trans_lt hlim64), word_toNat_of_lt lim hlim64]
      split <;> simp_all
    refine ⟨t, _, hseg.trans hut, hcost.add (by decide : (⟨1, 1, 0, 0⟩ : Cost).Fits 1 1 0 0), hpt,
      ⟨hru.treeReg, hru.roundReg, hru.ownerReg, hru.depthReg, hru.indexReg, hru.stepReg, hru.currentLo,
        hru.currentHi, hru.currentTop, hru.inputBase, hru.outputBase⟩,
      ⟨hcu.limitReg, hcu.countReg, hcu.sibling, hcu.captureReg, hcu.targetMem, hcu.sigMem, hcu.maxDepth⟩, ?_, hf⟩
    intro he
    exact ⟨⟨(hmem he).node.1, (hmem he).node.2⟩, (hmem he).top⟩
  by_cases hst : step = capture
  · let b := bgsEdgeSibling.res.toState a
    have hab := Segment.ordinary h (signBlockSteps bgsEdgeSibling (s := a)
      (signSlice_code (by decide) (by decide) (by decide))
      ((hpa.trans (if_pos hst)) ▸ SymState.init_toState a) trivial)
    have hpb : b.pc = if i = sib then 0x1724 else 0x1788 :=
      branch_neNat _ _ _ _ _ _ hs.indexReg hc.sibling (hi.trans hsmall) (hsib.trans hsmall)
    by_cases hidx : i = sib
    · let u := bgsEdgeOwner.res.toState b
      have hbu := Segment.ordinary h (signBlockSteps bgsEdgeOwner (s := b)
        (signSlice_code (by decide) (by decide) (by decide))
        ((hpb.trans (if_pos hidx)) ▸ SymState.init_toState b) trivial)
      have hpu : u.pc = if ow = target then 0x1734 else 0x1788 :=
        branch_neNat _ _ _ _ _ _ hs.ownerReg hc.targetMem (ho.trans hsmall) (htarget.trans hsmall)
      by_cases how : ow = target
      · let v := bgsEdgeSave.res.toState u
        obtain ⟨hob, hm, hf⟩ := edgeSave_mem u tree ri ow d i step sig node
          ⟨hs.treeReg, hs.roundReg, hs.ownerReg, hs.depthReg, hs.indexReg, hs.stepReg, hs.currentLo,
            hs.currentHi, hs.currentTop, hs.inputBase, hs.outputBase⟩ hc.sigMem hc.maxDepth hd hr ha hb
        have huv := Segment.ordinary h (blockSteps bgsEdgeSave (hpu.trans (if_pos how)) hob)
        have hmem0 : MemWord v 0x2458 (BitVec.ofNat 64 target) :=
          (hf 0x2458 (by decide) (by unfold guardWrites; omega)).trans hc.targetMem
        have hmem1 : MemWord v 0x2468 (BitVec.ofNat 64 sig) :=
          (hf 0x2468 (by decide) (by unfold guardWrites; omega)).trans hc.sigMem
        refine finish v _ (((hsa.trans hab).trans hbu).trans huv) (by decide) rfl
          ⟨hs.treeReg, hs.roundReg, hs.ownerReg, hs.depthReg, hs.indexReg, hs.stepReg, hs.currentLo,
            hs.currentHi, hs.currentTop, hs.inputBase, hs.outputBase⟩
          ⟨hc.limitReg, hc.countReg, hc.sibling, hc.captureReg, hmem0, hmem1,
            (hf 0x24b8 (by decide) (by unfold guardWrites; omega)).trans hc.maxDepth⟩
          (fun _ => ⟨hm.node, hm.top⟩) ?_
        exact hf.weaken (fun j hw => ⟨⟨hst, hidx, how⟩, hw⟩)
      · exact finish u _ ((hsa.trans hab).trans hbu) (by decide) (hpu.trans (if_neg how))
          ⟨hs.treeReg, hs.roundReg, hs.ownerReg, hs.depthReg, hs.indexReg, hs.stepReg, hs.currentLo,
            hs.currentHi, hs.currentTop, hs.inputBase, hs.outputBase⟩
          ⟨hc.limitReg, hc.countReg, hc.sibling, hc.captureReg, hc.targetMem, hc.sigMem, hc.maxDepth⟩
          (fun he => False.elim (how he.2.2)) (Frame.refl _ _)
    · exact finish b _ (hsa.trans hab) (by decide) (hpb.trans (if_neg hidx))
        ⟨hs.treeReg, hs.roundReg, hs.ownerReg, hs.depthReg, hs.indexReg, hs.stepReg, hs.currentLo,
          hs.currentHi, hs.currentTop, hs.inputBase, hs.outputBase⟩
        ⟨hc.limitReg, hc.countReg, hc.sibling, hc.captureReg, hc.targetMem, hc.sigMem, hc.maxDepth⟩
        (fun he => False.elim (hidx he.2.1)) (Frame.refl _ _)
  · exact finish a _ hsa (by decide) (hpa.trans (if_neg hst))
      ⟨hs.treeReg, hs.roundReg, hs.ownerReg, hs.depthReg, hs.indexReg, hs.stepReg, hs.currentLo,
        hs.currentHi, hs.currentTop, hs.inputBase, hs.outputBase⟩
      ⟨hc.limitReg, hc.countReg, hc.sibling, hc.captureReg, hc.targetMem, hc.sigMem, hc.maxDepth⟩
      (fun he => False.elim (hst he.1)) (Frame.refl _ _)

/-- Run one BGS edge chain and retain its selected value. -/
theorem bgsEdgeLoop (h : Hash) (s : MachineState) (tree : Word) (ri ow d i : Nat)
    (lim count sib capture target sig : Nat) (start : Node129)
    (hp : s.pc = 0x171c) (hs : BgsEdgeReady tree ri ow d i 0 start s)
    (hc : BgsEdgeControl ri lim count sib capture target sig s)
    (hlim : lim ≤ 10) (hcap : capture ≤ lim) (hr : ri < 8)
    (hi : i < 64) (hsib : sib < 64) (ho : ow < 64) (htarget : target < 64)
    (hd : d < R2a.Spec.bgsDepth ri) (ha : sig % 8 = 0) (hb : bgsEdgeDst sig ri d + 16 ≤ 0x1000) :
    let node := R2a.Spec.bgsEdgeChainF h ri ow d i tree start 0
    ∃ t c, Segment h s t c ∧ c.Fits (68 * lim + 29) (203 * lim + 32) lim lim ∧ t.pc = 0x17fc ∧
      BgsEdgeReady tree ri ow d i lim (node lim) t ∧ BgsEdgeControl ri lim count sib capture target sig t ∧
      (ow = target → i = sib → EdgeSaved t (bgsEdgeDst sig ri d) (s.getMem 0x2408) ri d (node capture)) ∧
      Frame s t (fun a => bgsPrfScratch a ∨ ow = target ∧ i = sib ∧ guardWrites (bgsEdgeDst sig ri d) a) := by
  let node := R2a.Spec.bgsEdgeChainF h ri ow d i tree start 0
  let dst := bgsEdgeDst sig ri d
  let writes := fun a => bgsPrfScratch a ∨ ow = target ∧ i = sib ∧ guardWrites dst a
  let inv := fun step t => t.pc = 0x171c ∧ BgsEdgeReady tree ri ow d i step (node step) t ∧
    BgsEdgeControl ri lim count sib capture target sig t ∧
    (ow = target → i = sib → capture < step → EdgeSaved t dst (s.getMem 0x2408) ri d (node capture)) ∧
    (step ≤ capture → MemWord t 0x2408 (s.getMem 0x2408)) ∧ Frame s t writes
  have hdst : dst + 8 < 2 ^ 64 := (show dst + 8 < 0x1000 by omega).trans (by decide)
  have hdepth : R2a.Spec.bgsDepth ri ≤ 6 := by unfold R2a.Spec.bgsDepth; split <;> decide
  have widen {t u : MachineState} {j : Nat}
      (hf : Frame t u (edgeCaptureWrites ow i j target sib capture dst)) : Frame t u writes :=
    hf.weaken (fun _ hw => Or.inr ⟨hw.1.2.2, hw.1.2.1, hw.2⟩)
  have carry (j : Nat) (t u : MachineState) (ht : inv j t)
      (hm : edgeSelected ow i j target sib capture → EdgeSaved u dst (t.getMem 0x2408) ri d (node j))
      (hf : Frame t u (edgeCaptureWrites ow i j target sib capture dst))
      (how : ow = target) (hidx : i = sib) (hbefore : capture ≤ j) :
      EdgeSaved u dst (s.getMem 0x2408) ri d (node capture) := by
    by_cases he : j = capture
    · have hnode := hm ⟨he, hidx, how⟩
      have hmask : t.getMem 0x2408 = s.getMem 0x2408 := ht.2.2.2.2.1 (by omega)
      rwa [he, hmask] at hnode
    · have hnode := ht.2.2.2.1 how hidx (by omega)
      exact ⟨hf.node hdst (fun hw => he hw.1.1) (fun hw => he hw.1.1) hnode.node,
        (hf 0x2408 (by decide) (fun hw => he hw.1.1)).trans hnode.top⟩
  have advance (j : Nat) (t : MachineState) (hj : j < lim) (ht : inv j t) :
      ∃ u c, Segment h t u c ∧ c.Fits 68 203 1 1 ∧ inv (j + 1) u := by
    obtain ⟨u, ca, hca, hcosta, hpc, hready, hcontrol, hmem, hframe⟩ :=
      bgsEdgeCapture_steps h t tree ri ow d i j lim count sib capture target sig (node j)
        ht.1 ht.2.1 ht.2.2.1 hlim hj.le hcap hr hi hsib ho htarget hd ha hb
    obtain ⟨v, cb, hcb, hcostb, hpv, hrv, hf0, hf1, hf2, hf3, hfv⟩ :=
      bgsEdgeLink_steps h u tree ri ow d i j (node j) (hpc.trans (if_pos hj)) hready hr ho
        (hd.trans_le hdepth) hi (by omega)
    have hnode : R2a.Requests.loNode129 (h (reqBgsEdge ri ow d i j tree (node j))) = node (j + 1) := by
      calc
        _ = R2a.Spec.bgsEdgeChainF h ri ow d i tree (node j) j 1 := rfl
        _ = node (j + 1) := by
          simpa only [Nat.zero_add] using R2a.Spec.bgsEdgeChainF_add h ri ow d i tree start 0 j 1
    have hrv' : BgsEdgeReady tree ri ow d i (j + 1) (node (j + 1)) v := hnode ▸ hrv
    have hctl : BgsEdgeControl ri lim count sib capture target sig v :=
      ⟨hf0.trans hcontrol.limitReg, hf1.trans hcontrol.countReg, hf2.trans hcontrol.sibling,
        hf3.trans hcontrol.captureReg, (hfv _ (by decide) (by decide)).trans hcontrol.targetMem,
        (hfv _ (by decide) (by decide)).trans hcontrol.sigMem,
        (hfv _ (by decide) (by decide)).trans hcontrol.maxDepth⟩
    refine ⟨v, _, hca.trans hcb, hcosta.add hcostb, hpv, hrv', hctl, ?_, ?_, ?_⟩
    · intro how hidx hbefore
      have hs := carry j t u ht hmem hframe how hidx (by omega)
      exact ⟨hfv.node hdst (by unfold bgsPrfScratch; omega) (by unfold bgsPrfScratch; omega) hs.node,
        (hfv 0x2408 (by decide) (by decide)).trans hs.top⟩
    · intro hbefore
      exact (hfv 0x2408 (by decide) (by decide)).trans
        ((hframe 0x2408 (by decide) (fun hw => by have := hw.1.1; omega)).trans (ht.2.2.2.2.1 (by omega)))
    · exact (ht.2.2.2.2.2.trans (widen hframe)).trans (hfv.weaken (fun _ hw => Or.inl hw))
  obtain ⟨t, c, ht, hcost, hinv⟩ := countedLoop h inv 68 203 1 1 advance s
    ⟨hp, hs, hc, fun _ _ h => False.elim (Nat.not_lt_zero _ h), fun _ => rfl, Frame.refl _ _⟩
  obtain ⟨u, ca, hu, hca, hpu, hready, hctl, hmem, hf⟩ :=
    bgsEdgeCapture_steps h t tree ri ow d i lim lim count sib capture target sig (node lim)
      hinv.1 hinv.2.1 hinv.2.2.1 hlim le_rfl hcap hr hi hsib ho htarget hd ha hb
  refine ⟨u, _, ht.trans hu, ?_, hpu.trans (if_neg (Nat.lt_irrefl _)), hready, hctl, ?_, hinv.2.2.2.2.2.trans (widen hf)⟩
  · simpa only [Nat.one_mul, Nat.add_zero] using hcost.add hca
  · intro how hidx
    exact carry lim t u hinv hmem hf how hidx hcap

shrincs_block bgsEdgeIndexBranch := symRunAux {} (signSlice 0x16fc 1) 0x16fc 1 SymState.init
shrincs_block bgsEdgeLoad := pathRun {} Images.signImage 0x171c 7 0x1700 SymState.init
shrincs_block bgsEdgeStore := pathRun {} Images.signImage 0x16fc 8 0x17fc SymState.init
shrincs_block bgsMergeInit := pathRun {} Images.signImage 0x1824 3 0x181c SymState.init

structure BgsEdgeRowState (tree : Word) (ri ow d i lim count sib capture target sig : Nat)
    (s : MachineState) : Prop where
  pc : s.pc = 0x16fc
  treeReg : s.getReg .x8 = tree
  roundReg : s.getReg .x9 = BitVec.ofNat 64 ri
  ownerReg : s.getReg .x18 = BitVec.ofNat 64 ow
  depthReg : s.getReg .x19 = BitVec.ofNat 64 d
  indexReg : s.getReg .x24 = BitVec.ofNat 64 i
  inputBase : s.getReg .x10 = 0x2000
  outputBase : s.getReg .x12 = 0x2200
  control : BgsEdgeControl ri lim count sib capture target sig s

private theorem bgsEdgeIndexBranch_pc (s : MachineState) (i count : Nat)
    (hi : s.getReg .x24 = BitVec.ofNat 64 i) (hc : s.getReg .x21 = BitVec.ofNat 64 count)
    (hib : i ≤ count) (hcb : count ≤ 64) :
    (bgsEdgeIndexBranch.res.toState s).pc = if i < count then 0x1700 else 0x181c := by
  change (if !BitVec.ult (s.getReg .x24) (s.getReg .x21) then (0x181c : Word) else 0x1700) = _
  have hb : count < 2 ^ 64 := hcb.trans_lt (by decide)
  rw [hi, hc]
  simp only [BitVec.ult, word_toNat_of_lt _ (hib.trans_lt hb), word_toNat_of_lt _ hb]
  split <;> simp_all

private theorem bgsEdgeStore_mem (s : MachineState) (i : Nat) (node : Node129)
    (hi : s.getReg .x24 = BitVec.ofNat 64 i) (hb : i < 64)
    (hlo : s.getReg .x25 = node.1) (hhigh : s.getReg .x26 = node.2.1) (htop : s.getReg .x13 = topBit64 node.2.2) :
    let dst := 0x4000 + 32 * i
    let t := bgsEdgeStore.res.toState s
    bgsEdgeStore.res.obligs s ∧ MemNode129 t dst node ∧
      Frame s t (fun a => a = dst ∨ a = dst + 8 ∨ a = dst + 16) := by
  let dst := 0x4000 + 32 * i
  let t := bgsEdgeStore.res.toState s
  have ha (off : Nat) : (s.getReg .x24 <<< 5) + BitVec.ofNat 64 (0x4000 + off) =
      BitVec.ofNat 64 (dst + off) := by
    simpa only [dst, Nat.reducePow, Nat.mul_comm i 32] using bgsMergeAddress s i 5 off hi
  have h0 : (s.getReg .x24 <<< 5) + 0x4000 = BitVec.ofNat 64 dst := ha 0
  have h8 : (s.getReg .x24 <<< 5) + 0x4008 = BitVec.ofNat 64 (dst + 8) := ha 8
  have h16 : (s.getReg .x24 <<< 5) + 0x4010 = BitVec.ofNat 64 (dst + 16) := ha 16
  constructor
  · change accessValid ((s.getReg .x24 <<< 5) + 0x4010) 8 = true ∧
      accessValid ((s.getReg .x24 <<< 5) + 0x4008) 8 = true ∧ accessValid ((s.getReg .x24 <<< 5) + 0x4000) 8 = true
    rw [h16, h8, h0]
    have hlen : dst + 24 ≤ 0x4800 := by dsimp [dst]; omega
    exact ⟨word_access (hlen.trans (by decide)) (by dsimp [dst]; omega),
      word_access ((show dst + 16 ≤ 0x4800 by omega).trans (by decide)) (by dsimp [dst]; omega),
      word_access ((show dst + 8 ≤ 0x4800 by omega).trans (by decide)) (by dsimp [dst]; omega)⟩
  · apply nodeStore129 (show dst + 16 < 2 ^ 64 from (show dst + 16 < 0x4800 by dsimp [dst]; omega).trans (by decide))
    intro a
    change (if a = (s.getReg .x24 <<< 5) + 0x4010 then s.getReg .x13
      else if a = (s.getReg .x24 <<< 5) + 0x4008 then s.getReg .x26
      else if a = (s.getReg .x24 <<< 5) + 0x4000 then s.getReg .x25 else s.getMem a) = _
    rw [h16, h8, h0, hlo, hhigh, htop]

private def edgeRowStepWrites (ow i target sib dst : Nat) (a : Nat) : Prop :=
  bgsPrfScratch a ∨ (ow = target ∧ i = sib ∧ guardWrites dst a) ∨
    a = 0x4000 + 32 * i ∨ a = 0x4000 + 32 * i + 8 ∨ a = 0x4000 + 32 * i + 16

set_option maxRecDepth 8192 in
private theorem bgsEdgeRowStep (h : Hash) (s : MachineState) (tree : Word)
    (ri ow d i lim count sib capture target sig : Nat) (node : Node129)
    (hs : BgsEdgeRowState tree ri ow d i lim count sib capture target sig s)
    (hn : MemNode129 s (0x4000 + 32 * i) node)
    (hlim : lim ≤ 10) (hcap : capture ≤ lim) (hr : ri < 8) (ho : ow < 64) (hd : d < R2a.Spec.bgsDepth ri)
    (hi : i < count) (hcount : count ≤ 64) (hsib : sib < count) (htarget : target < 64)
    (ha : sig % 8 = 0) (hb : bgsEdgeDst sig ri d + 16 ≤ 0x1000) :
    let edge := R2a.Spec.bgsEdgeChainF h ri ow d i tree node 0
    ∃ t c, Segment h s t c ∧ c.Fits (68 * lim + 45) (203 * lim + 48) lim lim ∧
      BgsEdgeRowState tree ri ow d (i + 1) lim count sib capture target sig t ∧
      MemNode129 t (0x4000 + 32 * i) (edge lim) ∧
      (ow = target → i = sib → EdgeSaved t (bgsEdgeDst sig ri d) (s.getMem 0x2408) ri d (edge capture)) ∧
      Frame s t (edgeRowStepWrites ow i target sib (bgsEdgeDst sig ri d)) := by
  let b := bgsEdgeIndexBranch.res.toState s
  let u := bgsEdgeLoad.res.toState b
  let edge := R2a.Spec.bgsEdgeChainF h ri ow d i tree node 0
  have hsmall := hi.trans_le hcount
  have hbpc : b.pc = 0x1700 := (bgsEdgeIndexBranch_pc s i count hs.indexReg hs.control.countReg hi.le hcount).trans (if_pos hi)
  have hsb := Segment.ordinary h (signBlockSteps bgsEdgeIndexBranch (s := s)
    (signSlice_code (by decide) (by decide) (by decide)) (hs.pc ▸ SymState.init_toState s) trivial)
  have ha' (off : Nat) : (b.getReg .x24 <<< 5) + BitVec.ofNat 64 (0x4000 + off) =
      BitVec.ofNat 64 (0x4000 + 32 * i + off) := by
    simpa only [Nat.reducePow, Nat.mul_comm i 32] using bgsMergeAddress b i 5 off hs.indexReg
  have h0 : (b.getReg .x24 <<< 5) + 0x4000 = BitVec.ofNat 64 (0x4000 + 32 * i) := ha' 0
  have h8 : (b.getReg .x24 <<< 5) + 0x4008 = BitVec.ofNat 64 (0x4000 + 32 * i + 8) := ha' 8
  have h16 : (b.getReg .x24 <<< 5) + 0x4010 = BitVec.ofNat 64 (0x4000 + 32 * i + 16) := ha' 16
  have hob : bgsEdgeLoad.res.obligs b := by
    change accessValid ((b.getReg .x24 <<< 5) + 0x4010) 8 = true ∧
      accessValid ((b.getReg .x24 <<< 5) + 0x4008) 8 = true ∧ accessValid ((b.getReg .x24 <<< 5) + 0x4000) 8 = true
    rw [h16, h8, h0]
    exact ⟨word_access (by change 0x4000 + 32 * i + 16 + 8 ≤ 16777216; omega) (by omega),
      word_access (by change 0x4000 + 32 * i + 8 + 8 ≤ 16777216; omega) (by omega),
      word_access (by change 0x4000 + 32 * i + 8 ≤ 16777216; omega) (by omega)⟩
  have hbu := Segment.ordinary h (blockSteps bgsEdgeLoad hbpc hob)
  have hlo : u.getReg .x25 = node.1 := by
    change b.getMem ((b.getReg .x24 <<< 5) + 0x4000) = _
    rw [h0]
    exact hn.1
  have hhigh : u.getReg .x26 = node.2.1 := by
    change b.getMem ((b.getReg .x24 <<< 5) + 0x4008) = _
    rw [h8]
    exact hn.2.1
  have htop : u.getReg .x13 = topBit64 node.2.2 := by
    change b.getMem ((b.getReg .x24 <<< 5) + 0x4010) = _
    rw [h16]
    exact hn.2.2
  obtain ⟨v, c, huv, hcost, hvpc, hv, hc, hsave, hfv⟩ :=
    bgsEdgeLoop h u tree ri ow d i lim count sib capture target sig node rfl
      ⟨hs.treeReg, hs.roundReg, hs.ownerReg, hs.depthReg, hs.indexReg, rfl, hlo, hhigh, htop, hs.inputBase, hs.outputBase⟩
      ⟨hs.control.limitReg, hs.control.countReg, hs.control.sibling, hs.control.captureReg, hs.control.targetMem,
        hs.control.sigMem, hs.control.maxDepth⟩ hlim hcap hr hsmall (hsib.trans_le hcount) ho htarget hd ha hb
  let t := bgsEdgeStore.res.toState v
  obtain ⟨hobl, hnode, hft⟩ := bgsEdgeStore_mem v i (edge lim) hv.indexReg hsmall hv.currentLo hv.currentHi hv.currentTop
  have hvt := Segment.ordinary h (blockSteps bgsEdgeStore hvpc hobl)
  have hidx : t.getReg .x24 = BitVec.ofNat 64 (i + 1) := by
    change v.getReg .x24 + 1 = _
    rw [hv.indexReg]
    exact word_addNat i 1
  have hctl : BgsEdgeControl ri lim count sib capture target sig t := ⟨hc.limitReg, hc.countReg, hc.sibling, hc.captureReg,
    (hft 0x2458 (by decide) (by omega)).trans hc.targetMem, (hft 0x2468 (by decide) (by omega)).trans hc.sigMem,
    (hft 0x24b8 (by decide) (by omega)).trans hc.maxDepth⟩
  have hf : Frame s t (edgeRowStepWrites ow i target sib (bgsEdgeDst sig ri d)) :=
    (hfv.weaken (fun a hw => hw.elim Or.inl (fun h => Or.inr (Or.inl h)))).trans
      (hft.weaken (fun a hw => Or.inr (Or.inr hw)))
  refine ⟨t, _, ((hsb.trans hbu).trans huv).trans hvt, ?_,
    ⟨rfl, hv.treeReg, hv.roundReg, hv.ownerReg, hv.depthReg, hidx, hv.inputBase, hv.outputBase, hctl⟩,
    hnode, ?_, hf⟩
  · obtain ⟨h0, h1, h2, h3⟩ := hcost
    refine ⟨?_, ?_, ?_, ?_⟩
    · change 8 + c.steps + 8 ≤ _
      omega
    · change 8 + c.cycles + 8 ≤ _
      omega
    · simpa only [Cost.add, Nat.zero_add, Nat.add_zero] using h2
    · simpa only [Cost.add, Nat.zero_add, Nat.add_zero] using h3
  · intro how hsi
    have hb' : bgsEdgeDst sig ri d + 8 < 2 ^ 64 := (show bgsEdgeDst sig ri d + 8 < 0x1000 by omega).trans (by decide)
    have hs' := hsave how hsi
    exact ⟨hft.node hb' (by omega) (by omega) hs'.node,
      (hft 0x2408 (by decide) (by omega)).trans hs'.top⟩

private def edgeRowWrites (ow target dst : Nat) (a : Nat) : Prop :=
  bgsPrfScratch a ∨ (ow = target ∧ guardWrites dst a) ∨ (0x4000 ≤ a ∧ a < 0x4800)

/-- Extend each child along its edge and initialize the parent merge row. -/
theorem bgsEdgeRow (h : Hash) (s : MachineState) (tree : Word)
    (ri ow d lim count sib capture target sig : Nat) (children : Nat → Node129)
    (hs : BgsEdgeRowState tree ri ow d 0 lim (2 * count) sib capture target sig s)
    (hm : NodeRow129 s 0x4000 (2 * count) children)
    (hlim : lim ≤ 10) (hcap : capture ≤ lim) (hr : ri < 8) (ho : ow < 64) (hd : d < R2a.Spec.bgsDepth ri)
    (hcount : count ≤ 32) (hsib : sib < 2 * count) (htarget : target < 64)
    (ha : sig % 8 = 0) (hb : bgsEdgeDst sig ri d + 16 ≤ 0x1000) :
    let edge := fun i => R2a.Spec.bgsEdgeChainF h ri ow d i tree (children i) 0
    ∃ t c, Segment h s t c ∧ c.Fits ((68 * lim + 45) * (2 * count) + 3)
        ((203 * lim + 48) * (2 * count) + 3) (lim * (2 * count)) (lim * (2 * count)) ∧
      t.pc = 0x1824 ∧ BgsMergeReady tree ri ow d 0 count t ∧ NodeRow129 t 0x4000 (2 * count) (fun i => edge i lim) ∧
      (ow = target → EdgeSaved t (bgsEdgeDst sig ri d) (s.getMem 0x2408) ri d (edge sib capture)) ∧
      Frame s t (edgeRowWrites ow target (bgsEdgeDst sig ri d)) := by
  let edge := fun i => R2a.Spec.bgsEdgeChainF h ri ow d i tree (children i) 0
  let dst := bgsEdgeDst sig ri d
  let ready := fun i t => BgsEdgeRowState tree ri ow d i lim (2 * count) sib capture target sig t ∧
    NodeRow129 t 0x4000 (2 * count) (fun j => if j < i then edge j lim else children j) ∧
    (ow = target → sib < i → EdgeSaved t dst (s.getMem 0x2408) ri d (edge sib capture)) ∧
    (i ≤ sib → MemWord t 0x2408 (s.getMem 0x2408)) ∧ Frame s t (edgeRowWrites ow target dst)
  have hc : 2 * count ≤ 64 := by omega
  have advance (i : Nat) (t : MachineState) (hi : i < 2 * count) (ht : ready i t) :
      ∃ u c, Segment h t u c ∧ c.Fits (68 * lim + 45) (203 * lim + 48) lim lim ∧ ready (i + 1) u := by
    have hn : MemNode129 t (0x4000 + 32 * i) (children i) := by
      simpa only [if_neg (Nat.lt_irrefl i)] using ht.2.1 i hi
    obtain ⟨u, c, hu, hco, hr', hn', hsave, hf⟩ := bgsEdgeRowStep h t tree ri ow d i lim (2 * count) sib capture target sig
      (children i) ht.1 hn hlim hcap hr ho hd hi hc hsib htarget ha hb
    refine ⟨u, c, hu, hco, hr', ?_, ?_, ?_, ht.2.2.2.2.trans (hf.weaken ?_)⟩
    · intro j hj
      by_cases he : j = i
      · subst j
        simpa only [if_pos (Nat.lt_succ_self _)] using hn'
      · have htst : j < i + 1 ↔ j < i := by omega
        simp only [htst]
        have hbound : 0x4000 + 32 * j + 16 < 2 ^ 64 := (show 0x4000 + 32 * j + 16 < 0x4800 by omega).trans (by decide)
        apply hf.node129 hbound _ _ _ (ht.2.1 j hj)
        all_goals unfold edgeRowStepWrites bgsPrfScratch guardWrites; omega
    · intro how hidx
      by_cases he : i = sib
      · have hmem : t.getMem 0x2408 = s.getMem 0x2408 := ht.2.2.2.1 (by omega)
        simpa only [he, hmem] using hsave how he
      · have hbound : dst + 8 < 2 ^ 64 := (show dst + 8 < 0x1000 by omega).trans (by decide)
        have hprev := ht.2.2.1 how (by omega)
        exact ⟨hf.node hbound (by unfold edgeRowStepWrites bgsPrfScratch guardWrites; omega)
          (by unfold edgeRowStepWrites bgsPrfScratch guardWrites; omega) hprev.node,
          (hf 0x2408 (by decide) (by unfold edgeRowStepWrites bgsPrfScratch guardWrites; omega)).trans hprev.top⟩
    · intro hbefore
      exact (hf 0x2408 (by decide) (by unfold edgeRowStepWrites bgsPrfScratch guardWrites; omega)).trans
        (ht.2.2.2.1 (by omega))
    · intro a hw
      rcases hw with hw | ⟨he, _, hw⟩ | hw | hw | hw
      · exact Or.inl hw
      · exact Or.inr (Or.inl ⟨he, hw⟩)
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  have hinit : ready 0 s := by
    refine ⟨hs, ?_, fun _ h => False.elim (Nat.not_lt_zero _ h), fun _ => rfl, Frame.refl _ _⟩
    intro j hj
    simpa only [Nat.not_lt_zero, if_false] using hm j hj
  obtain ⟨t, c, ht, hcost, hinv⟩ := countedLoop h ready _ _ _ _ advance s hinit
  let u := bgsEdgeIndexBranch.res.toState t
  have hupc : u.pc = 0x181c := (bgsEdgeIndexBranch_pc t _ _ hinv.1.indexReg hinv.1.control.countReg le_rfl hc).trans
    (if_neg (Nat.lt_irrefl _))
  have htu := Segment.ordinary h (signBlockSteps bgsEdgeIndexBranch (s := t)
    (signSlice_code (by decide) (by decide) (by decide)) (hinv.1.pc ▸ SymState.init_toState t) trivial)
  let v := bgsMergeInit.res.toState u
  have huv := Segment.ordinary h (blockSteps bgsMergeInit hupc trivial)
  have hcnt : v.getReg .x21 = BitVec.ofNat 64 count := by
    change u.getReg .x21 >>> 1 = _
    rw [show u.getReg .x21 = _ from hinv.1.control.countReg, word_ushift_ofNat _ _ (hc.trans_lt (by decide : 64 < 2 ^ 64))]
    congr 1
    omega
  refine ⟨v, _, (ht.trans htu).trans huv, ?_, rfl,
    ⟨hinv.1.treeReg, hinv.1.roundReg, hinv.1.ownerReg, hinv.1.depthReg, rfl, hcnt, hinv.1.inputBase, hinv.1.outputBase⟩,
    ?_, ?_, hinv.2.2.2.2⟩
  · obtain ⟨h0, h1, h2, h3⟩ := hcost
    refine ⟨?_, ?_, ?_, ?_⟩
    · change c.steps + 1 + 2 ≤ _
      omega
    · change c.cycles + 1 + 2 ≤ _
      omega
    · simpa only [Cost.add, Nat.add_zero] using h2
    · simpa only [Cost.add, Nat.add_zero] using h3
  · intro j hj
    have hn := hinv.2.1 j hj
    simp only [if_pos hj] at hn
    exact ⟨hn.1, hn.2.1, hn.2.2⟩
  · intro how
    have hn := hinv.2.2.1 how hsib
    exact ⟨⟨hn.node.1, hn.node.2⟩, hn.top⟩

private def bgsDepthEntry (d : Fin 6) : SymState :=
  { SymState.init with regs := SymState.init.regs.set .x19 (.c (BitVec.ofNat 64 d.val)) }

shrincs_block bgsDepthKind := symRunAux {} (signSlice 0x1674 2) 0x1674 2 SymState.init
shrincs_block bgsLong0 := pathRun {} Images.signImage 0x16fc 28 0x1694 (bgsDepthEntry 0)
shrincs_block bgsLong1 := pathRun {} Images.signImage 0x16fc 28 0x1694 (bgsDepthEntry 1)
shrincs_block bgsLong2 := pathRun {} Images.signImage 0x16fc 28 0x1694 (bgsDepthEntry 2)
shrincs_block bgsLong3 := pathRun {} Images.signImage 0x16fc 28 0x1694 (bgsDepthEntry 3)
shrincs_block bgsLong4 := pathRun {} Images.signImage 0x16fc 28 0x1694 (bgsDepthEntry 4)
shrincs_block bgsLong5 := pathRun {} Images.signImage 0x16fc 28 0x1694 (bgsDepthEntry 5)
shrincs_block bgsShort0 := pathRun {} Images.signImage 0x16fc 28 0x167c (bgsDepthEntry 0)
shrincs_block bgsShort1 := pathRun {} Images.signImage 0x16fc 28 0x167c (bgsDepthEntry 1)
shrincs_block bgsShort2 := pathRun {} Images.signImage 0x16fc 28 0x167c (bgsDepthEntry 2)
shrincs_block bgsShort3 := pathRun {} Images.signImage 0x16fc 28 0x167c (bgsDepthEntry 3)
shrincs_block bgsShort4 := pathRun {} Images.signImage 0x16fc 28 0x167c (bgsDepthEntry 4)
shrincs_block bgsShort5 := pathRun {} Images.signImage 0x16fc 28 0x167c (bgsDepthEntry 5)
shrincs_block bgsDepthBranch := symRunAux {} (signSlice 0x18cc 1) 0x18cc 1 SymState.init
shrincs_block bgsDepthAdvance := pathRun {} Images.signImage 0x1674 3 0x18d0 SymState.init
shrincs_block bgsFirstDepth := pathRun {} Images.signImage 0x1674 4 0x1670 hashBases

private def bgsDepthResult (short : Bool) (d : Fin 6) : Result :=
  if short then ![bgsShort0.res, bgsShort1.res, bgsShort2.res, bgsShort3.res, bgsShort4.res, bgsShort5.res] d
  else ![bgsLong0.res, bgsLong1.res, bgsLong2.res, bgsLong3.res, bgsLong4.res, bgsLong5.res] d

set_option maxHeartbeats 600000 in
set_option maxRecDepth 8192 in
private theorem bgsDepth_checked (short : Bool) (d : Fin 6) :
    pathRun {} Images.signImage 0x16fc 28 (if short then 0x167c else 0x1694) (bgsDepthEntry d) =
      some (bgsDepthResult short d) := by
  cases short
  · fin_cases d
    · exact bgsLong0
    · exact bgsLong1
    · exact bgsLong2
    · exact bgsLong3
    · exact bgsLong4
    · exact bgsLong5
  · fin_cases d
    · exact bgsShort0
    · exact bgsShort1
    · exact bgsShort2
    · exact bgsShort3
    · exact bgsShort4
    · exact bgsShort5

def edgeSibling (ri leaf d : Nat) : Nat := (leaf / 2 ^ (R2a.Spec.bgsDepth ri - 1 - d)) ^^^ 1

private theorem edgeSibling_bound (ri leaf d : Nat) (hd : d < R2a.Spec.bgsDepth ri)
    (h : leaf < 2 ^ R2a.Spec.bgsDepth ri) : edgeSibling ri leaf d < 2 * 2 ^ d := by
  have he : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ, Nat.mul_comm]
  rw [← he]
  apply sibling_lt
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2
  rw [← pow_add, show d + 1 + (R2a.Spec.bgsDepth ri - 1 - d) = R2a.Spec.bgsDepth ri by omega]
  exact h

def bgsExponentAddr (ri d : Nat) : Nat :=
  if d = R2a.Spec.bgsDepth ri then 0x2310 else 0x22e0 + 8 * d

structure BgsOwnerMeta (ri target leaf sig : Nat) (e : Nat → Nat) (s : MachineState) : Prop where
  targetMem : MemWord s 0x2458 (BitVec.ofNat 64 target)
  leafMem : MemWord s 0x2460 (BitVec.ofNat 64 leaf)
  sigMem : MemWord s 0x2468 (BitVec.ofNat 64 sig)
  maxDepth : MemWord s 0x24b8 (BitVec.ofNat 64 (R2a.Spec.bgsDepth ri - 1))
  exponents : ∀ d ≤ R2a.Spec.bgsDepth ri, MemWord s (bgsExponentAddr ri d) (BitVec.ofNat 64 (e d))

theorem bgsDepth_le (ri : Nat) : R2a.Spec.bgsDepth ri ≤ 6 := by unfold R2a.Spec.bgsDepth; split <;> decide

theorem bgsDepth_pos (ri : Nat) : 0 < R2a.Spec.bgsDepth ri := by unfold R2a.Spec.bgsDepth; split <;> decide

theorem exponentAddr_range (ri d : Nat) (hd : d ≤ R2a.Spec.bgsDepth ri) :
    0x22e0 ≤ bgsExponentAddr ri d ∧ bgsExponentAddr ri d < 0x2318 := by
  have := bgsDepth_le ri
  unfold bgsExponentAddr
  split <;> omega

theorem BgsOwnerMeta.preserved {s t : MachineState} {ri target leaf sig : Nat} {e : Nat → Nat}
    {writes : Nat → Prop} (hm : BgsOwnerMeta ri target leaf sig e s) (hf : Frame s t writes)
    (h0 : ¬ writes 0x2458) (h1 : ¬ writes 0x2460) (h2 : ¬ writes 0x2468) (h3 : ¬ writes 0x24b8)
    (h4 : ∀ a, 0x22e0 ≤ a → a < 0x2318 → ¬ writes a) : BgsOwnerMeta ri target leaf sig e t := by
  refine ⟨(hf _ (by decide) h0).trans hm.targetMem, (hf _ (by decide) h1).trans hm.leafMem,
    (hf _ (by decide) h2).trans hm.sigMem, (hf _ (by decide) h3).trans hm.maxDepth, ?_⟩
  intro d hd
  have hb := exponentAddr_range ri d hd
  exact (hf _ (hb.2.trans (by decide)) (h4 _ hb.1 hb.2)).trans (hm.exponents d hd)

structure BgsDepthState (tree : Word) (ri ow d : Nat) (s : MachineState) : Prop where
  pc : s.pc = 0x1674
  treeReg : s.getReg .x8 = tree
  roundReg : s.getReg .x9 = BitVec.ofNat 64 ri
  ownerReg : s.getReg .x18 = BitVec.ofNat 64 ow
  depthReg : s.getReg .x19 = BitVec.ofNat 64 d
  inputBase : s.getReg .x10 = 0x2000
  outputBase : s.getReg .x12 = 0x2200

private theorem bgsDepthEntry_toState (s : MachineState) (d : Fin 6) (pc : Word) (hp : s.pc = pc)
    (hd : s.getReg .x19 = BitVec.ofNat 64 d.val) : (bgsDepthEntry d).toState s pc = s := by
  rw [← hp]
  apply MachineState.ext' <;> try rfl
  funext r
  cases r <;> first | rfl | exact hd.symm

set_option maxRecDepth 8192 in
private theorem bgsDepth_start (h : Hash) (s : MachineState) (tree : Word) (ri ow target leaf sig : Nat)
    (d : Fin 6) (e : Nat → Nat) (hr : ri < 8) (hd : d.val < R2a.Spec.bgsDepth ri)
    (hs : BgsDepthState tree ri ow d.val s)
    (hm : BgsOwnerMeta ri target leaf sig e s) (hl : leaf < 2 ^ R2a.Spec.bgsDepth ri)
    (he : e d.val ≤ R2a.Spec.bgsCAt ri d.val) :
    ∃ t c, Segment h s t c ∧ c.Fits 30 33 0 0 ∧
      BgsEdgeRowState tree ri ow d.val 0 (R2a.Spec.bgsCAt ri d.val) (2 * 2 ^ d.val) (edgeSibling ri leaf d.val)
        (R2a.Spec.bgsCAt ri d.val - e d.val) target sig t ∧ Frame s t (fun _ => False) := by
  let short := decide (ri = 7)
  let u := bgsDepthKind.res.toState s
  let t := (bgsDepthResult short d).toState u
  let pc : Word := if short then 0x167c else 0x1694
  have hu : Segment h s u ⟨2, 2, 0, 0⟩ := Segment.ordinary h (signBlockSteps bgsDepthKind (s := s)
    (signSlice_code (by decide) (by decide) (by decide)) (hs.pc ▸ SymState.init_toState s) trivial)
  have hp : u.pc = pc := by
    change (if s.getReg .x9 != 7#64 then (0x1694 : Word) else 0x167c) = _
    rw [hs.roundReg]
    by_cases h : ri = 7
    · subst ri; rfl
    · have hne := word_neNat (hr.trans (by decide)) (by decide : 7 < 2 ^ 64) h
      simp [pc, short, h, hne]
  have hob : (bgsDepthResult short d).obligs u := by unfold short; generalize decide (ri = 7) = b; cases b <;> fin_cases d <;> trivial
  have hseg := (pathRun_sound {} Images.signImage 0x16fc u _ _ _ _ (bgsDepth_checked short d)
    ((Oblig.all_iff u _).mp hob)).1
  rw [bgsDepthEntry_toState u d pc hp hs.depthReg] at hseg
  let lim := R2a.Spec.bgsCAt ri d.val
  have hD := bgsDepth_le ri
  have hsib : t.getReg .x22 = (u.getMem 0x2460#64 >>> ((u.getMem 0x24b8#64 - BitVec.ofNat 64 d.val).toNat % 64)) ^^^ 1 := by
    unfold t short; generalize decide (ri = 7) = b; cases b <;> fin_cases d <;>
      simp only [BitVec.sub_eq_add_neg, show -(0#64 : Word) = 0#64 from by decide,
        show u.getMem 0x24b8#64 + 0#64 = u.getMem 0x24b8#64 from add_zero _] <;> rfl
  have hdsub : u.getMem 0x24b8#64 - BitVec.ofNat 64 d.val = BitVec.ofNat 64 (R2a.Spec.bgsDepth ri - 1 - d.val) := by
    rw [show u.getMem 0x24b8#64 = _ from hm.maxDepth]
    apply sub_eq_iff_eq_add.mpr
    rw [word_addNat, Nat.sub_add_cancel (by omega : d.val ≤ R2a.Spec.bgsDepth ri - 1)]
  have hsib' : t.getReg .x22 = BitVec.ofNat 64 (edgeSibling ri leaf d.val) := by
    have hh : R2a.Spec.bgsDepth ri - 1 - d.val < 64 := by omega
    have hlf : leaf < 2 ^ 64 := hl.trans_le (Nat.pow_le_pow_right (by decide) (hD.trans (by decide)))
    rw [hsib, show u.getMem 0x2460#64 = _ from hm.leafMem, hdsub,
      word_toNat_of_lt _ (hh.trans (by decide)), Nat.mod_eq_of_lt hh, word_ushift_ofNat _ _ hlf]
    unfold edgeSibling
    exact word_xor_ofNat _ _ ((Nat.div_le_self _ _).trans_lt hlf) (by decide)
  have hlimit : t.getReg .x20 = BitVec.ofNat 64 lim := by
    by_cases h : ri = 7
    · have dd : d.val < 5 := by simpa [R2a.Spec.bgsDepth, h] using hd
      fin_cases d
      all_goals first | exact False.elim (Nat.lt_irrefl _ dd) | (simp [t, short, lim, R2a.Spec.bgsCAt, h]; rfl)
    · fin_cases d <;> simp [t, short, lim, R2a.Spec.bgsCAt, h] <;> rfl
  have he0 : t.getReg .x23 = t.getReg .x20 - u.getMem (BitVec.ofNat 64 (0x22e0 + 8 * d.val)) := by
    unfold t short; generalize decide (ri = 7) = b; cases b <;> fin_cases d <;> rfl
  have hcap : t.getReg .x23 = BitVec.ofNat 64 (lim - e d.val) := by
    have hf := hm.exponents d.val hd.le
    rw [bgsExponentAddr, if_neg (Nat.ne_of_lt hd)] at hf
    rw [he0, hlimit, show u.getMem (BitVec.ofNat 64 (0x22e0 + 8 * d.val)) = _ from hf]
    apply sub_eq_iff_eq_add.mpr
    rw [word_addNat, Nat.sub_add_cancel he]
  have hready : BgsEdgeRowState tree ri ow d.val 0 lim (2 * 2 ^ d.val) (edgeSibling ri leaf d.val)
      (lim - e d.val) target sig t := by
    unfold t short at *
    generalize decide (ri = 7) = b at *
    cases b <;> fin_cases d <;>
      exact ⟨rfl, hs.treeReg, hs.roundReg, hs.ownerReg, rfl, rfl, hs.inputBase, hs.outputBase,
        ⟨hlimit, rfl, hsib', hcap, hm.targetMem, hm.sigMem, hm.maxDepth⟩⟩
  have hfit : (⟨(bgsDepthResult short d).steps, (bgsDepthResult short d).cycles, 0, 0⟩ : Cost).Fits 28 31 0 0 := by
    unfold short; generalize decide (ri = 7) = b; cases b <;> fin_cases d <;> decide
  refine ⟨t, _, hu.trans (Segment.ordinary h hseg), (show (⟨2, 2, 0, 0⟩ : Cost).Fits 2 2 0 0 from by decide).add hfit, hready, ?_⟩
  intro a _ _
  unfold t short; generalize decide (ri = 7) = b; cases b <;> fin_cases d <;> rfl

private def bgsDepthCost (ri d : Nat) : Cost :=
  let n := 2 ^ d
  let lim := R2a.Spec.bgsCAt ri d
  let hashes := lim * (2 * n) + n
  ⟨(68 * lim + 45) * (2 * n) + 53 * n + 38,
    (203 * lim + 48) * (2 * n) + 185 * n + 41, hashes, hashes⟩

private def depthWrites (ow target sig ri d a : Nat) : Prop :=
  guardScratch a ∨ (0x4000 ≤ a ∧ a < 0x4800) ∨ (ow = target ∧ guardWrites (bgsEdgeDst sig ri d) a)

private theorem bgsDepthBranch_pc (s : MachineState) (d : Fin 6) (hd : s.getReg .x19 = BitVec.ofNat 64 d.val) :
    (bgsDepthBranch.res.toState s).pc = if d.val = 0 then 0x18d8 else 0x18d0 := by
  change (if s.getReg .x19 == 0 then (0x18d8 : Word) else 0x18d0) = _
  rw [hd]
  fin_cases d <;> rfl

def bgsSavedEdge (h : Hash) (seed : Node) (tree : Word) (ri ow leaf : Nat)
    (children : Nat → Node129) (e : Nat → Nat) (d : Nat) : Node129 :=
  let i := edgeSibling ri leaf d
  R2a.Spec.bgsEdgeChainF h ri ow d i tree (R2a.Spec.bgsOwnerNodeF h seed tree ri ow children (d + 1) i)
    0 (R2a.Spec.bgsCAt ri d - e d)

set_option maxRecDepth 8192 in
/-- Extend the current edge row, capture the selected sibling, and hash its parent row. -/
theorem bgsDepth_steps (h : Hash) (s : MachineState) (tree : Word) (ri ow target leaf sig : Nat)
    (d : Fin 6) (e : Nat → Nat) (seed : Node) (children : Nat → Node129)
    (hs : BgsDepthState tree ri ow d.val s) (hm : BgsOwnerMeta ri target leaf sig e s)
    (hrow : NodeRow129 s 0x4000 (2 * 2 ^ d.val) (R2a.Spec.bgsOwnerNodeF h seed tree ri ow children (d.val + 1)))
    (hr : ri < 8) (ho : ow < 64) (htarget : target < 64)
    (hd : d.val < R2a.Spec.bgsDepth ri) (hl : leaf < 2 ^ R2a.Spec.bgsDepth ri)
    (he : e d.val ≤ R2a.Spec.bgsCAt ri d.val) (ha : sig % 8 = 0) (hb : sig + 112 ≤ 0x1000) :
    let cost := bgsDepthCost ri d.val
    let saved := bgsSavedEdge h seed tree ri ow leaf children e d.val
    ∃ t c, Segment h s t c ∧ c.Fits cost.steps cost.cycles cost.blocks cost.calls ∧
      (if d.val = 0 then t.pc = 0x18d8 else BgsDepthState tree ri ow (d.val - 1) t) ∧
      t.getReg .x8 = tree ∧ t.getReg .x9 = BitVec.ofNat 64 ri ∧ t.getReg .x18 = BitVec.ofNat 64 ow ∧
      t.getReg .x10 = 0x2000 ∧ t.getReg .x12 = 0x2200 ∧
      NodeRow129 t 0x4000 (2 ^ d.val) (R2a.Spec.bgsOwnerNodeF h seed tree ri ow children d.val) ∧
      (ow = target → EdgeSaved t (bgsEdgeDst sig ri d.val) (s.getMem 0x2408) ri d.val saved) ∧
      Frame s t (depthWrites ow target sig ri d.val) := by
  let lim := R2a.Spec.bgsCAt ri d.val
  let child := R2a.Spec.bgsOwnerNodeF h seed tree ri ow children (d.val + 1)
  have hD := bgsDepth_le ri
  have hcount : 2 ^ d.val ≤ 32 := by fin_cases d <;> decide
  have hlim : lim ≤ 10 := by
    by_cases h : ri = 7
    · have dd : d.val < 5 := by simpa [R2a.Spec.bgsDepth, h] using hd
      fin_cases d <;> first | exact False.elim (Nat.lt_irrefl _ dd) | simp [lim, R2a.Spec.bgsCAt, h, bgsC5]
    · fin_cases d <;> simp [lim, R2a.Spec.bgsCAt, h, bgsC6]
  have hdBound : bgsEdgeDst sig ri d.val + 16 ≤ 0x1000 := by unfold bgsEdgeDst; omega
  obtain ⟨u, cu, hu, hcu, hready, hfu⟩ := bgsDepth_start h s tree ri ow target leaf sig d e hr hd hs hm hl he
  have hurow : NodeRow129 u 0x4000 (2 * 2 ^ d.val) child := by
    intro j hj
    have hh : 0x4000 + 32 * j + 16 < 0x4800 := by omega
    exact hfu.node129 (hh.trans (by decide)) (by simp) (by simp) (by simp) (hrow j hj)
  obtain ⟨v, cv, huv, hcv, hpv, hv, hvr, hsave, hfv⟩ := bgsEdgeRow h u tree ri ow d.val lim (2 ^ d.val)
    (edgeSibling ri leaf d.val) (lim - e d.val) target sig child hready hurow
    hlim (Nat.sub_le _ _) hr ho hd hcount (edgeSibling_bound ri leaf d.val hd hl) htarget ha hdBound
  obtain ⟨w, cw, hvw, hcw, hpw, htree, hri, how, hdepth, hi, ho', hwrow, hfw⟩ :=
    bgsMergeRow h tree ri ow d.val (2 ^ d.val) v hv hpv hr ho d.isLt hcount _ hvr
  have hwrow' : NodeRow129 w 0x4000 (2 ^ d.val) (R2a.Spec.bgsOwnerNodeF h seed tree ri ow children d.val) := by
    intro j hj
    rw [R2a.Spec.bgsOwnerNodeF, dif_neg (Nat.ne_of_lt hd), dif_pos hd]
    exact hwrow j hj
  have hdAddr : bgsEdgeDst sig ri d.val + 8 < 2 ^ 64 :=
    (show bgsEdgeDst sig ri d.val + 8 < 0x1000 by omega).trans (by decide)
  have hwsave (how : ow = target) :
      EdgeSaved w (bgsEdgeDst sig ri d.val) (s.getMem 0x2408) ri d.val
        (bgsSavedEdge h seed tree ri ow leaf children e d.val) := by
    have hs' := hsave how
    have hm' : u.getMem 0x2408 = s.getMem 0x2408 := hfu 0x2408 (by decide) (by simp)
    rw [hm'] at hs'
    have hb' : bgsEdgeDst sig ri d.val + 8 < 0x1000 := by omega
    exact ⟨hfw.node hdAddr (by unfold guardScratch; omega) (by unfold guardScratch; omega) hs'.node,
      (hfw 0x2408 (by decide) (by unfold guardScratch; omega)).trans hs'.top⟩
  have hf : Frame s w (depthWrites ow target sig ri d.val) := by
    apply ((hfu.weaken (fun _ h => False.elim h)).trans (hfv.weaken ?_)).trans (hfw.weaken ?_)
    · intro a ha'
      exact ha'.elim Or.inl (fun h => Or.inr (h.elim Or.inr Or.inl))
    · intro a ha'
      exact ha'.elim Or.inl (fun h => Or.inr (Or.inl ⟨h.1, by omega⟩))
  let x := bgsDepthBranch.res.toState w
  have hx : Segment h w x ⟨1, 1, 0, 0⟩ := Segment.ordinary h (signBlockSteps bgsDepthBranch (s := w)
    (signSlice_code (by decide) (by decide) (by decide)) (hpw ▸ SymState.init_toState w) trivial)
  have hpc := bgsDepthBranch_pc w d hdepth
  have hseg := ((hu.trans huv).trans hvw).trans hx
  have hcost0 := (hcu.add hcv).add hcw
  have hcost (q : Cost) (hq : q.Fits 3 3 0 0) :
      (((cu.add cv).add cw).add q).Fits (bgsDepthCost ri d.val).steps (bgsDepthCost ri d.val).cycles
        (bgsDepthCost ri d.val).blocks (bgsDepthCost ri d.val).calls := by
    obtain ⟨h0, h1, h2, h3⟩ := hcost0.add hq
    exact ⟨by dsimp only [bgsDepthCost, Cost.add, lim] at *; omega, by dsimp only [bgsDepthCost, Cost.add, lim] at *; omega,
      by dsimp only [bgsDepthCost, Cost.add, lim] at *; omega, by dsimp only [bgsDepthCost, Cost.add, lim] at *; omega⟩
  by_cases hz : d.val = 0
  · exact ⟨x, _, hseg, hcost _ (by decide), by rw [if_pos hz]; exact hpc.trans (if_pos hz),
      htree, hri, how, hi, ho', fun j hj => ⟨(hwrow' j hj).1, (hwrow' j hj).2⟩,
      fun h => ⟨(hwsave h).node, (hwsave h).top⟩, hf⟩
  · let t := bgsDepthAdvance.res.toState x
    have hxt : Segment h x t ⟨2, 2, 0, 0⟩ := Segment.ordinary h (blockSteps bgsDepthAdvance (hpc.trans (if_neg hz)) trivial)
    have htdep : t.getReg .x19 = BitVec.ofNat 64 (d.val - 1) := by
      change w.getReg .x19 + (-1 : Word) = _
      rw [hdepth]
      fin_cases d <;> first | rfl | exact False.elim (hz rfl)
    refine ⟨t, _, hseg.trans hxt, ?_, ?_, htree, hri, how, hi, ho',
      fun j hj => ⟨(hwrow' j hj).1, (hwrow' j hj).2⟩, fun h => ⟨(hwsave h).node, (hwsave h).top⟩, hf⟩
    · have hh := hcost ⟨3, 3, 0, 0⟩ (by decide)
      exact ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2⟩
    · rw [if_neg hz]
      exact ⟨rfl, htree, hri, how, htdep, hi, ho'⟩

private def bgsFoldCost (ri : Nat) : Nat → Cost
  | 0 => ⟨0, 0, 0, 0⟩
  | d + 1 => (bgsDepthCost ri d).add (bgsFoldCost ri d)

private def depthFoldWrites (ow target sig ri d a : Nat) : Prop :=
  guardScratch a ∨ (0x4000 ≤ a ∧ a < 0x4800) ∨
    (ow = target ∧ (a = 0x2408 ∨ bgsEdgeDst sig ri d ≤ a ∧ a < sig + 16 * (R2a.Spec.bgsDepth ri + 1)))

def edgeMask (ri : Nat) (edges : Nat → Node129) : Nat → Word → Word
  | 0, acc => acc
  | d + 1, acc => edgeMask ri edges d (edgeTop acc ri d (edges d))

/-- Fold the owner tree and save the selected edge at every depth. -/
theorem bgsDepthFold (h : Hash) (tree : Word) (ri ow target leaf sig : Nat) (e : Nat → Nat)
    (seed : Node) (children : Nat → Node129)
    (hr : ri < 8) (ho : ow < 64) (htarget : target < 64) (hl : leaf < 2 ^ R2a.Spec.bgsDepth ri)
    (he : ∀ i < R2a.Spec.bgsDepth ri, e i ≤ R2a.Spec.bgsCAt ri i)
    (ha : sig % 8 = 0) (hb : sig + 112 ≤ 0x1000) :
    ∀ (d : Nat), d < R2a.Spec.bgsDepth ri → ∀ (s : MachineState), BgsDepthState tree ri ow d s →
    BgsOwnerMeta ri target leaf sig e s →
    NodeRow129 s 0x4000 (2 * 2 ^ d) (R2a.Spec.bgsOwnerNodeF h seed tree ri ow children (d + 1)) →
    let cost := bgsFoldCost ri (d + 1)
    let edges := bgsSavedEdge h seed tree ri ow leaf children e
    ∃ t c, Segment h s t c ∧ c.Fits cost.steps cost.cycles cost.blocks cost.calls ∧ t.pc = 0x18d8 ∧
      t.getReg .x8 = tree ∧ t.getReg .x9 = BitVec.ofNat 64 ri ∧ t.getReg .x18 = BitVec.ofNat 64 ow ∧
      t.getReg .x10 = 0x2000 ∧ t.getReg .x12 = 0x2200 ∧
      MemNode129 t 0x4000 (R2a.Spec.bgsOwnerNodeF h seed tree ri ow children 0 0) ∧
      (ow = target → (∀ j ≤ d, MemNode t (bgsEdgeDst sig ri j) (node129To128 (edges j))) ∧
        MemWord t 0x2408 (edgeMask ri edges (d + 1) (s.getMem 0x2408))) ∧
      Frame s t (depthFoldWrites ow target sig ri d) := by
  have hD := bgsDepth_le ri
  have weakenDepth (d : Nat) (a : Nat) (hw : depthWrites ow target sig ri d a) : depthFoldWrites ow target sig ri d a := by
    rcases hw with hw | hw | ⟨hw, hw'⟩
    · exact Or.inl hw
    · exact Or.inr (Or.inl hw)
    · refine Or.inr (Or.inr ⟨hw, ?_⟩)
      unfold guardWrites bgsEdgeDst at *
      omega
  intro d
  induction d with
  | zero =>
    intro hd s hs hm hrow
    obtain ⟨t, c, ht, hc, hp, htree, hri, how, hi, ho', hn, hsave, hf⟩ :=
      bgsDepth_steps h s tree ri ow target leaf sig ⟨0, hd.trans_le hD⟩ e seed children hs hm hrow
        hr ho htarget hd hl (he _ hd) ha hb
    refine ⟨t, c, ht, ?_, hp, htree, hri, how, hi, ho', hn 0 (by decide : 0 < 2 ^ 0), ?_, hf.weaken (weakenDepth 0)⟩
    · simpa only [bgsFoldCost, Cost.add, Nat.add_zero] using hc
    · intro hown
      have hh := hsave hown
      exact ⟨fun j hj => (Nat.eq_zero_of_le_zero hj).symm ▸ hh.node, hh.top⟩
  | succ d ih =>
    intro hd s hs hm hrow
    obtain ⟨u, ca, hu, hca, hp, _, _, _, _, _, hnodes, hsave, hf⟩ :=
      bgsDepth_steps h s tree ri ow target leaf sig ⟨d + 1, hd.trans_le hD⟩ e seed children hs hm hrow
        hr ho htarget hd hl (he _ hd) ha hb
    have huState : BgsDepthState tree ri ow d u := by
      simpa only [Fin.val_mk, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel] using hp
    dsimp only [Fin.val_mk] at hf hsave hnodes
    have hds := hd.le
    have huMeta := hm.preserved hf
      (by unfold depthWrites guardScratch guardWrites bgsEdgeDst; omega)
      (by unfold depthWrites guardScratch guardWrites bgsEdgeDst; omega)
      (by unfold depthWrites guardScratch guardWrites bgsEdgeDst; omega)
      (by unfold depthWrites guardScratch guardWrites bgsEdgeDst; omega)
      (fun a ha hb => by unfold depthWrites guardScratch guardWrites bgsEdgeDst; omega)
    have huRows : NodeRow129 u 0x4000 (2 * 2 ^ d) (R2a.Spec.bgsOwnerNodeF h seed tree ri ow children (d + 1)) := by
      intro j hj
      apply hnodes j
      rw [pow_succ, Nat.mul_comm]
      exact hj
    obtain ⟨t, cb, ht, hcb, hpc, htree, hri, how, hi, ho', hn, hsaved, hft⟩ :=
      ih (by omega) u huState huMeta huRows
    refine ⟨t, _, hu.trans ht, hca.add hcb, hpc, htree, hri, how, hi, ho', hn, ?_, ?_⟩
    · intro hown
      have hcur := hsave hown
      have hrest := hsaved hown
      refine ⟨?_, ?_⟩
      · intro j hj
        by_cases he' : j = d + 1
        · subst j
          have hAddr : bgsEdgeDst sig ri (d + 1) + 8 < 2 ^ 64 :=
            (show bgsEdgeDst sig ri (d + 1) + 8 < 0x1000 by unfold bgsEdgeDst; omega).trans (by decide)
          exact hft.node hAddr (by unfold depthFoldWrites guardScratch bgsEdgeDst; omega)
            (by unfold depthFoldWrites guardScratch bgsEdgeDst; omega) hcur.node
        · exact hrest.1 j (by omega)
      · have htop : u.getMem 0x2408 = _ := hcur.top
        rw [edgeMask]
        exact htop ▸ hrest.2
    · apply (hf.weaken (weakenDepth (d + 1))).trans (hft.weaken ?_)
      intro a hw
      rcases hw with hw | hw | ⟨hw, hw'⟩
      · exact Or.inl hw
      · exact Or.inr (Or.inl hw)
      · exact Or.inr (Or.inr ⟨hw, by unfold bgsEdgeDst at *; omega⟩)

shrincs_block bgsOwnersInit := pathRun {} Images.signImage 0x1480 2 0x147c SymState.init
shrincs_block bgsOwnerBranch := symRunAux {} (signSlice 0x1480 4) 0x1480 4 SymState.init
shrincs_block bgsOwnerLeafInit := pathRun {} Images.signImage 0x1494 2 0x1490 SymState.init
shrincs_block bgsOwnerLoad := pathRun {} Images.signImage 0x2254 6 0x18d8 SymState.init
shrincs_block bgsItem7Branch := symRunAux {} (signSlice 0x2254 1) 0x2254 1 SymState.init
shrincs_block bgsItem7Convert := pathRun {} Images.signImage 0x1480 18 0x2258 SymState.init
shrincs_block bgsItem7Skip := pathRun {} Images.signImage 0x1480 11 0x2274 SymState.init

structure BgsOwnerInput (h : Hash) (tree : Word) (ri ow count target leaf sig : Nat) (e : Nat → Nat)
    (seed : Node) (s : MachineState) : Prop where
  pc : s.pc = 0x1480
  treeReg : s.getReg .x8 = tree
  roundReg : s.getReg .x9 = BitVec.ofNat 64 ri
  ownerReg : s.getReg .x18 = BitVec.ofNat 64 ow
  inputBase : s.getReg .x10 = 0x2000
  outputBase : s.getReg .x12 = 0x2200
  ownerCount : MemWord s 0x2470 (BitVec.ofNat 64 count)
  leafCount : MemWord s 0x24b0 (BitVec.ofNat 64 (2 ^ R2a.Spec.bgsDepth ri))
  guardLimit : MemWord s 0x24c0 (BitVec.ofNat 64 (R2a.Spec.bgsCAt ri (R2a.Spec.bgsDepth ri)))
  metadata : BgsOwnerMeta ri target leaf sig e s
  seedMem : MemNode s 0 seed
  childRow : NodeRow129 s 0x3000 (2 ^ R2a.Spec.bgsDepth ri) (R2a.Spec.bgsNextRootsF h seed tree ri)

theorem bgsOwnerBranch_pc (s : MachineState) (ow count : Nat)
    (ho : s.getReg .x18 = BitVec.ofNat 64 ow) (hc : MemWord s 0x2470 (BitVec.ofNat 64 count))
    (hob : ow ≤ count) (hcb : count ≤ 64) :
    (bgsOwnerBranch.res.toState s).pc = if ow < count then 0x1490 else 0x190c := by
  change (if !BitVec.ult (s.getReg .x18) (s.getMem 0x2470) then (0x190c : Word) else 0x1490) = _
  have hb : count < 2 ^ 64 := hcb.trans_lt (by decide)
  rw [ho, show s.getMem 0x2470 = _ from hc]
  simp only [BitVec.ult, word_toNat_of_lt _ (hob.trans_lt hb), word_toNat_of_lt _ hb]
  split <;> simp_all

private theorem item7Branch_pc (s : MachineState) (ri : Nat)
    (hri : s.getReg .x9 = BitVec.ofNat 64 ri) (hr : ri < 8) :
    (bgsItem7Branch.res.toState s).pc = if ri = 0 then 0x2258 else 0x2274 := by
  change (if s.getReg .x9 != 0 then (0x2274 : Word) else 0x2258) = _
  rw [hri]
  by_cases hz : ri = 0
  · subst hz
    rfl
  · have hn : BitVec.ofNat 64 ri ≠ 0 := fun he => hz (by
      have hh := congrArg BitVec.toNat he
      rwa [word_toNat_of_lt _ (hr.trans (by decide))] at hh)
    rw [if_neg hz, show (BitVec.ofNat 64 ri != 0) = true from bne_iff_ne.mpr hn]
    rfl

private theorem ownerStoreAddr (s : MachineState) (ow : Nat)
    (hi : s.getReg .x18 = BitVec.ofNat 64 ow) (hb : ow < 64) (off : Nat) :
    (s.getReg .x18 <<< 5) + BitVec.ofNat 64 (0x3800 + off) = BitVec.ofNat 64 (0x3800 + 32 * ow + off) := by
  rw [hi, word_shiftNat, word_addNat]
  congr 1
  omega

/-- Store one owner root. Round zero stores the Merkle form of its chain-form root (item 7). -/
private theorem bgsOwnerStore_steps (h : Hash) (x : MachineState) (ri ow : Nat) (root : Node129)
    (hp : x.pc = 0x18d8) (hri : x.getReg .x9 = BitVec.ofNat 64 ri) (hr : ri < 8)
    (hi : x.getReg .x18 = BitVec.ofNat 64 ow) (hb : ow < 64) (hroot : MemNode129 x 0x4000 root) :
    ∃ t c, Segment h x t c ∧ c.Fits 23 23 0 0 ∧ t.pc = 0x1480 ∧
      MemNode129 t (0x3800 + 32 * ow) (ownerStoredRoot ri root) ∧
      Frame x t (fun a => a = 0x3800 + 32 * ow ∨ a = 0x3800 + 32 * ow + 8 ∨ a = 0x3800 + 32 * ow + 16) ∧
      t.getReg .x8 = x.getReg .x8 ∧ t.getReg .x9 = x.getReg .x9 ∧
      t.getReg .x18 = BitVec.ofNat 64 (ow + 1) ∧ t.getReg .x10 = x.getReg .x10 ∧ t.getReg .x12 = x.getReg .x12 := by
  let dst := 0x3800 + 32 * ow
  let u := bgsOwnerLoad.res.toState x
  have hu := Segment.ordinary h (blockSteps bgsOwnerLoad hp trivial)
  let v := bgsItem7Branch.res.toState u
  have hupc : u.pc = 0x2254 := rfl
  have huv := Segment.ordinary h (signBlockSteps bgsItem7Branch (s := u)
    (signSlice_code (by decide) (by decide) (by decide)) (hupc ▸ SymState.init_toState u) trivial)
  have hvpc := item7Branch_pc u ri hri hr
  have h0 : (x.getReg .x18 <<< 5) + 0x3800 = BitVec.ofNat 64 dst := ownerStoreAddr x ow hi hb 0
  have h8 : (x.getReg .x18 <<< 5) + 0x3808 = BitVec.ofNat 64 (dst + 8) := ownerStoreAddr x ow hi hb 8
  have h16 : (x.getReg .x18 <<< 5) + 0x3810 = BitVec.ofNat 64 (dst + 16) := ownerStoreAddr x ow hi hb 16
  have hlim : dst + 24 ≤ 0x4000 := by unfold dst; omega
  have hmod : dst % 8 = 0 := by unfold dst; omega
  have hval : accessValid (BitVec.ofNat 64 (dst + 16)) 8 = true ∧
      accessValid (BitVec.ofNat 64 (dst + 8)) 8 = true ∧ accessValid (BitVec.ofNat 64 dst) 8 = true :=
    ⟨word_access (hlim.trans (by decide)) (by omega),
      word_access ((show dst + 16 ≤ 0x4000 by omega).trans (by decide)) (by omega),
      word_access ((show dst + 8 ≤ 0x4000 by omega).trans (by decide)) hmod⟩
  have hdst : dst + 16 < 2 ^ 64 := (show dst + 16 < 0x4000 by omega).trans (by decide)
  have hinc : x.getReg .x18 + 1 = BitVec.ofNat 64 (ow + 1) := by rw [hi]; exact word_addNat ow 1
  by_cases hz : ri = 0
  · have hvp : v.pc = 0x2258 := hvpc.trans (if_pos hz)
    let t := bgsItem7Convert.res.toState v
    have hobl : bgsItem7Convert.res.obligs v := by
      change accessValid ((x.getReg .x18 <<< 5) + 0x3810) 8 = true ∧
        accessValid ((x.getReg .x18 <<< 5) + 0x3808) 8 = true ∧ accessValid ((x.getReg .x18 <<< 5) + 0x3800) 8 = true
      rw [h16, h8, h0]
      exact hval
    have hvt := Segment.ordinary h (blockSteps bgsItem7Convert hvp hobl)
    have hst := nodeStore129 (s := x) (t := t) (n := ownerStoredRoot ri root) hdst (by
      intro a
      change (if a = (x.getReg .x18 <<< 5) + 0x3810 then x.getMem 0x4010
        else if a = (x.getReg .x18 <<< 5) + 0x3808 then item7Hi (x.getMem 0x4008) (x.getMem 0x4010)
        else if a = (x.getReg .x18 <<< 5) + 0x3800 then x.getMem 0x4000 else x.getMem a) = _
      rw [h16, h8, h0, show x.getMem 0x4000 = _ from hroot.1, show x.getMem 0x4008 = _ from hroot.2.1,
        show x.getMem 0x4010 = _ from hroot.2.2, item7Helper_hi, ownerStoredRoot, if_pos hz]
      try rfl)
    exact ⟨t, _, (hu.trans huv).trans hvt, by decide, rfl, hst.1, hst.2, rfl, rfl, hinc, rfl, rfl⟩
  · have hvp : v.pc = 0x2274 := hvpc.trans (if_neg hz)
    let t := bgsItem7Skip.res.toState v
    have hobl : bgsItem7Skip.res.obligs v := by
      change accessValid ((x.getReg .x18 <<< 5) + 0x3810) 8 = true ∧
        accessValid ((x.getReg .x18 <<< 5) + 0x3808) 8 = true ∧ accessValid ((x.getReg .x18 <<< 5) + 0x3800) 8 = true
      rw [h16, h8, h0]
      exact hval
    have hvt := Segment.ordinary h (blockSteps bgsItem7Skip hvp hobl)
    have hst := nodeStore129 (s := x) (t := t) (n := ownerStoredRoot ri root) hdst (by
      intro a
      change (if a = (x.getReg .x18 <<< 5) + 0x3810 then x.getMem 0x4010
        else if a = (x.getReg .x18 <<< 5) + 0x3808 then x.getMem 0x4008
        else if a = (x.getReg .x18 <<< 5) + 0x3800 then x.getMem 0x4000 else x.getMem a) = _
      rw [h16, h8, h0, show x.getMem 0x4000 = _ from hroot.1, show x.getMem 0x4008 = _ from hroot.2.1,
        show x.getMem 0x4010 = _ from hroot.2.2, ownerStoredRoot, if_neg hz]
      try rfl)
    exact ⟨t, _, (hu.trans huv).trans hvt, by decide, rfl, hst.1, hst.2, rfl, rfl, hinc, rfl, rfl⟩

def bgsOwnerWrites (ri sig ow target a : Nat) : Prop :=
  guardScratch a ∨ (0x4000 ≤ a ∧ a < 0x4800) ∨ (ow = target ∧ (a = 0x2408 ∨ sig ≤ a ∧ a < sig + 16 * (R2a.Spec.bgsDepth ri + 1))) ∨
    a = 0x3800 + 32 * ow ∨ a = 0x3800 + 32 * ow + 8 ∨ a = 0x3800 + 32 * ow + 16

def bgsOwnerCost (ri : Nat) : Cost :=
  let n := 2 ^ R2a.Spec.bgsDepth ri
  let limit := R2a.Spec.bgsCAt ri (R2a.Spec.bgsDepth ri)
  let f := bgsFoldCost ri (R2a.Spec.bgsDepth ri)
  let hashes := (limit + 2) * n
  ⟨(122 + 56 * limit) * n + 35 + f.steps,
    (389 + 191 * limit) * n + 35 + f.cycles, hashes + f.blocks, hashes + f.calls⟩

def bgsSavedGuard (h : Hash) (seed : Node) (tree : Word) (ri ow leaf : Nat) (e : Nat → Nat) : Node129 :=
  R2a.Spec.bgsGuardChainF h ri ow leaf tree (R2a.Spec.bgsSkLeafF h seed tree ri ow leaf) 0
    (R2a.Spec.bgsCAt ri (R2a.Spec.bgsDepth ri) - e (R2a.Spec.bgsDepth ri))

structure BgsOwnerSaved (s : MachineState) (sig ri : Nat) (acc : Word) (g : Node129) (edges : Nat → Node129) : Prop where
  guard : MemNode s sig (node129To128 g)
  edge : ∀ j < R2a.Spec.bgsDepth ri, MemNode s (bgsEdgeDst sig ri j) (node129To128 (edges j))
  top : MemWord s 0x2408 (edgeMask ri edges (R2a.Spec.bgsDepth ri) (guardTop acc ri g))

set_option maxRecDepth 8192 in
/-- Build and store one owner root, saving the signature nodes for the selected owner. -/
theorem bgsOwner_steps (h : Hash) (s : MachineState) (tree : Word)
    (ri ow count target leaf sig : Nat) (e : Nat → Nat) (seed : Node)
    (hs : BgsOwnerInput h tree ri ow count target leaf sig e seed s)
    (hr : ri < 8) (ho : ow < count) (hcount : count ≤ 64) (htarget : target < 64)
    (hl : leaf < 2 ^ R2a.Spec.bgsDepth ri) (he : ∀ j ≤ R2a.Spec.bgsDepth ri, e j ≤ R2a.Spec.bgsCAt ri j)
    (ha : sig % 8 = 0) (hmin : 16 ≤ sig) (hb : sig + 112 ≤ 0x1000) :
    let cost := bgsOwnerCost ri
    let g := bgsSavedGuard h seed tree ri ow leaf e
    let edges := bgsSavedEdge h seed tree ri ow leaf (R2a.Spec.bgsNextRootsF h seed tree ri) e
    ∃ t c, Segment h s t c ∧ c.Fits cost.steps cost.cycles cost.blocks cost.calls ∧
      BgsOwnerInput h tree ri (ow + 1) count target leaf sig e seed t ∧
      MemNode129 t (0x3800 + 32 * ow) (ownerStoredRoot ri (R2a.Spec.bgsRoundRootF h seed tree ri ow)) ∧
      (ow = target → BgsOwnerSaved t sig ri (s.getMem 0x2408) g edges) ∧ Frame s t (bgsOwnerWrites ri sig ow target) := by
  let child := R2a.Spec.bgsNextRootsF h seed tree ri
  let a := bgsOwnerBranch.res.toState s
  let u := bgsOwnerLeafInit.res.toState a
  let d := R2a.Spec.bgsDepth ri - 1
  have hd := bgsDepth_pos ri
  have hD := bgsDepth_le ri
  have hadd : d + 1 = R2a.Spec.bgsDepth ri := Nat.sub_add_cancel hd
  have hapc := (bgsOwnerBranch_pc s ow count hs.ownerReg hs.ownerCount ho.le hcount).trans (if_pos ho)
  have haSeg := Segment.ordinary h (signBlockSteps bgsOwnerBranch (s := s)
    (signSlice_code (by decide) (by decide) (by decide)) (hs.pc ▸ SymState.init_toState s) trivial)
  have hsu : Segment h s u ⟨5, 5, 0, 0⟩ := haSeg.trans (Segment.ordinary h (blockSteps bgsOwnerLeafInit hapc trivial))
  have hm : BgsLeafMeta target leaf (R2a.Spec.bgsCAt ri (R2a.Spec.bgsDepth ri)) (e (R2a.Spec.bgsDepth ri)) sig u :=
    ⟨hs.metadata.targetMem, hs.metadata.leafMem, hs.guardLimit,
      by
        have hmem := hs.metadata.exponents (R2a.Spec.bgsDepth ri) le_rfl
        rw [bgsExponentAddr, if_pos rfl] at hmem
        exact hmem, hs.metadata.sigMem⟩
  have hready : BgsOwnerLeavesReady tree ri ow 0 (2 ^ R2a.Spec.bgsDepth ri) u :=
    ⟨rfl, ⟨hs.treeReg, hs.roundReg, hs.ownerReg, rfl, hs.inputBase, hs.outputBase⟩, hs.leafCount⟩
  have hob := ho.trans_le hcount
  obtain ⟨v, cv, huv, hcv, hvpc, hvreg, hrow, hguard, hfv⟩ :=
    bgsOwnerLeaves h u tree ri ow target leaf (e (R2a.Spec.bgsDepth ri)) sig seed child hready hm
      ⟨hs.seedMem.1, hs.seedMem.2⟩ (fun j hj => ⟨(hs.childRow j hj).1, (hs.childRow j hj).2⟩)
      hr hob htarget hl (he _ le_rfl) ha hmin (by omega)
  let w := bgsFirstDepth.res.toState v
  have hvw : Segment h v w ⟨1, 1, 0, 0⟩ := Segment.ordinary h (hashBasesSteps bgsFirstDepth hvpc hvreg.inputBase hvreg.outputBase trivial)
  have hmu : BgsOwnerMeta ri target leaf sig e u :=
    ⟨hs.metadata.targetMem, hs.metadata.leafMem, hs.metadata.sigMem, hs.metadata.maxDepth, hs.metadata.exponents⟩
  have hmv := hmu.preserved hfv (by unfold bgsLeavesWrites guardScratch guardWrites; omega)
    (by unfold bgsLeavesWrites guardScratch guardWrites; omega)
    (by unfold bgsLeavesWrites guardScratch guardWrites; omega)
    (by unfold bgsLeavesWrites guardScratch guardWrites; omega)
    (fun a ha hb => by unfold bgsLeavesWrites guardScratch guardWrites; omega)
  have hw : BgsDepthState tree ri ow d w :=
    ⟨rfl, hvreg.treeReg, hvreg.roundReg, hvreg.ownerReg, hmv.maxDepth, rfl, rfl⟩
  have hwrow : NodeRow129 w 0x4000 (2 * 2 ^ d) (R2a.Spec.bgsOwnerNodeF h seed tree ri ow child (d + 1)) := by
    have hp : 2 * 2 ^ d = 2 ^ R2a.Spec.bgsDepth ri := by rw [← hadd, pow_succ, Nat.mul_comm]
    rw [hp, hadd]
    intro j hj
    exact ⟨(hrow j hj).1, (hrow j hj).2⟩
  obtain ⟨x, cx, hwx, hcx, hxpc, htree, hri, how, hi, ho', hroot, hedges, hfx⟩ :=
    bgsDepthFold h tree ri ow target leaf sig e seed child hr hob htarget hl (fun j hj => he j hj.le) ha hb
      d (by omega) w hw ⟨hmv.targetMem, hmv.leafMem, hmv.sigMem, hmv.maxDepth, hmv.exponents⟩ hwrow
  have hroot' : MemNode129 x 0x4000 (R2a.Spec.bgsRoundRootF h seed tree ri ow) := by rw [R2a.Spec.bgsRoundRootF_eq]; exact hroot
  obtain ⟨t, cs, hxt, hcs, htpc, hstore, hft, ht8, ht9, ht18, ht31, ht3⟩ :=
    bgsOwnerStore_steps h x ri ow _ hxpc hri hr how hob hroot'
  have hf : Frame s t (bgsOwnerWrites ri sig ow target) := by
    apply ((hfv.weaken ?_).trans (hfx.weaken ?_)).trans (hft.weaken ?_)
    · intro a ha'
      unfold bgsLeavesWrites guardWrites bgsOwnerWrites at *
      omega
    · intro a ha'
      unfold depthFoldWrites bgsOwnerWrites bgsEdgeDst at *
      omega
    · exact fun _ ha' => Or.inr (Or.inr (Or.inr ha'))
  have hmFinal := hs.metadata.preserved hf (by unfold bgsOwnerWrites guardScratch; omega)
    (by unfold bgsOwnerWrites guardScratch; omega) (by unfold bgsOwnerWrites guardScratch; omega)
    (by unfold bgsOwnerWrites guardScratch; omega) (fun a ha hb => by unfold bgsOwnerWrites guardScratch; omega)
  have howner : t.getReg .x18 = BitVec.ofNat 64 (ow + 1) := ht18
  have keep (a : Nat) (hb' : a < 2 ^ 64) (hn : ¬ bgsOwnerWrites ri sig ow target a) (z : Word)
      (hm : MemWord s a z) : MemWord t a z := (hf _ hb' hn).trans hm
  have hk : MemNode t 0 seed := hf.node (by decide) (by unfold bgsOwnerWrites guardScratch; omega)
    (by unfold bgsOwnerWrites guardScratch; omega) hs.seedMem
  refine ⟨t, _, (((hsu.trans huv).trans hvw).trans hwx).trans hxt, ?_,
    ⟨htpc, ht8.trans htree, ht9.trans hri, howner, ht31.trans hi, ht3.trans ho',
      keep _ (by decide) (by unfold bgsOwnerWrites guardScratch; omega) _ hs.ownerCount,
      keep _ (by decide) (by unfold bgsOwnerWrites guardScratch; omega) _ hs.leafCount,
      keep _ (by decide) (by unfold bgsOwnerWrites guardScratch; omega) _ hs.guardLimit, hmFinal, hk, ?_⟩,
    hstore, ?_, hf⟩
  · rw [hadd] at hcx
    obtain ⟨h0, h1, h2, h3⟩ := hcv
    obtain ⟨h4, h5, h6, h7⟩ := hcx
    obtain ⟨h8, h9, h10, h11⟩ := hcs
    exact ⟨by dsimp only [bgsOwnerCost, Cost.add] at *; omega,
      by dsimp only [bgsOwnerCost, Cost.add] at *; omega,
      by simp only [Cost.add, bgsOwnerCost, Nat.zero_add, Nat.add_zero, h2, h6, h10],
      by simp only [Cost.add, bgsOwnerCost, Nat.zero_add, Nat.add_zero, h3, h7, h11]⟩
  · intro j hj
    have hn' : 2 ^ R2a.Spec.bgsDepth ri ≤ 64 := Nat.pow_le_pow_right (by decide) hD
    have hj' : 0x3000 + 32 * j + 16 < 0x3800 := by omega
    exact hf.node129 (hj'.trans (by decide)) (by unfold bgsOwnerWrites guardScratch; omega)
      (by unfold bgsOwnerWrites guardScratch; omega) (by unfold bgsOwnerWrites guardScratch; omega) (hs.childRow j hj)
  · intro hsel
    have hg := hguard hsel
    have hs' := hedges hsel
    have hda : sig + 8 < 2 ^ 64 := (show sig + 8 < 0x1000 by omega).trans (by decide)
    have hdp : d < R2a.Spec.bgsDepth ri := by omega
    refine ⟨hft.node hda (by omega) (by omega) (hfx.node hda
      (by unfold depthFoldWrites guardScratch bgsEdgeDst; omega)
      (by unfold depthFoldWrites guardScratch bgsEdgeDst; omega) hg.node), ?_, ?_⟩
    · intro j hj
      have hdst : bgsEdgeDst sig ri j + 8 < 0x1000 := by unfold bgsEdgeDst; omega
      exact hft.node (hdst.trans (by decide)) (by omega) (by omega) (hs'.1 _ (by omega))
    · have hM : w.getMem 0x2408 = guardTop (s.getMem 0x2408) ri (bgsSavedGuard h seed tree ri ow leaf e) := hg.top
      have hh := (hft 0x2408 (by decide) (by omega)).trans hs'.2
      rwa [hadd, hM] at hh

end ShrincsGolfCandidate.V3.SignBgsRefinement
