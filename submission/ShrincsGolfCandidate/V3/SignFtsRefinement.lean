import ShrincsGolfCandidate.V3.SignCommon
import ShrincsGolfCandidate.V3.RvCommon

set_option Elab.async false

namespace ShrincsGolfCandidate.V3.SignFtsRefinement
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp Rv SignCommon Requests BgsCode

/-- R2a H_MSG gate. The B1 delta, tree cap, and counter bound stay in `V3.BgsCode`. -/
def r2aDelta : Nat := 182018
def r2aIndex : Nat := 448
def r2aGm : Nat := 2 ^ 24 - 1

/-- Same four checks as `BgsCode.hmsgAccept`, with the R2a delta and top-tree cap. -/
def r2aAccept (ans : BitVec 256) : Bool :=
  let w0 := ans.extractLsb' 0 64
  let w2 := ans.extractLsb' 128 64
  let w3 := ans.extractLsb' 192 64
  decide ((w0.toNat % 2 ^ 32) < r2aDelta) &&
  decide (((w0.toNat / 2 ^ 32) % 512) < r2aIndex) &&
  decide ((w2.toNat % 2 ^ 52) < BGS_N6_4) &&
  decide ((w3.toNat % 2 ^ 51) < BGS_N6_3_N5)

/-- Low 112 bits of an answer. The second word keeps 48 bits. -/
def saltNode (ans : BitVec 256) : Node :=
  (ans.extractLsb' 0 64, (ans.extractLsb' 64 64 <<< (16 : Nat)) >>> (16 : Nat))

/-- Bits 112..128 of an answer: the 17 further salt bits, hashed in the counter field of `H_MSG`. -/
def saltCtr (ans : BitVec 256) : Nat := (ans.extractLsb' 112 17).toNat

theorem saltCtr_lt (ans : BitVec 256) : saltCtr ans < 2 ^ 17 := (ans.extractLsb' 112 17).isLt

/-- Search position `i` folded into the low salt word. -/
def foldSalt (r : Node) (i : Nat) : Node := (r.1 ^^^ BitVec.ofNat 64 i, r.2)

/-- The signer's digest search: position `i` asks `H_MSG` under the salt `foldSalt r i`, with the same
counter field `f` at every position. -/
def r2aFindFts (h : Hash) (r : Node) (f : Nat) (msg : Message) : Option Nat :=
  Spec.findCtrAux (fun i => r2aAccept (h (reqHMsg f (foldSalt r i) msg))) (r2aGm + 1) 0

shrincs_block prfMsgSetup := pathRun {} Images.signImage 0 32 0x1000 SymState.init
shrincs_block ftsSetup := pathRun {} Images.signImage 0x10c8 40 0x1070 hashBases

structure FtsReady (r : Node) (f : Nat) (msg : Message) (ctr : Nat) (s : MachineState) : Prop where
  pc : s.pc = 0x10c8
  inputBase : s.getReg .x10 = 0x2000
  outputBase : s.getReg .x12 = 0x2200
  randLo : s.getReg .x8 = r.1
  randHi : s.getReg .x9 = r.2
  counter : s.getReg .x18 = BitVec.ofNat 64 ctr
  delta : s.getReg .x19 = BitVec.ofNat 64 r2aDelta
  codewordLimit2 : s.getReg .x20 = BitVec.ofNat 64 BGS_N6_4
  codewordLimit3 : s.getReg .x21 = BitVec.ofNat 64 BGS_N6_3_N5
  counterLimit : s.getReg .x22 = BitVec.ofNat 64 r2aGm
  indexLimit : s.getReg .x23 = BitVec.ofNat 64 r2aIndex
  msg0 : MemWord s 48 (msg.extractLsb' 0 64)
  msg1 : MemWord s 56 (msg.extractLsb' 64 64)
  msg2 : MemWord s 64 (msg.extractLsb' 128 64)
  msg3 : MemWord s 72 (msg.extractLsb' 192 64)
  header : s.getReg .x24 = w0HMsg f

private theorem prfMsgSetup_words (s : MachineState) (i : Fin 8) :
    MemWord (prfMsgSetup.res.toState s) (0x2000 + 8 * i.val)
      (![2, 0, s.getMem 16, s.getMem 24, s.getMem 48, s.getMem 56,
        s.getMem 64, s.getMem 72] i) := by
  fin_cases i <;> rfl

private theorem prfMsgSetup_hash (h : Hash) (s : MachineState) (sk : SecretKey) (msg : Message)
    (hprf : MemNode s 16 (Spec.skPrfOf sk))
    (hm₀ : MemWord s 48 (msg.extractLsb' 0 64))
    (hm₁ : MemWord s 56 (msg.extractLsb' 64 64))
    (hm₂ : MemWord s 64 (msg.extractLsb' 128 64))
    (hm₃ : MemWord s 72 (msg.extractLsb' 192 64)) :
    Segment h (prfMsgSetup.res.toState s)
      (writeHash (prfMsgSetup.res.toState s) (h (reqPrfMsg (Spec.skPrfOf sk) msg)))
      ⟨1, 130, 1, 1⟩ := by
  apply Segment.hash h (blocks_ecall prfMsgSetup s trivial rfl) (by rfl)
  · exact hashArgumentsValid_one (by rfl) (by rfl) (by rfl : _ = 0x2200#64)
      (by decide) (by decide)
  · apply hashInput_one (a := 0x2000) (by rfl) (by rfl) (by decide) (by decide)
    intro i
    have hh := prfMsgSetup_words s i
    obtain ⟨hsk₀, hsk₁⟩ := hprf
    change s.getMem 16 = _ at hsk₀
    change s.getMem 24 = _ at hsk₁
    change s.getMem 48 = _ at hm₀
    change s.getMem 56 = _ at hm₁
    change s.getMem 64 = _ at hm₂
    change s.getMem 72 = _ at hm₃
    rw [hsk₀, hsk₁, hm₀, hm₁, hm₂, hm₃] at hh
    exact hh

def signRand (h : Hash) (sk : SecretKey) (msg : Message) : Node :=
  saltNode (h (reqPrfMsg (Spec.skPrfOf sk) msg))

/-- The counter field of the signer's `H_MSG` requests: 17 more bits of the PRF reply. -/
def signCtr (h : Hash) (sk : SecretKey) (msg : Message) : Nat :=
  saltCtr (h (reqPrfMsg (Spec.skPrfOf sk) msg))

theorem signCtr_lt (h : Hash) (sk : SecretKey) (msg : Message) : signCtr h sk msg < 2 ^ 17 := saltCtr_lt _

private theorem ftsCounter_bound {ctr : Nat} (hc : ctr ≤ r2aGm) : ctr < 2 ^ 24 := by
  exact Nat.lt_of_le_of_lt hc (by decide)

private theorem ftsHeader_eq (ctr : Nat) (hc : ctr ≤ r2aGm) :
    (BitVec.ofNat 64 ctr <<< 8) ||| 3 = w0HMsg ctr := by
  have hn := ftsCounter_bound hc
  have hn25 : ctr < 2 ^ 25 := hn.trans (by decide)
  have h64 : ctr < 2 ^ 64 := hn.trans (by decide)
  have hshift : ctr * 2 ^ 8 < 2 ^ 64 :=
    (Nat.mul_lt_mul_of_pos_right hn (by decide : 0 < 2 ^ 8)).trans (by decide)
  have hw := headerField_toNat 3 (BitVec.ofNat 64 ctr) 8 (by decide)
    (by rwa [word_toNat_of_lt _ h64])
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.or_comm, hw, word_toNat_of_lt _ h64, w0HMsg, Nat.mod_eq_of_lt hn25,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
      have hh := Nat.mul_lt_mul_of_pos_right hn (by decide : 0 < 2 ^ 8)
      rw [Nat.mul_comm (2 ^ 8) ctr]
      exact Nat.lt_trans (Nat.add_lt_add_left hh 3) (by decide))]
  rw [Nat.mul_comm ctr]
  rfl

/-- The salt bits as the setup stub assembles them: the top 16 bits of reply word 1 and bit 0 of word 2. -/
private theorem saltCtr_word (a : BitVec 256) :
    (a.extractLsb' 64 64 >>> 48) ||| ((a.extractLsb' 128 64 &&& 1) <<< 16) = BitVec.ofNat 64 (saltCtr a) := by
  unfold saltCtr
  rw [BitVec.ofNat_toNat]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  have one (k : Nat) : (1 : BitVec 64).getLsbD k = decide (k = 0) := by
    by_cases hk : k = 0
    · subst hk; rfl
    · simp [BitVec.getLsbD_one, hk]
  rw [one]
  by_cases h16 : i < 16
  · simp [h16, show 48 + i < 64 by omega, show 64 + (48 + i) = 112 + i by omega, show i < 17 by omega]
  · by_cases he : i = 16
    · subst he
      simp
    · simp [h16, show ¬ (48 + i < 64) by omega, show ¬ (i - 16 = 0) by omega, show ¬ (i < 17) by omega]

/-- The constant request header the setup stub leaves in `s8`. -/
theorem header_word (a : BitVec 256) :
    (((a.extractLsb' 64 64 >>> 48) ||| ((a.extractLsb' 128 64 &&& 1) <<< 16)) <<< 8) ||| 3 =
      w0HMsg (saltCtr a) := by
  rw [saltCtr_word, ftsHeader_eq _ ((saltCtr_lt a).le.trans (by decide))]

/-- The salt bits read back from the header. -/
theorem header_shift (f : Nat) (hf : f < 2 ^ 17) : w0HMsg f >>> 8 = BitVec.ofNat 64 f := by
  apply BitVec.eq_of_toNat_eq
  have h25 : f % 2 ^ 25 = f := Nat.mod_eq_of_lt (hf.trans (by decide))
  have hw : (w0HMsg f).toNat = 3 + 2 ^ 8 * f := by
    rw [w0HMsg, h25, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_ushiftRight, hw, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (hf.trans (by decide))]
  omega

theorem signEntry (h : Hash) (sk : SecretKey) (msg : Message) :
    ∃ t, Segment h (initialState Images.submission .sign (sk, msg)) t
      ⟨prfMsgSetup.res.steps + 1 + ftsSetup.res.steps,
       prfMsgSetup.res.cycles + 130 + ftsSetup.res.cycles, 1, 1⟩ ∧
      FtsReady (signRand h sk msg) (signCtr h sk msg) msg 0 t ∧
      MemNode t 128 (signRand h sk msg) ∧ MemNode t 0 (Spec.skSeedOf sk) ∧
      (∀ i : Fin 5, MemWord t (0x2408 + 8 * i.val) 0) := by
  let s := initialState Images.submission .sign (sk, msg)
  let pre := prfMsgSetup.res.toState s
  let answer := h (reqPrfMsg (Spec.skPrfOf sk) msg)
  let post := writeHash pre answer
  let t := ftsSetup.res.toState post
  obtain ⟨hp, hseed, hprf, hm₀, hm₁, hm₂, hm₃⟩ := initialSignInput sk msg
  have hs := Segment.ordinary h (blockSteps prfMsgSetup hp trivial)
  have hh := prfMsgSetup_hash h s sk msg hprf hm₀ hm₁ hm₂ hm₃
  have ha := Segment.ordinary h (hashBasesSteps ftsSetup (s := post) (by rfl) (by rfl) (by rfl) trivial)
  refine ⟨t, (hs.trans hh).trans ha, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨rfl, rfl⟩, ⟨?_, ?_⟩, ?_⟩
  · exact hm₀
  · exact hm₁
  · exact hm₂
  · exact hm₃
  · exact header_word answer
  · exact hseed.1
  · exact hseed.2
  · intro i; fin_cases i <;> rfl

shrincs_block ftsRequest := pathRun {} Images.signImage 0 20 0x10c8 hashBases
private def digestBase : SymState :=
  { SymState.init with regs := RegFile.init.set .x6 (.c 0x2220) }
shrincs_block ftsRestore := symRunAux {} (signSlice 0x1110 2) 0x1110 2 (RvCommon.pin SymState.init .x12 0x2220)
shrincs_block ftsTestLow := symRunAux {} (signSlice 0x1118 4) 0x1118 4 digestBase

private theorem digestBase_toState (s : MachineState) (pc : Word)
    (hp : s.pc = pc) (hreg : s.getReg .x6 = 0x2220) : digestBase.toState s pc = s := by
  rw [← hp]
  apply MachineState.ext' <;> try rfl
  funext r
  cases r
  all_goals first | rfl | exact hreg.symm

shrincs_block ftsTestIndex := symRunAux {} (signSlice 0x1128 3) 0x1128 3 SymState.init
shrincs_block ftsTestW2 := symRunAux {} (signSlice 0x1134 4) 0x1134 4 digestBase
shrincs_block ftsTestW3 := symRunAux {} (signSlice 0x1144 4) 0x1144 4 digestBase
shrincs_block ftsAtLimit := symRunAux {} (signSlice 0x1154 1) 0x1154 1 SymState.init
shrincs_block ftsIncrement := pathRun {} Images.signImage 0x10c8 3 0x115c SymState.init

private theorem ftsRequest_words (s : MachineState) (i : Fin 8) :
    MemWord (ftsRequest.res.toState s) (0x2000 + 8 * i.val)
      (![s.getReg .x24, 0, s.getReg .x8 ^^^ s.getReg .x18, s.getReg .x9,
        s.getMem 48, s.getMem 56, s.getMem 64, s.getMem 72] i) := by
  fin_cases i <;> rfl

private abbrev ftsScratch (a : Nat) : Prop := 0x2000 ≤ a ∧ a < 0x2240

private theorem ftsRequest_frame (s : MachineState) : Frame s (ftsRequest.res.toState s) ftsScratch := by
  intro a ha hout
  apply Result.toState_getMem_frame
  intro p hp he
  have hmem : p.1.eval s ∈ ftsRequest.res.st.mem.map (fun d => d.1.eval s) :=
    List.mem_map.mpr ⟨p, hp, rfl⟩
  change p.1.eval s ∈ ([0x2038, 0x2030, 0x2028, 0x2020, 0x2018, 0x2010, 0x2008, 0x2000] : List Word)
    at hmem
  rw [← he] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  apply hout
  rw [← word_toNat_of_lt _ ha]
  rcases hmem with h | h | h | h | h | h | h | h <;> rw [h] <;> decide

private theorem ftsHash_frame (s : MachineState) (answer : BitVec 256)
    (h : s.getReg .x12 = 0x2220) : Frame s (writeHash s answer) ftsScratch := by
  intro a ha hout
  rw [writeHash_getMem, h]
  have outside : ∀ b : Word, 0x2000 ≤ b.toNat → b.toNat < 0x2240 →
      BitVec.ofNat 64 a ≠ b := by
    intro b hlo hhi he
    apply hout
    rw [← word_toNat_of_lt _ ha, he]
    exact ⟨hlo, hhi⟩
  rw [if_neg (outside _ (by decide) (by decide)), if_neg (outside _ (by decide) (by decide)),
    if_neg (outside _ (by decide) (by decide)), if_neg (outside _ (by decide) (by decide))]

/-- Words returned by H_MSG, kept in its dedicated output buffer. -/
structure FtsDigest (s : MachineState) (d : BitVec 256) : Prop where
  word0 : MemWord s 0x2220 (d.extractLsb' 0 64)
  word1 : MemWord s 0x2228 (d.extractLsb' 64 64)
  word2 : MemWord s 0x2230 (d.extractLsb' 128 64)
  word3 : MemWord s 0x2238 (d.extractLsb' 192 64)

private theorem ftsRequest_hash (h : Hash) (s : MachineState) (r : Node) (f : Nat) (msg : Message) (ctr : Nat)
    (hs : FtsReady r f msg ctr s) :
    Segment h (ftsRequest.res.toState s)
      (writeHash (ftsRequest.res.toState s) (h (reqHMsg f (foldSalt r ctr) msg))) ⟨1, 130, 1, 1⟩ := by
  apply Segment.hash h (blocks_ecall ftsRequest s trivial rfl) (by rfl)
  · exact hashArgumentsValid_one (by rfl) (by rfl) (by rfl : _ = 0x2220#64)
      (by decide) (by decide)
  · apply hashInput_one (a := 0x2000) (by rfl) (by rfl) (by decide) (by decide)
    intro i
    have hh := ftsRequest_words s i
    have hm₀ : s.getMem 48 = msg.extractLsb' 0 64 := hs.msg0
    have hm₁ : s.getMem 56 = msg.extractLsb' 64 64 := hs.msg1
    have hm₂ : s.getMem 64 = msg.extractLsb' 128 64 := hs.msg2
    have hm₃ : s.getMem 72 = msg.extractLsb' 192 64 := hs.msg3
    rw [hs.header, hs.counter, hs.randLo, hs.randHi, hm₀, hm₁, hm₂, hm₃] at hh
    exact hh

private structure FtsPreserved (s t : MachineState) : Prop where
  inputBase : t.getReg .x10 = s.getReg .x10
  outputBase : t.getReg .x12 = s.getReg .x12
  randLo : t.getReg .x8 = s.getReg .x8
  randHi : t.getReg .x9 = s.getReg .x9
  delta : t.getReg .x19 = s.getReg .x19
  codewordLimit2 : t.getReg .x20 = s.getReg .x20
  codewordLimit3 : t.getReg .x21 = s.getReg .x21
  counterLimit : t.getReg .x22 = s.getReg .x22
  indexLimit : t.getReg .x23 = s.getReg .x23
  header : t.getReg .x24 = s.getReg .x24
  outside : Frame s t ftsScratch

private theorem FtsPreserved.trans {s t u : MachineState}
    (h : FtsPreserved s t) (h' : FtsPreserved t u) : FtsPreserved s u :=
  ⟨h'.inputBase.trans h.inputBase, h'.outputBase.trans h.outputBase,
    h'.randLo.trans h.randLo, h'.randHi.trans h.randHi, h'.delta.trans h.delta,
    h'.codewordLimit2.trans h.codewordLimit2, h'.codewordLimit3.trans h.codewordLimit3,
    h'.counterLimit.trans h.counterLimit, h'.indexLimit.trans h.indexLimit,
    h'.header.trans h.header, h.outside.trans h'.outside⟩

private theorem FtsPreserved.ready {r : Node} {f : Nat} {msg : Message} {i j : Nat} {s t : MachineState}
    (hs : FtsReady r f msg i s) (h : FtsPreserved s t)
    (hp : t.pc = 0x10c8) (hc : t.getReg .x18 = BitVec.ofNat 64 j) :
    FtsReady r f msg j t := by
  refine ⟨hp, h.inputBase.trans hs.inputBase, h.outputBase.trans hs.outputBase,
    h.randLo.trans hs.randLo, h.randHi.trans hs.randHi, hc, h.delta.trans hs.delta,
    h.codewordLimit2.trans hs.codewordLimit2, h.codewordLimit3.trans hs.codewordLimit3,
    h.counterLimit.trans hs.counterLimit, h.indexLimit.trans hs.indexLimit, ?_, ?_, ?_, ?_,
    h.header.trans hs.header⟩
  · exact (h.outside 48 (by decide) (by decide)).trans hs.msg0
  · exact (h.outside 56 (by decide) (by decide)).trans hs.msg1
  · exact (h.outside 64 (by decide) (by decide)).trans hs.msg2
  · exact (h.outside 72 (by decide) (by decide)).trans hs.msg3

theorem low_toNat (x : Word) (n : Nat) (hn : n ≤ 64) :
    ((x <<< (64 - n)) >>> (64 - n)).toNat = x.toNat % 2 ^ n := by
  let k := 64 - n
  have he : (2 : Nat) ^ 64 = 2 ^ k * 2 ^ n := by rw [← pow_add]; congr 1; dsimp [k]; omega
  change ((x <<< k) >>> k).toNat = _
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    he, Nat.mul_comm x.toNat (2 ^ k), Nat.mul_mod_mul_left, Nat.mul_div_cancel_left _ (Nat.two_pow_pos k)]

theorem maskShift (x : Word) (i k : Nat) (hk : 2 ^ k < 2 ^ 64) :
    (x >>> i) &&& BitVec.ofNat 64 (2 ^ k - 1) =
      BitVec.ofNat 64 ((x.toNat / 2 ^ i) % 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  have hm := Nat.mod_lt (x.toNat / 2 ^ i) (Nat.two_pow_pos k)
  rw [BitVec.toNat_and, word_toNat_of_lt _ (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hk),
    Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    word_toNat_of_lt _ (hm.trans hk)]

private def masked (n : Nat) (x : Word) : Word := (x <<< (64 - n)) >>> (64 - n)

structure DigestRegs (s : MachineState) (d : BitVec 256) : Prop where
  index3 : s.getReg .x3 = BitVec.ofNat 64 (((d.extractLsb' 0 64).toNat / 2 ^ 32) % 512)
  word2 : s.getReg .x28 = masked 52 (d.extractLsb' 128 64)
  word3 : s.getReg .x29 = masked 51 (d.extractLsb' 192 64)

private theorem ftsDecision (h : Hash) (s : MachineState) (d : BitVec 256)
    (hp : s.pc = 0x1118) (hx6 : s.getReg .x6 = 0x2220) (hd : FtsDigest s d)
    (hdelta : s.getReg .x19 = BitVec.ofNat 64 r2aDelta)
    (hindex : s.getReg .x23 = BitVec.ofNat 64 r2aIndex)
    (hlimit2 : s.getReg .x20 = BitVec.ofNat 64 BGS_N6_4)
    (hlimit3 : s.getReg .x21 = BitVec.ofNat 64 BGS_N6_3_N5) :
    ∃ t c, Segment h s t c ∧ c.Fits 15 15 0 0 ∧ FtsPreserved s t ∧
      t.getReg .x18 = s.getReg .x18 ∧ FtsDigest t d ∧
      t.pc = (if r2aAccept d then 0x1164 else 0x1154) ∧
      (t.pc = 0x1164 → DigestRegs t d) := by
  let x := d.extractLsb' 0 64
  let y := d.extractLsb' 128 64
  let z := d.extractLsb' 192 64
  have hx : s.getMem 0x2220 = x := hd.word0
  have hy : s.getMem 0x2230 = y := hd.word2
  have hz : s.getMem 0x2238 = z := hd.word3
  let t₁ := ftsTestLow.res.toState s
  have h₁ := Segment.ordinary h (signBlockSteps ftsTestLow (s := s)
    (signSlice_code (by decide) (by decide) (by decide)) (digestBase_toState s _ hp hx6) trivial)
  have hs₁ : FtsPreserved s t₁ := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩
  have hd₁ : FtsDigest t₁ d := ⟨hd.word0, hd.word1, hd.word2, hd.word3⟩
  have hp₁ : t₁.pc = if x.toNat % 2 ^ 32 < r2aDelta then 0x1128 else 0x1154 := by
    change (if !BitVec.ult (masked 32 (s.getMem 0x2220)) (s.getReg .x19)
      then (0x1154 : Word) else 0x1128) = _
    rw [hx, hdelta]
    simp only [BitVec.ult, masked, low_toNat _ _ (by decide : 32 ≤ 64),
      word_toNat_of_lt _ (by decide : r2aDelta < 2 ^ 64)]
    split <;> simp_all
  by_cases ha : x.toNat % 2 ^ 32 < r2aDelta
  · rw [if_pos ha] at hp₁
    let t₂ := ftsTestIndex.res.toState t₁
    have h₂ := Segment.ordinary h (signBlockSteps ftsTestIndex (s := t₁)
      (signSlice_code (by decide) (by decide) (by decide)) (hp₁ ▸ SymState.init_toState t₁) trivial)
    have hs₂ : FtsPreserved s t₂ := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩
    have hd₂ : FtsDigest t₂ d := ⟨hd.word0, hd.word1, hd.word2, hd.word3⟩
    let ix := (x.toNat / 2 ^ 32) % 512
    have hix : t₂.getReg .x3 = BitVec.ofNat 64 ix := by
      change ((s.getMem 0x2220 >>> 32) &&& 511) = _
      rw [hx]
      exact maskShift x 32 9 (by decide)
    have hp₂ : t₂.pc = if ix < r2aIndex then 0x1134 else 0x1154 := by
      change (if !BitVec.ult (t₂.getReg .x3) (s.getReg .x23) then (0x1154 : Word) else 0x1134) = _
      rw [hix, hindex]
      have hlt : ix < 512 := Nat.mod_lt _ (by decide)
      simp only [BitVec.ult, word_toNat_of_lt _ (hlt.trans (by decide : 512 < 2 ^ 64)),
        word_toNat_of_lt _ (by decide : r2aIndex < 2 ^ 64)]
      split <;> simp_all
    by_cases hb : ix < r2aIndex
    · rw [if_pos hb] at hp₂
      let t₃ := ftsTestW2.res.toState t₂
      have h₃ := Segment.ordinary h (signBlockSteps ftsTestW2 (s := t₂)
        (signSlice_code (by decide) (by decide) (by decide)) (digestBase_toState t₂ _ hp₂ rfl) trivial)
      have hs₃ : FtsPreserved s t₃ := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩
      have hd₃ : FtsDigest t₃ d := ⟨hd.word0, hd.word1, hd.word2, hd.word3⟩
      have hp₃ : t₃.pc = if y.toNat % 2 ^ 52 < BGS_N6_4 then 0x1144 else 0x1154 := by
        change (if !BitVec.ult (masked 52 (s.getMem 0x2230)) (s.getReg .x20)
          then (0x1154 : Word) else 0x1144) = _
        rw [hy, hlimit2]
        simp only [BitVec.ult, masked, low_toNat _ _ (by decide : 52 ≤ 64),
          word_toNat_of_lt _ (by decide : BGS_N6_4 < 2 ^ 64)]
        split <;> simp_all
      by_cases hc : y.toNat % 2 ^ 52 < BGS_N6_4
      · rw [if_pos hc] at hp₃
        let t₄ := ftsTestW3.res.toState t₃
        have h₄ := Segment.ordinary h (signBlockSteps ftsTestW3 (s := t₃)
          (signSlice_code (by decide) (by decide) (by decide)) (digestBase_toState t₃ _ hp₃ rfl) trivial)
        have hs₄ : FtsPreserved s t₄ := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩
        have hd₄ : FtsDigest t₄ d := ⟨hd.word0, hd.word1, hd.word2, hd.word3⟩
        have haccept : r2aAccept d = decide (z.toNat % 2 ^ 51 < BGS_N6_3_N5) := by
          unfold r2aAccept
          simp only [show x = d.extractLsb' 0 64 from rfl, show y = d.extractLsb' 128 64 from rfl, ix] at ha hb hc
          simp only [ha, hb, hc, decide_true, Bool.true_and]
          rfl
        refine ⟨t₄, _, ((h₁.trans h₂).trans h₃).trans h₄, by decide, hs₄, rfl, hd₄, ?_, ?_⟩
        · rw [haccept]
          change (if BitVec.ult (masked 51 (s.getMem 0x2238)) (s.getReg .x21)
            then (0x1164 : Word) else 0x1154) = _
          rw [hz, hlimit3]
          simp only [BitVec.ult, masked, low_toNat _ _ (by decide : 51 ≤ 64),
            word_toNat_of_lt _ (by decide : BGS_N6_3_N5 < 2 ^ 64)]
        · intro _
          exact ⟨hix, congrArg (masked 52) hy, congrArg (masked 51) hz⟩
      · have haccept : r2aAccept d = false := by
          unfold r2aAccept
          have h : ¬ (d.extractLsb' 128 64).toNat % 2 ^ 52 < BGS_N6_4 := hc
          simp only [h, decide_false, Bool.and_false, Bool.false_and]
        have hp' := hp₃.trans (if_neg hc)
        exact ⟨t₃, _, (h₁.trans h₂).trans h₃, by decide, hs₃, rfl, hd₃,
          by simpa [haccept] using hp', fun he => by rw [hp'] at he; contradiction⟩
    · have haccept : r2aAccept d = false := by
        unfold r2aAccept
        have h : ¬ ((d.extractLsb' 0 64).toNat / 2 ^ 32) % 512 < r2aIndex := hb
        simp only [h, decide_false, Bool.and_false, Bool.false_and]
      have hp' := hp₂.trans (if_neg hb)
      exact ⟨t₂, _, h₁.trans h₂, by decide, hs₂, rfl, hd₂,
        by simpa [haccept] using hp', fun he => by rw [hp'] at he; contradiction⟩
  · have haccept : r2aAccept d = false := by
      unfold r2aAccept
      have h : ¬ (d.extractLsb' 0 64).toNat % 2 ^ 32 < r2aDelta := ha
      simp only [h, decide_false, Bool.false_and]
    have hp' := hp₁.trans (if_neg ha)
    exact ⟨t₁, _, h₁, by decide, hs₁, rfl, hd₁,
      by simpa [haccept] using hp', fun he => by rw [hp'] at he; contradiction⟩

/-- Machine state on acceptance, before unpacking the selected digest. -/
structure FtsAccepted (h : Hash) (r : Node) (f : Nat) (msg : Message) (ctr : Nat) (s : MachineState) : Prop where
  pc : s.pc = 0x1164
  counter : s.getReg .x18 = BitVec.ofNat 64 ctr
  withinLimit : ctr ≤ r2aGm
  digest : FtsDigest s (h (reqHMsg f (foldSalt r ctr) msg))
  regs : DigestRegs s (h (reqHMsg f (foldSalt r ctr) msg))
  accept : r2aAccept (h (reqHMsg f (foldSalt r ctr) msg)) = true
  inputBase : s.getReg .x10 = 0x2000
  outputBase : s.getReg .x12 = 0x2200
  header : s.getReg .x24 = w0HMsg f
  randLo : s.getReg .x8 = r.1

private theorem ftsLimit_pc (s : MachineState) (ctr : Nat) (hc : ctr ≤ r2aGm)
    (hi : s.getReg .x18 = BitVec.ofNat 64 ctr) (hmax : s.getReg .x22 = BitVec.ofNat 64 r2aGm) :
    (ftsAtLimit.res.toState s).pc = if ctr = r2aGm then 0x1158 else 0x115c := by
  change (if !(s.getReg .x18 == s.getReg .x22) then (0x115c : Word) else 0x1158) = _
  rw [hi, hmax]
  by_cases he : ctr = r2aGm
  · simp [he]
  · have hword := word_neNat ((ftsCounter_bound hc).trans (by decide : 2 ^ 24 < 2 ^ 64))
        (by decide : r2aGm < 2 ^ 64) he
    simp [he, hword]

private theorem ftsTrial (h : Hash) (r : Node) (f : Nat) (msg : Message) (ctr : Nat) (s : MachineState)
    (hc : ctr ≤ r2aGm) (hs : FtsReady r f msg ctr s) :
    ∃ t c, Segment h s t c ∧ c.Fits 40 169 1 1 ∧ Frame s t ftsScratch ∧
      (if r2aAccept (h (reqHMsg f (foldSalt r ctr) msg)) then FtsAccepted h r f msg ctr t
       else if ctr = r2aGm then t.pc = 0x1158 else FtsReady r f msg (ctr + 1) t) := by
  let pre := ftsRequest.res.toState s
  let d := h (reqHMsg f (foldSalt r ctr) msg)
  let post := writeHash pre d
  have hreq := Segment.ordinary h (hashBasesSteps ftsRequest hs.pc hs.inputBase hs.outputBase trivial)
  have hecall := ftsRequest_hash h s r f msg ctr hs
  have h0 : post.getReg .x12 = 0x2220 := (RvCommon.writeHash_reg pre d .x12).trans rfl
  let post' := ftsRestore.res.toState post
  have hrest := Segment.ordinary h (signBlockSteps ftsRestore (s := post)
    (signSlice_code (by decide) (by decide) (by decide))
    (RvCommon.pin_entry (RvCommon.init_entry post rfl) h0) trivial)
  have hprefix : Segment h s post' ⟨20, 149, 1, 1⟩ := (hreq.trans hecall).trans hrest
  have hp : FtsPreserved s post' :=
    ⟨hs.inputBase.symm, hs.outputBase.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      ((ftsRequest_frame s).trans (ftsHash_frame pre d rfl)).trans (fun _ _ _ => rfl)⟩
  have hd : FtsDigest post' d := ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨u, c, hu, hcost, hs', hctr, hd', hpc, hregs⟩ := ftsDecision h post' d rfl rfl hd hs.delta hs.indexLimit hs.codewordLimit2 hs.codewordLimit3
  have hctr' : u.getReg .x18 = BitVec.ofNat 64 ctr := hctr.trans hs.counter
  have hpres := hp.trans hs'
  have hseg := hprefix.trans hu
  have hcost' := Cost.Fits.add (show (⟨20, 149, 1, 1⟩ : Cost).Fits 20 149 1 1 by decide) hcost
  by_cases ha : r2aAccept d = true
  · have hpc' : u.pc = 0x1164 := by simpa [ha] using hpc
    have hend : FtsAccepted h r f msg ctr u :=
      ⟨hpc', hctr', hc, hd', hregs hpc', ha,
        hpres.inputBase.trans hs.inputBase, hpres.outputBase.trans hs.outputBase,
        hpres.header.trans hs.header, hpres.randLo.trans hs.randLo⟩
    exact ⟨u, _, hseg, hcost'.relax (by decide) (by decide), hpres.outside, if_pos ha ▸ hend⟩
  · have hpc' : u.pc = 0x1154 := by simpa [ha] using hpc
    let v := ftsAtLimit.res.toState u
    have hlim := Segment.ordinary h (signBlockSteps ftsAtLimit (s := u)
      (signSlice_code (by decide) (by decide) (by decide)) (hpc' ▸ SymState.init_toState u) trivial)
    have hlimCost : (⟨1, 1, 0, 0⟩ : Cost).Fits 1 1 0 0 := by decide
    have hv : FtsPreserved u v := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩
    have hpcv := ftsLimit_pc u ctr hc hctr' (hpres.counterLimit.trans hs.counterLimit)
    by_cases hlast : ctr = r2aGm
    · refine ⟨v, _, hseg.trans hlim, (hcost'.add hlimCost).relax (by decide) (by decide),
        (hpres.trans hv).outside, ?_⟩
      simpa only [d, ha, Bool.false_eq_true, if_false, hlast, if_true] using hpcv
    · have hpcv' : v.pc = 0x115c := hpcv.trans (if_neg hlast)
      let w := ftsIncrement.res.toState v
      have hw := Segment.ordinary h (blockSteps ftsIncrement hpcv' trivial)
      have hwCost : (⟨2, 2, 0, 0⟩ : Cost).Fits 2 2 0 0 := by decide
      have hw' : FtsPreserved v w := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩
      have hkeep := (hpres.trans hv).trans hw'
      have hcount : w.getReg .x18 = BitVec.ofNat 64 (ctr + 1) := by
        change u.getReg .x18 + 1 = _
        rw [hctr']
        exact word_addNat ctr 1
      refine ⟨w, _, (hseg.trans hlim).trans hw, ((hcost'.add hlimCost).add hwCost).relax (by decide) (by decide),
        hkeep.outside, ?_⟩
      simpa only [d, ha, Bool.false_eq_true, if_false, hlast] using hkeep.ready hs rfl hcount

theorem ftsGrind (h : Hash) (r : Node) (f : Nat) (msg : Message) (s : MachineState)
    (hs : FtsReady r f msg 0 s) :
    let tries := Spec.findCtrSteps (fun i => r2aAccept (h (reqHMsg f (foldSalt r i) msg))) (r2aGm + 1) 0
    ∃ t c, Segment h s t c ∧ c.Fits (40 * tries) (169 * tries) tries tries ∧
      Frame s t (fun a => 0x2000 ≤ a ∧ a < 0x2240) ∧
      match r2aFindFts h r f msg with
      | none => t.pc = 0x1158
      | some ctr => FtsAccepted h r f msg ctr t := by
  let accept := fun i => r2aAccept (h (reqHMsg f (foldSalt r i) msg))
  let ready := fun i t => Frame s t ftsScratch ∧ FtsReady r f msg i t
  let found := fun i t => Frame s t ftsScratch ∧ FtsAccepted h r f msg i t
  let failed := fun t : MachineState => Frame s t ftsScratch ∧ t.pc = 0x1158
  have htrial (i : Nat) (t : MachineState) (hi : i ≤ r2aGm) (ht : ready i t) :
      ∃ u c, Segment h t u c ∧ c.Fits 40 169 1 1 ∧
        (if accept i then found i u else if i = r2aGm then failed u else ready (i + 1) u) := by
    obtain ⟨u, c, hu, hcost, hframe, hend⟩ := ftsTrial h r f msg i t hi ht.2
    refine ⟨u, c, hu, hcost, ?_⟩
    have hf := ht.1.trans hframe
    dsimp only [accept, ready, found, failed]
    by_cases ha : r2aAccept (h (reqHMsg f (foldSalt r i) msg)) = true
    · rw [if_pos ha] at hend ⊢
      exact ⟨hf, hend⟩
    · rw [if_neg ha] at hend ⊢
      by_cases hl : i = r2aGm
      · rw [if_pos hl] at hend ⊢
        exact ⟨hf, hend⟩
      · rw [if_neg hl] at hend ⊢
        exact ⟨hf, hend⟩
  obtain ⟨t, c, ht, hc, he⟩ := grindLoop h accept r2aGm 40 169 ready found failed htrial
    r2aGm 0 s (Nat.zero_add _) ⟨Frame.refl _ _, hs⟩
  change match r2aFindFts h r f msg with
    | none => failed t
    | some ctr => found ctr t at he
  refine ⟨t, c, ht, hc, ?_⟩
  cases hcase : r2aFindFts h r f msg <;> rw [hcase] at he <;> exact he

shrincs_block ftsFail := pathRun {} Images.signImage 0 4 0x1158 SymState.init

theorem ftsFail_exec {s : MachineState} (hp : s.pc = 0x1158) (fuel : Nat) :
    execute Images.signImage (fuel + 4) s =
      pure ⟨.failure, ftsFail.res.toState s, 4, 0⟩ := by
  have hs : Steps Images.signImage s 3 3 (ftsFail.res.toState s) := blockSteps ftsFail hp trivial
  rw [show fuel + 4 = fuel + 1 + 3 by omega, hs.execute]
  rw [execute_halt fuel (blocks_ecall ftsFail s trivial rfl) (by rfl)]
  have he : (ftsFail.res.toState s).getReg .x10 = 1 := rfl
  simp [Execution.charge, -Result.toState_getReg, he]

end ShrincsGolfCandidate.V3.SignFtsRefinement
