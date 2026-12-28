import ShrincsGolfCandidate.S2795.Machine.LeafMathSpecs
import ShrincsGolfCandidate.Match.Machine.IfaceSign
import ShrincsGolfCandidate.Match.Machine.MulAddCode
namespace ShrincsGolfCandidate.S2769.Machine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.LeafMathSpecs
structure PackLeaves (s : MachineState) (gd : GoodDigest) : Prop where
  leaf : ∀ l < 4, s.getMem (ADDR_POS + BitVec.ofNat 64 (8 + 8 * l)) = BitVec.ofNat 64 (gd.pos.leafAt l)
def LeafSpec (image : Image) (entry : Word) : Prop :=
  ∀ (s : MachineState) (p : ParsedSig) (nds : List Node) (gd : GoodDigest),
    s.pc = entry → Encodable p → (∀ x ∈ nds, InMerkle x) → PackFields p gd nds →
    Survive.RodataAt s → RouteTabAt s → PackMem s p nds → PackLeaves s gd → SFit.stack s 80 →
    ∃ t k cyc, k ≤ 90000 ∧ cyc ≤ 90000 ∧ Steps image s k cyc t ∧
      Ret s t callerClob [(80,80+S_BYTES),(0x1800,0x1fd0),(0x3600,0x3810),stk s 80] ∧
      readBuffer t 80 S_BYTES = encodeSig p
theorem LeafSpec.mkSig_run {image : Image} {entry : Word} (h : LeafSpec image entry)
    (s : MachineState) (r : MRVal) (gd : GoodDigest) (f : FtsOut) (o : Nat → LayerOut)
    (pc : s.pc = entry) (ok : Encodable (mkSig r gd.pos f o))
    (valid : ∀ x ∈ sentNodes f o, InMerkle x) (ro : Survive.RodataAt s) (route : RouteTabAt s)
    (mem : PackMem s (mkSig r gd.pos f o) (sentNodes f o))
    (dig : PackLeaves s gd) (sp : SFit.stack s 80) :
    ∃ t k cyc, k ≤ 90000 ∧ cyc ≤ 90000 ∧ Steps image s k cyc t ∧
      Ret s t callerClob [(80,80+S_BYTES),(0x1800,0x1fd0),(0x3600,0x3810),stk s 80] ∧
      readBuffer t 80 S_BYTES = encodeSig (mkSig r gd.pos f o) :=
  h s _ _ gd pc ok valid (packFields_mkSig r gd f o) ro route mem dig sp
namespace RvsPackP
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
def encADDI (rd rs1 : BitVec 5) (imm : BitVec 12) : BitVec 32 :=
  imm ++ rs1 ++ 0#3 ++ rd ++ 0x13#7
def encLD (rd rs1 : BitVec 5) (imm : BitVec 12) : BitVec 32 :=
  imm ++ rs1 ++ 3#3 ++ rd ++ 0x03#7
def encJAL (rd : BitVec 5) (imm : BitVec 21) : BitVec 32 :=
  imm.extractLsb' 20 1 ++ imm.extractLsb' 1 10 ++ imm.extractLsb' 11 1 ++
    imm.extractLsb' 12 8 ++ rd ++ 0x6f#7
def W_RET_T5   : BitVec 32 := 0x000f0067#32
def W_RET_T6   : BitVec 32 := 0x000f8067#32
def W_RET_RA   : BitVec 32 := 0x00008067#32
abbrev IDX_EMIT_VAR_ABS  : Nat := 933
abbrev IDX_MULADD_ABS    : Nat := 1912
abbrev IDX_SEG0          : Nat := 3862
abbrev IDX_SEG1          : Nat := 668
abbrev IDX_SEG2          : Nat := 3982
abbrev IDX_SEG2B         : Nat := 3994
abbrev IDX_SEG3          : Nat := 1400
abbrev IDX_SEG3B         : Nat := 714
abbrev IDX_SEG4          : Nat := 1595
abbrev IDX_SEG4B         : Nat := 770
abbrev IDX_SEG4C         : Nat := 3092
abbrev IDX_SEG4E         : Nat := 1432
abbrev IDX_SEG5          : Nat := 4006
abbrev IDX_SEG5B         : Nat := 1210
abbrev IDX_UNPACK        : Nat := 3102
abbrev IDX_PACK_PATH     : Nat := 3111
abbrev IDX_PACK_PATH_JMP : Nat := 3127
abbrev IDX_EMIT_PAIR     : Nat := 3369
abbrev IDX_EMIT_VAR      : Nat := 3376
abbrev IDX_RADL          : Nat := 776
def callAt (cur tgt : Nat) : BitVec 32 :=
  if cur ≤ tgt then
    encJAL 31#5 (BitVec.ofNat 21 (4 * (tgt - cur)))
  else
    encJAL 31#5 (BitVec.ofNat 21 (2 ^ 21 - 4 * (cur - tgt)))
def callAtT5 (cur tgt : Nat) : BitVec 32 :=
  if cur ≤ tgt then encJAL 30#5 (BitVec.ofNat 21 (4 * (tgt - cur)))
  else encJAL 30#5 (BitVec.ofNat 21 (2 ^ 21 - 4 * (cur - tgt)))
def jumpAt (cur tgt : Nat) : BitVec 32 :=
  if cur ≤ tgt then
    encJAL 0#5 (BitVec.ofNat 21 (4 * (tgt - cur)))
  else
    encJAL 0#5 (BitVec.ofNat 21 (2 ^ 21 - 4 * (cur - tgt)))
def callAtAbs (cur : Nat) : BitVec 32 := callAt cur IDX_MULADD_ABS
def jumpAtAbs (cur : Nat) : BitVec 32 := jumpAt cur IDX_EMIT_VAR_ABS
def callAtVar (cur : Nat) : BitVec 32 := callAt cur IDX_EMIT_VAR_ABS
def seg0_pre : List (BitVec 32) :=
  [0x00002737#32, 0xa2070713#32, 0x05000793#32, 0x00000813#32,
   0x00000893#32, 0x000012b7#32, 0x0602b503#32, 0x0682b583#32, 0x01b00613#32]
def seg0 : List (BitVec 32) :=
  seg0_pre ++ [callAt 3871 IDX_EMIT_PAIR, jumpAt 3872 IDX_SEG1]
def seg1_init : List (BitVec 32) :=
  [0x000026b7#32, 0x00003e37#32, 0x0a0e0e13#32, 0x05070e93#32]
def seg1_body : List (BitVec 32) :=
  [0x0006b503#32, 0x0086b583#32, 0x0106b303#32, 0x0395d393#32, 0x00731313#32,
   0x0063e3b3#32, 0x007eb023#32, 0x00759593#32, 0x0075d593#32, 0x03900613#32]
def seg1_tail : List (BitVec 32) :=
  [0x02068693#32, 0x008e8e93#32, 0xfdc6e6e3#32]
def seg1 : List (BitVec 32) :=
  seg1_init ++ seg1_body ++ [callAt 682 IDX_EMIT_PAIR] ++ seg1_tail ++ [jumpAt 686 IDX_SEG2]
def seg2_init : List (BitVec 32) :=
  [0x00001e37#32, 0x090e0e13#32, 0x050e0f13#32, 0x02870e93#32, 0x01000613#32]
def seg2_load : List (BitVec 32) :=
  [0x000e3503#32, 0x008e3583#32]
def seg2_tail : List (BitVec 32) :=
  [0x02900613#32, 0x010e0e13#32, 0x008e8e93#32, 0xffee64e3#32]
def seg2_A : List (BitVec 32) :=
  seg2_init ++ seg2_load ++ [callAt 3989 (IDX_PACK_PATH + 11)] ++ seg2_tail
def seg2_B : List (BitVec 32) :=
  [jumpAt 3994 IDX_SEG3]
def seg3_disp_pre : List (BitVec 32) :=
  [0x000012b7#32, 0x0f02b303#32, 0x1002b383#32, 0x3c033313#32, 0x00134313#32,
   0x1383b393#32, 0x0013c393#32, 0x00139393#32, 0x00736333#32]
def seg3_disp : List (BitVec 32) :=
  seg3_disp_pre ++ [jumpAt 1409 IDX_SEG3B]
def arg20 (m wh digOff : Nat) : BitVec 20 :=
  BitVec.ofNat 20 (m/2 + 1024 * (digOff / 8 - 143) + 65536 * (wh - 38))
def GoodArg (m wh k : Nat) : Prop :=
  let x : Word :=
    (((arg20 m wh (8 * (143 + k))).zeroExtend 32 <<< 12).signExtend 64)
  let a := (x >>> 11) &&& 2047#64
  a + (if BitVec.ult a 1#64 then 1 else 0) = BitVec.ofNat 64 m ∧
  BitVec.sshiftRight x 28 + 54#64 = BitVec.ofNat 64 wh ∧
  ((x >>> 19) &&& 504#64) + 1144#64 =
    BitVec.ofNat 64 (8 * (143 + k))
instance (m wh k : Nat) : Decidable (GoodArg m wh k) := by
  unfold GoodArg
  infer_instance
def seg3_setup : List (BitVec 32) := [0x12800293#32, 0x025302b3#32, 0x00fd6f37#32, 0x005f0f33#32]
def seg3_head : List (BitVec 32) := [encLD 10#5 30#5 0#12, encADDI 30#5 30#5 8#12, 0x00050663#32]
def seg3_loop : List (BitVec 32) := seg3_head ++ [callAt 721 IDX_UNPACK, 0xff1ff06f#32]
def seg3_body : List (BitVec 32) := seg3_setup ++ seg3_loop ++ [jumpAt 723 IDX_SEG4]
def seg4_zero_pre : List (BitVec 32) :=
  [0x000022b7#32, 0x80028293#32, 0x00002337#32, 0x93030313#32]
def seg4_zero : List (BitVec 32) := seg4_zero_pre ++ CODE_zeroLoop
def seg4_p1_pre : List (BitVec 32) :=
  [0x59070613#32, 0x00fd66b7#32]
def seg4_p1_post : List (BitVec 32) :=
  [0x4a068693#32, 0x02400713#32]
def seg4_zero_blk : List (BitVec 32) := seg4_zero ++ seg4_p1_pre ++ [jumpAt 1604 IDX_SEG4B]
def seg4_cinitA : List (BitVec 32) :=
  [0x04200713#32, 0x08700f13#32]
def seg4_cinitB : List (BitVec 32) :=
  [0x03ef0533#32]
def seg4_cbody : List (BitVec 32) :=
  [0x00063583#32, 0x03e585b3#32, 0xff863283#32, 0x005585b3#32]
def seg4_ctail : List (BitVec 32) :=
  [0xff060613#32, 0xfff70713#32, 0xfe0712e3#32]
def seg4_p2 : List (BitVec 32) :=
  [0x00b00713#32]
def seg4_head : List (BitVec 32) :=
  seg4_p1_post ++ [callAtT5 772 IDX_RADL] ++ seg4_cinitA ++ [jumpAt 775 IDX_SEG4C]
def seg4_rest : List (BitVec 32) :=
  seg4_cinitB ++ seg4_cbody ++ [callAtAbs 3097] ++
  seg4_ctail ++ [jumpAt 3101 IDX_SEG4E]
def seg4_end3 : List (BitVec 32) :=
  seg4_p2 ++ [callAtT5 1433 IDX_RADL, jumpAt 1434 IDX_SEG5]
def seg5_init : List (BitVec 32) :=
  [0xde860693#32, 0x12068713#32, 0x02000613#32]
def seg5_body : List (BitVec 32) :=
  [0x0006b503#32, 0x0086b303#32, 0x02031313#32, 0x00656533#32, 0x0106b583#32]
def seg5_ltail : List (BitVec 32) :=
  [0x01868693#32, 0xfee6e2e3#32]
def seg5_mv : List (BitVec 32) :=
  [0x00068613#32]
def seg5_head : List (BitVec 32) :=
  seg5_init ++ seg5_body ++ [callAt 4014 IDX_EMIT_PAIR] ++ seg5_ltail ++ seg5_mv ++ [jumpAt 4018 IDX_SEG5B]
def radLbuCode : List (BitVec 32) := [0x0006c503#32]
def radChkCode : List (BitVec 32) := [0x00051463#32]
def rad612Code : List (BitVec 32) := [0x26400513#32]
def radLdCode  : List (BitVec 32) := [0x00063583#32]
def radTailCode : List (BitVec 32) :=
  [0xff860613#32, 0x00168693#32, 0xfff70713#32, 0xfe0710e3#32]
def radLoopCode : List (BitVec 32) :=
  radLbuCode ++ radChkCode ++ rad612Code ++ radLdCode ++ [callAtAbs 780] ++ radTailCode ++ [W_RET_T5]
def seg5_last : List (BitVec 32) :=
  [0x00063583#32, 0x00863303#32, 0x02031313#32, 0x0065e5b3#32, 0x03400613#32]
def seg5_flush : List (BitVec 32) := [0x0107b023#32]
def seg5_tail : List (BitVec 32) :=
  seg5_last ++ [callAtVar 1215] ++ seg5_flush ++ [W_RET_RA]
def unpackCode : List (BitVec 32) :=
  [0x41c55293#32, 0x03628293#32, 0x01355593#32, 0x1f85f593#32, 0x47858593#32, 0x00b55613#32, 0x7ff67613#32, 0x00163313#32, 0x00660633#32]
def hlp_pack_path_pre : List (BitVec 32) :=
  [0x00b70eb3#32, 0x0006b503#32, 0x0086b583#32, 0x02068693#32, 0xfe513823#32, 0xfed13423#32, 0xfe113c23#32]
def hlp_pack_path_post : List (BitVec 32) :=
  [0xff813083#32, 0xff013603#32, 0xfe813683#32, 0x00c5d2b3#32, 0x005eb023#32, 0x40c002b3#32, 0x005595b3#32, 0x0055d5b3#32]
def hlp_pack_path : List (BitVec 32) :=
  hlp_pack_path_pre ++ [0x8ddfd0ef#32] ++ hlp_pack_path_post
def hlp_emit64 : List (BitVec 32) :=
  [0x011512b3#32, 0x005862b3#32, 0x0057b023#32, 0x00878793#32,
   0x00155813#32, 0xfff8c293#32, 0x00585833#32]
abbrev hlp_emit_var_hi : List (BitVec 32) := hlpEmitVarHi
abbrev hlp_emit_var_lo : List (BitVec 32) := hlpEmitVarLo
abbrev hlp_muladd_pre : List (BitVec 32) := hlpMuladdPre
abbrev hlp_muladd_loop : List (BitVec 32) := hlpMuladdLoop
def packH1 : List (BitVec 32) :=
  unpackCode ++ hlp_pack_path ++ [jumpAt IDX_PACK_PATH_JMP IDX_EMIT_PAIR]
def packH8 : List (BitVec 32) :=
  hlp_emit64 ++ [jumpAtAbs IDX_EMIT_VAR]
def headerCodeWords : List (BitVec 32) := [
  0x0001a2b7#32, 0x0002b303#32, 0x0082b383#32, 0x00001937#32, 0x06693023#32, 0x06793423#32,
  0x00003337#32, 0x52033383#32, 0x52833403#32, 0x0133d513#32, 0x02d41493#32, 0x00950533#32,
  0x01345593#32, 0x00078637#32, 0xa1060613#32, 0x965fd0ef#32, 0x08a93823#32, 0x08b93c23#32,
  0x00fa0137#32, 0x419000ef#32, 0x00100293#32, 0x00000513#32, 0x00000073#32]
theorem headerCodeWords_len : headerCodeWords.length = 23 := rfl
def packCodeImpl : List (BitVec 32) :=
  seg4_rest
theorem seg2_B_len : seg2_B.length = 1 := rfl
theorem seg4_head_len : seg4_head.length = 6 := rfl
theorem seg4_rest_len : seg4_rest.length = 10 := rfl
theorem seg4_end3_len : seg4_end3.length = 3 := rfl
theorem seg5_head_len : seg5_head.length = 13 := rfl
theorem packH1_len : packH1.length = 26 := rfl
theorem radLoopCode_len : radLoopCode.length = 10 := rfl
theorem packCodeImpl_len : packCodeImpl.length = 10 := rfl
theorem CodeAt.append_left {im : Image} {pc : Word} {a b : List (BitVec 32)}
    (h : CodeAt im pc (a ++ b)) : CodeAt im pc a := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, ?_, (List.prefix_append a b).trans h4⟩
  simp only [List.length_append] at h3; omega
theorem CodeAt.append_right {im : Image} {pc : Word} {a b : List (BitVec 32)}
    (h : CodeAt im pc (a ++ b)) : CodeAt im (pc + BitVec.ofNat 64 (4 * a.length)) b := by
  have hsub := CodeAt.sub h a.length b.length (by simp)
  simpa [List.drop_left, List.take_length] using hsub
theorem CodeAt.of_eq_pc {im : Image} {pc₁ pc₂ : Word} {c : List (BitVec 32)}
    (h : CodeAt im pc₁ c) (heq : pc₁ = pc₂) : CodeAt im pc₂ c := heq ▸ h
theorem pc_add_off (base : Word) (a b : Nat) :
    base + BitVec.ofNat 64 (4 * a) + BitVec.ofNat 64 (4 * b) =
      base + BitVec.ofNat 64 (4 * (a + b)) := by
  rw [BitVec.add_assoc, bv_ofNat_add]; congr 2; omega
theorem pc_add4 (base : Word) (a : Nat) :
    base + BitVec.ofNat 64 (4 * a) + 4#64 = base + BitVec.ofNat 64 (4 * (a + 1)) := by
  simpa [show (4#64 : Word) = BitVec.ofNat 64 (4 * 1) from rfl] using pc_add_off base a 1
private theorem extractLsb'_append_low {m n : Nat} (a : BitVec m) (b : BitVec n)
    (start len : Nat) (h : start + len ≤ n) :
    (a ++ b).extractLsb' start len = b.extractLsb' start len := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
  have hlt : start + i < n := by omega
  simp [hlt]
private theorem extractLsb'_append_high {m n : Nat} (a : BitVec m) (b : BitVec n)
    (start len : Nat) (h : n ≤ start) :
    (a ++ b).extractLsb' start len = a.extractLsb' (start - n) len := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
  have hge : ¬ (start + i < n) := by omega
  have heq : start + i - n = start - n + i := by omega
  simp [hge, heq]
private theorem extractLsb'_self {n : Nat} (a : BitVec n) : a.extractLsb' 0 n = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi]
theorem decode_encJAL (rd : BitVec 5) (imm : BitVec 21) (heven : imm.getLsbD 0 = false) :
    decodeInstruction (encJAL rd imm) =
      some (.base (.JAL (RiscvZkvm.Interpreter.regOfBits rd) imm)) := by
  unfold decodeInstruction encJAL RiscvZkvm.Interpreter.decode RiscvZkvm.Interpreter.immJ
  set a := imm.extractLsb' 20 1
  set b := imm.extractLsb' 1 10
  set c := imm.extractLsb' 11 1
  set d := imm.extractLsb' 12 8
  have h0 : ((a ++ b ++ c ++ d ++ rd ++ 0x6f#7).extractLsb' 0 7) = 0x6f#7 := by
    rw [extractLsb'_append_low _ _ 0 7 (by decide), extractLsb'_self]
  have h7 : ((a ++ b ++ c ++ d ++ rd ++ 0x6f#7).extractLsb' 7 5) = rd := by
    rw [extractLsb'_append_high _ _ 7 5 (by decide),
      extractLsb'_append_low _ _ 0 5 (by decide), extractLsb'_self]
  have h12 : ((a ++ b ++ c ++ d ++ rd ++ 0x6f#7).extractLsb' 12 8) = d := by
    rw [extractLsb'_append_high _ _ 12 8 (by decide),
      extractLsb'_append_high _ _ 5 8 (by decide),
      extractLsb'_append_low _ _ 0 8 (by decide), extractLsb'_self]
  have h20 : ((a ++ b ++ c ++ d ++ rd ++ 0x6f#7).extractLsb' 20 1) = c := by
    rw [extractLsb'_append_high _ _ 20 1 (by decide),
      extractLsb'_append_high _ _ 13 1 (by decide),
      extractLsb'_append_high _ _ 8 1 (by decide),
      extractLsb'_append_low _ _ 0 1 (by decide), extractLsb'_self]
  have h21 : ((a ++ b ++ c ++ d ++ rd ++ 0x6f#7).extractLsb' 21 10) = b := by
    rw [extractLsb'_append_high _ _ 21 10 (by decide),
      extractLsb'_append_high _ _ 14 10 (by decide),
      extractLsb'_append_high _ _ 9 10 (by decide),
      extractLsb'_append_high _ _ 1 10 (by decide),
      extractLsb'_append_low _ _ 0 10 (by decide), extractLsb'_self]
  have h31 : ((a ++ b ++ c ++ d ++ rd ++ 0x6f#7).extractLsb' 31 1) = a := by
    rw [extractLsb'_append_high _ _ 31 1 (by decide),
      extractLsb'_append_high _ _ 24 1 (by decide),
      extractLsb'_append_high _ _ 19 1 (by decide),
      extractLsb'_append_high _ _ 11 1 (by decide),
      extractLsb'_append_high _ _ 10 1 (by decide), extractLsb'_self]
  have himm : a ++ d ++ c ++ b ++ 0#1 = imm := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_append, a, b, c, d, BitVec.getLsbD_extractLsb']
    by_cases h0i : i = 0
    · subst h0i
      have hget : imm[0] = false := by rw [← BitVec.getLsbD_eq_getElem]; exact heven
      simp [hget]
    · by_cases h11 : i < 11
      · have h1 : ¬ i < 1 := by omega
        have h2 : i - 1 < 10 := by omega
        simp [h1, h2, show 1 + (i - 1) = i by omega]
      · by_cases h12i : i = 11
        · subst h12i; simp
        · by_cases h20i : i < 20
          · have h1 : ¬ i < 1 := by omega
            have h2 : ¬ i - 1 < 10 := by omega
            have h3 : ¬ i - 1 - 10 < 1 := by omega
            have h4 : i - 1 - 10 - 1 < 8 := by omega
            simp [h1, h2, h3, h4, show 12 + (i - 1 - 10 - 1) = i by omega]
          · have hi20 : i = 20 := by omega
            subst hi20; simp
  simp only [h0, h7, h12, h20, h21, h31, himm]
  rfl
theorem decode_ret_t6   : decodeInstruction W_RET_T6   = some (.base (.JALR .x0 .x31 0#12)) := rfl
theorem signExtend21_ofNat_lt {n : Nat} (hn : n < 2 ^ 20) :
    signExtend21 (BitVec.ofNat 21 n) = BitVec.ofNat 64 n := by
  unfold signExtend21
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and, BitVec.getLsbD_ofNat]
  by_cases h21 : i < 21
  · simp [h21]
  · simp only [h21, decide_false, Bool.false_and]
    have hmsb : (BitVec.ofNat 21 n).msb = false := by
      rw [BitVec.msb_eq_decide]
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 21)]
      exact decide_eq_false (by omega)
    have htb : n.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hmsb, htb]
theorem signExtend21_ofNat_sub {n : Nat} (hn : 0 < n) (hlt : n < 2 ^ 20) :
    signExtend21 (BitVec.ofNat 21 (2 ^ 21 - n)) = BitVec.ofNat 64 (2 ^ 64 - n) := by
  unfold signExtend21
  have hmsb : (BitVec.ofNat 21 (2 ^ 21 - n)).msb = true := by
    rw [BitVec.msb_eq_decide]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 ^ 21 - n < 2 ^ 21)]
    exact decide_eq_true (by omega)
  rw [BitVec.signExtend_eq_not_setWidth_not_of_msb_true hmsb]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_not, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 2 ^ 21 - n < 2 ^ 21),
    Nat.mod_eq_of_lt (by omega : 2 ^ 64 - n < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : n - 1 < 2 ^ 64)]
  omega
theorem step_callAt {im : Image} {base : Word} {cur tgt : Nat}
    (hcur : cur < 262144) (htgt : tgt < 262144)
    (hc : CodeAt im (base + BitVec.ofNat 64 (4 * cur)) [callAt cur tgt])
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * cur)) :
    Steps im s 1 1
      ((s.setReg .x31 (base + BitVec.ofNat 64 (4 * (cur + 1)))).setPC
        (base + BitVec.ofNat 64 (4 * tgt))) := by
  by_cases hle : cur ≤ tgt
  · have hcall : callAt cur tgt = encJAL 31#5 (BitVec.ofNat 21 (4 * (tgt - cur))) := by
      simp [callAt, hle]
    rw [hcall] at hc
    have heven : (BitVec.ofNat 21 (4 * (tgt - cur))).getLsbD 0 = false := by
      rw [BitVec.getLsbD_ofNat]; simp [Nat.testBit_zero]; omega
    have hf : fetch im s = some (.base (.JAL .x31 (BitVec.ofNat 21 (4 * (tgt - cur))))) := by
      rw [hc.fetch s hpc]; exact decode_encJAL 31#5 _ heven
    have hs : ordinaryStep s (.base (.JAL .x31 (BitVec.ofNat 21 (4 * (tgt - cur))))) =
        some ((s.setReg .x31 (s.pc + 4#64)).setPC (s.pc + signExtend21 (BitVec.ofNat 21 (4 * (tgt - cur))))) := by
      simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]
    have h1 : s.pc + 4#64 = base + BitVec.ofNat 64 (4 * (cur + 1)) := by
      rw [hpc]; exact pc_add4 base cur
    have h2 : s.pc + signExtend21 (BitVec.ofNat 21 (4 * (tgt - cur))) =
        base + BitVec.ofNat 64 (4 * tgt) := by
      rw [hpc, signExtend21_ofNat_lt (by omega), pc_add_off]
      congr 2; omega
    rw [h1, h2] at hs
    exact Steps.step hf hs (Steps.refl _)
  · have hcall : callAt cur tgt = encJAL 31#5 (BitVec.ofNat 21 (2 ^ 21 - 4 * (cur - tgt))) := by
      simp [callAt, hle]
    rw [hcall] at hc
    have heven : (BitVec.ofNat 21 (2 ^ 21 - 4 * (cur - tgt))).getLsbD 0 = false := by
      rw [BitVec.getLsbD_ofNat]; simp [Nat.testBit_zero]; omega
    have hf : fetch im s = some (.base (.JAL .x31 (BitVec.ofNat 21 (2 ^ 21 - 4 * (cur - tgt))))) := by
      rw [hc.fetch s hpc]; exact decode_encJAL 31#5 _ heven
    have hs : ordinaryStep s (.base (.JAL .x31 (BitVec.ofNat 21 (2 ^ 21 - 4 * (cur - tgt))))) =
        some ((s.setReg .x31 (s.pc + 4#64)).setPC (s.pc + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 4 * (cur - tgt))))) := by
      simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]
    have h1 : s.pc + 4#64 = base + BitVec.ofNat 64 (4 * (cur + 1)) := by
      rw [hpc]; exact pc_add4 base cur
    have h2 : s.pc + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 4 * (cur - tgt))) =
        base + BitVec.ofNat 64 (4 * tgt) := by
      rw [hpc, signExtend21_ofNat_sub (by omega) (by omega)]
      have hsub : BitVec.ofNat 64 (2 ^ 64 - 4 * (cur - tgt)) =
          -(BitVec.ofNat 64 (4 * (cur - tgt))) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_neg, bv_ofNat_toNat_of_lt (by omega : 4 * (cur - tgt) < 2 ^ 64),
          BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : 2 ^ 64 - 4 * (cur - tgt) < 2 ^ 64)]
      rw [hsub]
      have hsplit : BitVec.ofNat 64 (4 * cur) = BitVec.ofNat 64 (4 * tgt) + BitVec.ofNat 64 (4 * (cur - tgt)) := by
        rw [bv_ofNat_add]; congr 1; omega
      rw [hsplit]
      bv_omega
    rw [h1, h2] at hs
    exact Steps.step hf hs (Steps.refl _)
theorem step_jumpAt {im : Image} {base : Word} {cur tgt : Nat}
    (hcur : cur < 262144) (htgt : tgt < 262144)
    (hc : CodeAt im (base + BitVec.ofNat 64 (4 * cur)) [jumpAt cur tgt])
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * cur)) :
    Steps im s 1 1 (s.setPC (base + BitVec.ofNat 64 (4 * tgt))) := by
  by_cases hle : cur ≤ tgt
  · have hjp : jumpAt cur tgt = encJAL 0#5 (BitVec.ofNat 21 (4 * (tgt - cur))) := by
      simp [jumpAt, hle]
    rw [hjp] at hc
    have heven : (BitVec.ofNat 21 (4 * (tgt - cur))).getLsbD 0 = false := by
      rw [BitVec.getLsbD_ofNat]; simp [Nat.testBit_zero]; omega
    have hf : fetch im s = some (.base (.JAL .x0 (BitVec.ofNat 21 (4 * (tgt - cur))))) := by
      rw [hc.fetch s hpc]; exact decode_encJAL 0#5 _ heven
    have hst := Steps.of_j hf
    have h2 : s.pc + signExtend21 (BitVec.ofNat 21 (4 * (tgt - cur))) =
        base + BitVec.ofNat 64 (4 * tgt) := by
      rw [hpc, signExtend21_ofNat_lt (by omega), pc_add_off]
      congr 2; omega
    rwa [h2] at hst
  · have hjp : jumpAt cur tgt = encJAL 0#5 (BitVec.ofNat 21 (2 ^ 21 - 4 * (cur - tgt))) := by
      simp [jumpAt, hle]
    rw [hjp] at hc
    have heven : (BitVec.ofNat 21 (2 ^ 21 - 4 * (cur - tgt))).getLsbD 0 = false := by
      rw [BitVec.getLsbD_ofNat]; simp [Nat.testBit_zero]; omega
    have hf : fetch im s = some (.base (.JAL .x0 (BitVec.ofNat 21 (2 ^ 21 - 4 * (cur - tgt))))) := by
      rw [hc.fetch s hpc]; exact decode_encJAL 0#5 _ heven
    have hst := Steps.of_j hf
    have h2 : s.pc + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 4 * (cur - tgt))) =
        base + BitVec.ofNat 64 (4 * tgt) := by
      rw [hpc, signExtend21_ofNat_sub (by omega) (by omega)]
      have hsub : BitVec.ofNat 64 (2 ^ 64 - 4 * (cur - tgt)) =
          -(BitVec.ofNat 64 (4 * (cur - tgt))) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_neg, bv_ofNat_toNat_of_lt (by omega : 4 * (cur - tgt) < 2 ^ 64),
          BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : 2 ^ 64 - 4 * (cur - tgt) < 2 ^ 64)]
      rw [hsub]
      have hsplit : BitVec.ofNat 64 (4 * cur) = BitVec.ofNat 64 (4 * tgt) + BitVec.ofNat 64 (4 * (cur - tgt)) := by
        rw [bv_ofNat_add]; congr 1; omega
      rw [hsplit]
      bv_omega
    rwa [h2] at hst
theorem step_callAbs {im : Image} {base : Word} {cur : Nat}
    (hlim : cur < 262144)
    (hc : CodeAt im (base + BitVec.ofNat 64 (4 * cur)) [callAtAbs cur])
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * cur)) :
    Steps im s 1 1
      ((s.setReg .x31 (base + BitVec.ofNat 64 (4 * (cur + 1)))).setPC
        (base + BitVec.ofNat 64 (4 * IDX_MULADD_ABS))) :=
  step_callAt hlim (by decide) hc s hpc
theorem step_jumpAbs {im : Image} {base : Word} {cur : Nat}
    (hlim : cur < 262144)
    (hc : CodeAt im (base + BitVec.ofNat 64 (4 * cur)) [jumpAtAbs cur])
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * cur)) :
    Steps im s 1 1 (s.setPC (base + BitVec.ofNat 64 (4 * IDX_EMIT_VAR_ABS))) :=
  step_jumpAt hlim (by decide) hc s hpc
theorem step_callVar {im : Image} {base : Word} {cur : Nat}
    (hlim : cur < 262144)
    (hc : CodeAt im (base + BitVec.ofNat 64 (4 * cur)) [callAtVar cur])
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * cur)) :
    Steps im s 1 1
      ((s.setReg .x31 (base + BitVec.ofNat 64 (4 * (cur + 1)))).setPC
        (base + BitVec.ofNat 64 (4 * IDX_EMIT_VAR_ABS))) :=
  step_callAt hlim (by decide) hc s hpc
theorem step_ret_t6 {im : Image} {pc : Word}
    (hc : CodeAt im pc [W_RET_T6]) (s : MachineState) (hpc : s.pc = pc) :
    Steps im s 1 1 (s.setPC (s.getReg .x31 &&& ~~~1#64)) := by
  have hf : fetch im s = some (.base (.JALR .x0 .x31 0#12)) := by
    rw [hc.fetch s hpc, decode_ret_t6]
  have hs : ordinaryStep s (.base (.JALR .x0 .x31 0#12)) =
      some (s.setPC (s.getReg .x31 &&& ~~~1#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr,
      MachineState.setReg, signExtend12]
  exact Steps.step hf hs (Steps.refl _)
theorem step_callAtT5 {im : Image} {base : Word} {cur tgt : Nat}
    (hcur : cur < 262144) (htgt : tgt < 262144)
    (hc : CodeAt im (base + BitVec.ofNat 64 (4 * cur)) [callAtT5 cur tgt])
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * cur)) :
    Steps im s 1 1
      ((s.setReg .x30 (base + BitVec.ofNat 64 (4 * (cur + 1)))).setPC
        (base + BitVec.ofNat 64 (4 * tgt))) := by
  by_cases hle : cur ≤ tgt
  · have hcall : callAtT5 cur tgt = encJAL 30#5 (BitVec.ofNat 21 (4 * (tgt - cur))) := by
      simp [callAtT5, hle]
    rw [hcall] at hc
    have heven : (BitVec.ofNat 21 (4 * (tgt - cur))).getLsbD 0 = false := by
      rw [BitVec.getLsbD_ofNat]; simp [Nat.testBit_zero]; omega
    have hf : fetch im s = some (.base (.JAL .x30 (BitVec.ofNat 21 (4 * (tgt - cur))))) := by
      rw [hc.fetch s hpc]; exact decode_encJAL 30#5 _ heven
    have hs : ordinaryStep s (.base (.JAL .x30 (BitVec.ofNat 21 (4 * (tgt - cur))))) =
        some ((s.setReg .x30 (s.pc + 4#64)).setPC (s.pc + signExtend21 (BitVec.ofNat 21 (4 * (tgt - cur))))) := by
      simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]
    have h1 : s.pc + 4#64 = base + BitVec.ofNat 64 (4 * (cur + 1)) := by
      rw [hpc]; exact pc_add4 base cur
    have h2 : s.pc + signExtend21 (BitVec.ofNat 21 (4 * (tgt - cur))) =
        base + BitVec.ofNat 64 (4 * tgt) := by
      rw [hpc, signExtend21_ofNat_lt (by omega), pc_add_off]
      congr 1; apply congrArg (BitVec.ofNat 64); omega
    rw [h1, h2] at hs
    exact Steps.step hf hs (Steps.refl _)
  · have hcall : callAtT5 cur tgt = encJAL 30#5 (BitVec.ofNat 21 (2 ^ 21 - 4 * (cur - tgt))) := by
      simp [callAtT5, hle]
    rw [hcall] at hc
    have heven : (BitVec.ofNat 21 (2 ^ 21 - 4 * (cur - tgt))).getLsbD 0 = false := by
      rw [BitVec.getLsbD_ofNat]; simp [Nat.testBit_zero]; omega
    have hf : fetch im s = some (.base (.JAL .x30 (BitVec.ofNat 21 (2 ^ 21 - 4 * (cur - tgt))))) := by
      rw [hc.fetch s hpc]; exact decode_encJAL 30#5 _ heven
    have hs : ordinaryStep s (.base (.JAL .x30 (BitVec.ofNat 21 (2 ^ 21 - 4 * (cur - tgt))))) =
        some ((s.setReg .x30 (s.pc + 4#64)).setPC (s.pc + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 4 * (cur - tgt))))) := by
      simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]
    have h1 : s.pc + 4#64 = base + BitVec.ofNat 64 (4 * (cur + 1)) := by
      rw [hpc]; exact pc_add4 base cur
    have h2 : s.pc + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 4 * (cur - tgt))) =
        base + BitVec.ofNat 64 (4 * tgt) := by
      rw [hpc, signExtend21_ofNat_sub (by omega) (by omega)]
      have hsub : BitVec.ofNat 64 (2 ^ 64 - 4 * (cur - tgt)) =
          -(BitVec.ofNat 64 (4 * (cur - tgt))) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_neg, bv_ofNat_toNat_of_lt (by omega : 4 * (cur - tgt) < 2 ^ 64),
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 ^ 64 - 4 * (cur - tgt) < 2 ^ 64)]
      rw [hsub]
      have hdiff : BitVec.ofNat 64 (4 * tgt) + BitVec.ofNat 64 (4 * (cur - tgt)) =
          BitVec.ofNat 64 (4 * cur) := by
        rw [bv_ofNat_add]; congr 1; omega
      rw [← hdiff]; bv_omega
    rw [h1, h2] at hs
    exact Steps.step hf hs (Steps.refl _)
theorem decode_ret_t5 : decodeInstruction W_RET_T5 = some (.base (.JALR .x0 .x30 0#12)) := rfl
theorem step_ret_t5 {im : Image} {pc : Word}
    (hc : CodeAt im pc [W_RET_T5]) (s : MachineState) (hpc : s.pc = pc) :
    Steps im s 1 1 (s.setPC (s.getReg .x30 &&& ~~~1#64)) := by
  have hf : fetch im s = some (.base (.JALR .x0 .x30 0#12)) := by
    rw [hc.fetch s hpc, decode_ret_t5]
  have hs : ordinaryStep s (.base (.JALR .x0 .x30 0#12)) =
      some (s.setPC (s.getReg .x30 &&& ~~~1#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr,
      MachineState.setReg, signExtend12]
  exact Steps.step hf hs (Steps.refl _)
structure BitBuf (s : MachineState) (P N : Nat) : Prop where
  lt    : N < 2 ^ P
  bound : P ≤ 22024
  dst   : s.getReg .x15 = BitVec.ofNat 64 (80 + 8 * (P / 64))
  acc   : s.getReg .x16 = BitVec.ofNat 64 (N / 2 ^ (64 * (P / 64)))
  bc    : s.getReg .x17 = BitVec.ofNat 64 (P % 64)
  words : ∀ w < P / 64, s.getMem (BitVec.ofNat 64 (80 + 8 * w)) = BitVec.ofNat 64 (N / 2 ^ (64 * w))
theorem BitBuf.setPC {s : MachineState} {P N : Nat} (h : BitBuf s P N) (pc : Word) :
    BitBuf (s.setPC pc) P N :=
  ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩
theorem BitBuf.acc_lt {s : MachineState} {P N : Nat} (h : BitBuf s P N) :
    N / 2 ^ (64 * (P / 64)) < 2 ^ (P % 64) := by
  apply Nat.div_lt_of_lt_mul
  rw [← pow_add, show 64 * (P / 64) + P % 64 = P by omega]
  exact h.lt
theorem BitBuf.of_frame {s t : MachineState} {P N : Nat} {rs : List (Nat × Nat)}
    (h : BitBuf s P N)
    (h15 : t.getReg .x15 = s.getReg .x15)
    (h16 : t.getReg .x16 = s.getReg .x16)
    (h17 : t.getReg .x17 = s.getReg .x17)
    (hm : MemEqOutside rs s t)
    (hdisj : ∀ r ∈ rs, 2840 ≤ r.1 ∨ r.2 ≤ 80) : BitBuf t P N where
  lt := h.lt
  bound := h.bound
  dst := h15.trans h.dst
  acc := h16.trans h.acc
  bc := h17.trans h.bc
  words w hw := by
    have hlt : 80 + 8 * w < 2840 := by have := h.bound; omega
    have hwa : (BitVec.ofNat 64 (80 + 8 * w)).toNat = 80 + 8 * w := bv_ofNat_toNat_of_lt (by omega)
    rw [hm _ (fun r hr => by rcases hdisj r hr with h1 | h2 <;> (rw [hwa]; omega))]
    exact h.words w hw
theorem append_lt {P W N v : Nat} (hN : N < 2 ^ P) (hv : v < 2 ^ W) :
    N + v * 2 ^ P < 2 ^ (P + W) := by
  rw [pow_add]
  have h1 : (v + 1) * 2 ^ P ≤ 2 ^ W * 2 ^ P := Nat.mul_le_mul_right _ hv
  rw [Nat.add_mul, Nat.one_mul] at h1
  rw [Nat.mul_comm (2 ^ P) (2 ^ W)]
  omega
theorem testBit_append {P N v k : Nat} (hN : N < 2 ^ P) :
    (N + v * 2 ^ P).testBit k = if k < P then N.testBit k else v.testBit (k - P) := by
  rw [← nat_lor_eq_add_of_shift hN, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hk : k < P
  · have hge : ¬ (P ≤ k) := by omega
    simp [hk, hge]
  · have hge : P ≤ k := by omega
    have hN0 : N.testBit k = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hN (Nat.pow_le_pow_right (by decide) hge))
    simp [hk, hge, hN0]
theorem word_below_append {P N v w : Nat} (hw : w < P / 64) :
    BitVec.ofNat 64 ((N + v * 2 ^ P) / 2 ^ (64 * w)) = BitVec.ofNat 64 (N / 2 ^ (64 * w)) := by
  have hd : P = 64 * w + (64 + (P - 64 * (w + 1))) := by omega
  have hpow : 2 ^ P = (2 ^ (P - 64 * (w + 1)) * 2 ^ 64) * 2 ^ (64 * w) := by
    conv_lhs => rw [hd, pow_add, pow_add]
    ring
  rw [hpow, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (by positivity)]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  rw [show v * (2 ^ (P - 64 * (w + 1)) * 2 ^ 64) = (v * 2 ^ (P - 64 * (w + 1))) * 2 ^ 64 by ring,
    Nat.add_mul_mod_self_right]
theorem word_cur_append {P N v : Nat} (hN : N < 2 ^ P) (hv : v < 2 ^ 64) :
    BitVec.ofNat 64 (N / 2 ^ (64 * (P / 64))) ||| (BitVec.ofNat 64 v <<< (P % 64)) =
      BitVec.ofNat 64 ((N + v * 2 ^ P) / 2 ^ (64 * (P / 64))) := by
  set q := P / 64
  set bc := P % 64
  have hbc : bc < 64 := Nat.mod_lt _ (by decide)
  have hacc : N / 2 ^ (64 * q) < 2 ^ bc := by
    apply Nat.div_lt_of_lt_mul; rw [← pow_add, show 64 * q + bc = P by omega]; exact hN
  have hpow : 2 ^ P = 2 ^ bc * 2 ^ (64 * q) := by
    rw [← pow_add, show bc + 64 * q = P by omega]
  have hdiv : (N + v * 2 ^ P) / 2 ^ (64 * q) = N / 2 ^ (64 * q) + v * 2 ^ bc := by
    rw [hpow, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (by positivity)]
  rw [hdiv]
  have h64 : (2 : Nat) ^ 64 = 2 ^ (64 - bc) * 2 ^ bc := by rw [← pow_add]; congr 1; omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (lt_trans hacc (Nat.pow_lt_pow_right (by decide) hbc)),
    bv_ofNat_toNat_of_lt hv, Nat.shiftLeft_eq, h64, Nat.mul_mod_mul_right,
    ← Nat.shiftLeft_eq, nat_lor_eq_add_of_shift hacc, BitVec.toNat_ofNat]
  have hvsplit : v = v % 2 ^ (64 - bc) + v / 2 ^ (64 - bc) * 2 ^ (64 - bc) := by
    have := (Nat.mod_add_div v (2 ^ (64 - bc))).symm; rw [Nat.mul_comm] at this; exact this
  conv_rhs => rw [hvsplit]
  have hrew : N / 2 ^ (64 * q) + (v % 2 ^ (64 - bc) + v / 2 ^ (64 - bc) * 2 ^ (64 - bc)) * 2 ^ bc =
      (N / 2 ^ (64 * q) + v % 2 ^ (64 - bc) * 2 ^ bc) + v / 2 ^ (64 - bc) * 2 ^ 64 := by
    rw [h64]; ring
  rw [hrew, Nat.add_mul_mod_self_right]
  symm
  exact Nat.mod_eq_of_lt (by
    have hlt1 : v % 2 ^ (64 - bc) + 1 ≤ 2 ^ (64 - bc) := Nat.mod_lt _ (by positivity)
    have hlt2 : (v % 2 ^ (64 - bc) + 1) * 2 ^ bc ≤ 2 ^ (64 - bc) * 2 ^ bc := Nat.mul_le_mul_right _ hlt1
    rw [Nat.add_mul, Nat.one_mul, ← h64] at hlt2
    linarith)
theorem acc_next_append {P N v : Nat} (hN : N < 2 ^ P) :
    (N + v * 2 ^ P) / 2 ^ (64 * (P / 64 + 1)) = v / 2 ^ (64 - P % 64) := by
  set q := P / 64
  set bc := P % 64
  have hbc : bc < 64 := Nat.mod_lt _ (by decide)
  have hacc : N / 2 ^ (64 * q) < 2 ^ bc := by
    apply Nat.div_lt_of_lt_mul; rw [← pow_add, show 64 * q + bc = P by omega]; exact hN
  have hpow : 2 ^ P = 2 ^ bc * 2 ^ (64 * q) := by
    rw [← pow_add, show bc + 64 * q = P by omega]
  have h64 : 2 ^ (64 * (q + 1)) = 2 ^ (64 * q) * (2 ^ bc * 2 ^ (64 - bc)) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  rw [h64, ← Nat.div_div_eq_div_mul, hpow, ← Nat.mul_assoc,
    Nat.add_mul_div_right _ _ (by positivity), ← Nat.div_div_eq_div_mul,
    Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hacc, Nat.zero_add]
theorem bv_xori_neg1_mod64 (bc : Nat) (hbc : bc < 64) :
    (BitVec.ofNat 64 bc ^^^ 0xffffffffffffffff#64).toNat % 64 = 63 - bc := by
  have hnot : BitVec.ofNat 64 bc ^^^ 0xffffffffffffffff#64 = ~~~ (BitVec.ofNat 64 bc) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_not,
      show (0xffffffffffffffff#64 : Word) = BitVec.allOnes 64 from rfl,
      BitVec.getLsbD_allOnes, decide_eq_true hi, Bool.true_and, Bool.xor_true]
  rw [hnot]
  have hsum : (~~~ (BitVec.ofNat 64 bc)).toNat = 2 ^ 64 - 1 - bc := by
    have h := BitVec.toNat_not (x := BitVec.ofNat 64 bc)
    rw [bv_ofNat_toNat_of_lt (by omega : bc < 2 ^ 64)] at h
    exact h
  rw [hsum]; omega
shrincs_block symUnpack := symRun {} unpackCode 0x1000#64 16
private theorem indepUnpack :
    allPcIndep unpackCode = true := rfl
private theorem presUnpack :
    regFilePreserved [.x5, .x6, .x11, .x12]
      symUnpack.res.st.regs = true := rfl
theorem unpack_run {im : Image} {base : Word}
    (hc : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_UNPACK))
      unpackCode)
    (s : MachineState)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * IDX_UNPACK))
    (m wh k : Nat)
    (hx10 : s.getReg .x10 =
      (((arg20 m wh (8 * (143 + k))).zeroExtend 32 <<< 12).signExtend 64))
    (hg : GoodArg m wh k) :
    ∃ t, Steps im s 9 9 t ∧
      t.pc = base + BitVec.ofNat 64 (4 * IDX_PACK_PATH) ∧
      t.getReg .x12 = BitVec.ofNat 64 m ∧
      t.getReg .x5 = BitVec.ofNat 64 wh ∧
      t.getReg .x11 = BitVec.ofNat 64 (8 * (143 + k)) ∧
      RegsPreserved [.x5, .x6, .x11, .x12] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hobl : symUnpack.res.obligs s := by
    simp [Result.obligs, symUnpack.res, Oblig.all]
  have hst := symRun_reloc symUnpack indepUnpack hc s hpc hobl
  set t := symUnpack.res.st.toState s
    (symUnpack.res.pc.eval s +
      ((base + BitVec.ofNat 64 (4 * IDX_UNPACK)) - 0x1000#64)) with ht
  have hreg : RegsPreserved [.x5, .x6, .x11, .x12] s t :=
    SymState.regsPreserved presUnpack s _
  have hmem : ∀ a, t.getMem a = s.getMem a :=
    SymState.memEq_of_nil rfl s _
  simp only [GoodArg] at hg
  obtain ⟨hm, hwh, hdig⟩ := hg
  refine ⟨t,
    Steps.of_eq hst (by simp [symUnpack.res]) (by simp [symUnpack.res]),
    ?_, ?_, ?_, ?_, hreg, hmem⟩
  · simp only [ht, SymState.toState_pc, symUnpack.res, E.eval]
    exact bv_reloc_off base (BitVec.ofNat 64 (4 * IDX_UNPACK))
      _ _ (by decide)
  · simp only [ht, SymState.toState_getReg, symUnpack.res,
      RegFile.get, E.eval, BinOp.eval, hx10]
    exact hm
  · simp only [ht, SymState.toState_getReg, symUnpack.res,
      RegFile.get, E.eval, BinOp.eval, hx10]
    exact hwh
  · simp only [ht, SymState.toState_getReg, symUnpack.res,
      RegFile.get, E.eval, BinOp.eval, hx10]
    exact hdig
shrincs_block symEmit64 := symRun {} hlp_emit64 0x1000#64 16
private theorem indepEmit64 : allPcIndep hlp_emit64 = true := rfl
private theorem presEmit64 : regFilePreserved [.x5, .x15, .x16] symEmit64.res.st.regs = true := rfl
theorem emit64_run {im : Image} {pc : Word} (hc : CodeAt im pc hlp_emit64)
    (s : MachineState) (hpc : s.pc = pc)
    (P N : Nat) (hbuf : BitBuf s P N) (hP : P + 64 ≤ 22024) (v : Word) (hx10 : s.getReg .x10 = v) :
    ∃ t, Steps im s 7 7 t ∧
      t.pc = pc + 28#64 ∧
      RegsPreserved [.x5, .x15, .x16] s t ∧
      MemEqOutside [(80, 80 + S_BYTES)] s t ∧
      BitBuf t (P + 64) (N + v.toNat * 2 ^ P) := by
  have hq_le : P / 64 ≤ 343 := by omega
  have hdst_lt : 80 + 8 * (P / 64) < 2832 := by omega
  have hdst_toNat : (BitVec.ofNat 64 (80 + 8 * (P / 64))).toNat = 80 + 8 * (P / 64) :=
    bv_ofNat_toNat_of_lt (by omega)
  have hobl : symEmit64.res.obligs s := by
    simp only [Result.obligs, symEmit64.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hbuf.dst,
      BitVec.add_zero, and_true]
    exact accessValid_of_nat _ 8 (by rw [hdst_toNat]; unfold MEMORY_BYTES; omega)
      (by rw [hdst_toNat]; omega)
  have hst := symRun_reloc symEmit64 indepEmit64 hc s hpc hobl
  set t := symEmit64.res.st.toState s (symEmit64.res.pc.eval s + (pc - 0x1000#64)) with ht
  have hbc : P % 64 < 64 := Nat.mod_lt _ (by decide)
  have hbc_toNat : (BitVec.ofNat 64 (P % 64)).toNat = P % 64 := bv_ofNat_toNat_of_lt (by omega)
  have hreg : RegsPreserved [.x5, .x15, .x16] s t := SymState.regsPreserved presEmit64 s _
  have hmem : MemEqOutside [(80, 80 + S_BYTES)] s t := by
    apply SymState.memEqOutside s _
    intro kv hkv a ha
    have h0 := ha (80, 80 + S_BYTES) (by simp)
    simp only [symEmit64.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl
    intro heq; have := congrArg BitVec.toNat heq
    simp only [Addr.eval, E.eval, hbuf.dst, BitVec.add_zero, hdst_toNat] at this
    unfold S_BYTES at h0; omega
  have hv_ofNat : BitVec.ofNat 64 v.toNat = v := by simp
  refine ⟨t, Steps.of_eq hst (by simp [symEmit64.res]) (by simp [symEmit64.res]),
    by simp only [ht, SymState.toState_pc, symEmit64.res, E.eval]; exact bv_reloc_eq pc _ _ rfl,
    hreg, hmem, ?_⟩
  refine ⟨append_lt hbuf.lt v.isLt, hP, ?_, ?_, ?_, ?_⟩
  · simp only [ht, SymState.toState_getReg, symEmit64.res, RegFile.get, E.eval, BinOp.eval, hbuf.dst]
    rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
    congr 1; omega
  · simp only [ht, SymState.toState_getReg, symEmit64.res, RegFile.get, E.eval, BinOp.eval,
      hx10, hbuf.bc]
    rw [bv_xori_neg1_mod64 (P % 64) hbc, show (1#64 : Word).toNat % 64 = 1 from rfl,
      show (P + 64) / 64 = P / 64 + 1 by omega, acc_next_append hbuf.lt]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
      ← pow_add, show 1 + (63 - P % 64) = 64 - P % 64 by omega,
      bv_ofNat_toNat_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) v.isLt)]
  · rw [hreg .x17 (by decide), hbuf.bc]; congr 1; omega
  · intro w hw
    have hq1 : (P + 64) / 64 = P / 64 + 1 := by omega
    rw [hq1] at hw
    by_cases hweq : w = P / 64
    · subst hweq
      simp only [ht, SymState.toState_getMem, symEmit64.res, memEval, Addr.eval, E.eval,
        BinOp.eval, hbuf.dst, hbuf.acc, hbuf.bc, hx10, BitVec.add_zero, ↓reduceIte,
        hbc_toNat, Nat.mod_eq_of_lt hbc]
      simpa [hv_ofNat] using word_cur_append hbuf.lt v.isLt
    · have hwlt : w < P / 64 := by omega
      have hne : BitVec.ofNat 64 (80 + 8 * w) ≠ BitVec.ofNat 64 (80 + 8 * (P / 64)) := by
        intro heq; have := congrArg BitVec.toNat heq
        rw [bv_ofNat_toNat_of_lt (by omega), hdst_toNat] at this; omega
      simp only [ht, SymState.toState_getMem, symEmit64.res, memEval, Addr.eval, E.eval,
        hbuf.dst, BitVec.add_zero, if_neg hne]
      rw [hbuf.words w hwlt, word_below_append hwlt]
shrincs_block symEmitVarHi := symRun {} hlp_emit_var_hi 0x1000#64 12
private theorem indepEmitVarHi : allPcIndep hlp_emit_var_hi = true := rfl
private theorem presEmitVarHi : regFilePreserved [.x5, .x16, .x17] symEmitVarHi.res.st.regs = true := rfl
shrincs_block symEmitVarLo := symRun {} hlp_emit_var_lo 0x1000#64 12
private theorem indepEmitVarLo : allPcIndep hlp_emit_var_lo = true := rfl
private theorem presEmitVarLo : regFilePreserved [.x5, .x15, .x16, .x17] symEmitVarLo.res.st.regs = true := rfl
theorem emit_var_body_run {im : Image} {pc : Word}
    (hcHi : CodeAt im pc hlp_emit_var_hi)
    (hcLo : CodeAt im (pc + 20#64) hlp_emit_var_lo)
    (s : MachineState) (hpc : s.pc = pc)
    (P N W : Nat) (hbuf : BitBuf s P N)
    (hW1 : 1 ≤ W) (hW63 : W ≤ 63) (hPW : P + W ≤ 22024)
    (v : Word) (hv : v.toNat < 2 ^ W)
    (hx11 : s.getReg .x11 = v) (hx12 : s.getReg .x12 = BitVec.ofNat 64 W) :
    ∃ t k, (k = 5 ∨ k = 10) ∧ Steps im s k k t ∧
      t.pc = pc + 40#64 ∧
      RegsPreserved [.x5, .x15, .x16, .x17] s t ∧
      MemEqOutside [(80, 80 + S_BYTES)] s t ∧
      BitBuf t (P + W) (N + v.toNat * 2 ^ P) := by
  have hbc : P % 64 < 64 := Nat.mod_lt _ (by decide)
  have hbc_toNat : (BitVec.ofNat 64 (P % 64)).toNat = P % 64 := bv_ofNat_toNat_of_lt (by omega)
  have hobl1 : symEmitVarHi.res.obligs s := by
    simp [Result.obligs, symEmitVarHi.res, Oblig.all]
  have hst1 := symRun_reloc symEmitVarHi indepEmitVarHi hcHi s hpc hobl1
  set u := symEmitVarHi.res.st.toState s (symEmitVarHi.res.pc.eval s + (pc - 0x1000#64)) with hu
  have hreg1 : RegsPreserved [.x5, .x16, .x17] s u :=
    SymState.regsPreserved presEmitVarHi s _
  have hmem1 : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have hadd_bc : BitVec.ofNat 64 (P % 64) + BitVec.ofNat 64 W = BitVec.ofNat 64 (P % 64 + W) :=
    bv_ofNat_add _ _
  have hu16 : u.getReg .x16 = BitVec.ofNat 64 (N / 2 ^ (64 * (P / 64))) ||| (v <<< (P % 64)) := by
    simp only [hu, SymState.toState_getReg, symEmitVarHi.res, RegFile.get, E.eval, BinOp.eval,
      hbuf.acc, hbuf.bc, hx11, hbc_toNat, Nat.mod_eq_of_lt hbc]
  have hu17 : u.getReg .x17 = BitVec.ofNat 64 (P % 64 + W) := by
    simp only [hu, SymState.toState_getReg, symEmitVarHi.res, RegFile.get, E.eval, BinOp.eval,
      hbuf.bc, hx12, hadd_bc]
  have hv_ofNat : BitVec.ofNat 64 v.toNat = v := by simp
  have hacc_lt : N / 2 ^ (64 * (P / 64)) < 2 ^ (P % 64) := hbuf.acc_lt
  by_cases hlt64 : P % 64 + W < 64
  · -- Fast path: no flush, BNE taken to pc + 40
    have hult : (BitVec.ofNat 64 (P % 64 + W)).ult 64#64 = true := by
      rw [BitVec.ult, bv_ofNat_toNat_of_lt (by omega), show (64#64 : Word).toNat = 64 from rfl,
        decide_eq_true hlt64]
    have hupc : u.pc = pc + 40#64 := by
      simp only [hu, SymState.toState_pc, symEmitVarHi.res, E.eval, BinOp.eval, CmpOp.eval,
        hbuf.bc, hx12, hadd_bc, hult, ↓reduceIte]
      exact bv_reloc_eq pc _ _ rfl
    refine ⟨u, 5, Or.inl rfl,
      Steps.of_eq hst1 (by simp [symEmitVarHi.res]) (by simp [symEmitVarHi.res]),
      hupc, hreg1.mono (by decide), fun a _ => hmem1 a, ?_⟩
    have hqeq : (P + W) / 64 = P / 64 := by omega
    have hmeq : (P + W) % 64 = P % 64 + W := by omega
    refine ⟨append_lt hbuf.lt hv, hPW, ?_, ?_, ?_, ?_⟩
    · rw [hreg1 .x15 (by decide), hbuf.dst, hqeq]
    · rw [hu16, hqeq]
      conv_lhs => rw [← hv_ofNat]
      have hprod : v.toNat * 2 ^ (P % 64) < 2 ^ 64 := by
        have h1 : v.toNat * 2 ^ (P % 64) < 2 ^ W * 2 ^ (P % 64) :=
          Nat.mul_lt_mul_of_pos_right hv (by positivity)
        rw [← pow_add] at h1
        exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))
      rw [bv_or_shift_eq_add hacc_lt (by omega) hprod]
      have hpow : 2 ^ P = 2 ^ (P % 64) * 2 ^ (64 * (P / 64)) := by
        rw [← pow_add, show P % 64 + 64 * (P / 64) = P by omega]
      rw [hpow, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (by positivity)]
    · rw [hu17, hmeq]
    · intro w hw; rw [hqeq] at hw
      rw [hmem1, hbuf.words w hw, word_below_append hw]
  · -- Slow path: flush word at dst, fall through to hlp_emit_var_lo
    have hge64 : 64 ≤ P % 64 + W := by omega
    have hult : (BitVec.ofNat 64 (P % 64 + W)).ult 64#64 = false := by
      rw [BitVec.ult, bv_ofNat_toNat_of_lt (by omega), show (64#64 : Word).toNat = 64 from rfl,
        decide_eq_false (by omega)]
    have hupc : u.pc = pc + 20#64 := by
      simp only [hu, SymState.toState_pc, symEmitVarHi.res, E.eval, BinOp.eval, CmpOp.eval,
        hbuf.bc, hx12, hadd_bc, hult, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_eq pc _ _ rfl
    have hu15 : u.getReg .x15 = BitVec.ofNat 64 (80 + 8 * (P / 64)) := by
      rw [hreg1 .x15 (by decide), hbuf.dst]
    have hq_le : P / 64 ≤ 343 := by omega
    have hdst_toNat : (BitVec.ofNat 64 (80 + 8 * (P / 64))).toNat = 80 + 8 * (P / 64) :=
      bv_ofNat_toNat_of_lt (by omega)
    have hobl2 : symEmitVarLo.res.obligs u := by
      simp only [Result.obligs, symEmitVarLo.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
        hu15, BitVec.add_zero, and_true]
      exact accessValid_of_nat _ 8 (by rw [hdst_toNat]; unfold MEMORY_BYTES; omega)
        (by rw [hdst_toNat]; omega)
    have hst2 := symRun_reloc symEmitVarLo indepEmitVarLo hcLo u hupc hobl2
    set t := symEmitVarLo.res.st.toState u (symEmitVarLo.res.pc.eval u + ((pc + 20#64) - 0x1000#64)) with ht
    have hreg2 : RegsPreserved [.x5, .x15, .x16, .x17] u t := SymState.regsPreserved presEmitVarLo u _
    have hmem2 : MemEqOutside [(80, 80 + S_BYTES)] u t := by
      apply SymState.memEqOutside u _
      intro kv hkv a ha
      have h0 := ha (80, 80 + S_BYTES) (by simp)
      simp only [symEmitVarLo.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl
      intro heq; have := congrArg BitVec.toNat heq
      simp only [Addr.eval, E.eval, hu15, BitVec.add_zero, hdst_toNat] at this
      unfold S_BYTES at h0; omega
    have hqeq : (P + W) / 64 = P / 64 + 1 := by omega
    have hmeq : (P + W) % 64 = P % 64 + W - 64 := by omega
    have hsub64 : BitVec.ofNat 64 (P % 64 + W) + 0xffffffffffffffc0#64 =
        BitVec.ofNat 64 (P % 64 + W - 64) := by
      rw [show (0xffffffffffffffc0#64 : Word) = -BitVec.ofNat 64 64 from by decide,
        ← BitVec.sub_eq_add_neg, bv_ofNat_sub hge64 (by omega)]
    have hsub_sh : BitVec.ofNat 64 W - BitVec.ofNat 64 (P % 64 + W - 64) =
        BitVec.ofNat 64 (64 - P % 64) := by
      rw [bv_ofNat_sub (by omega) (by omega)]; congr 1; omega
    refine ⟨t, 10, Or.inr rfl,
      Steps.of_eq (hst1.trans hst2) (by simp [symEmitVarHi.res, symEmitVarLo.res])
        (by simp [symEmitVarHi.res, symEmitVarLo.res]),
      by simp only [ht, SymState.toState_pc, symEmitVarLo.res, E.eval]
         exact bv_reloc_off pc 20#64 _ _ rfl,
      hreg1.trans hreg2 (by decide) (fun _ h => h),
      fun a ha => (hmem2 a ha).trans (hmem1 a), ?_⟩
    refine ⟨append_lt hbuf.lt hv, hPW, ?_, ?_, ?_, ?_⟩
    · simp only [ht, SymState.toState_getReg, symEmitVarLo.res, RegFile.get, E.eval, BinOp.eval,
        hu15, hqeq]
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]; congr 1
    · simp only [ht, SymState.toState_getReg, symEmitVarLo.res, RegFile.get, E.eval, BinOp.eval,
        hreg1 .x11 (by decide), hreg1 .x12 (by decide), hx11, hx12, hu17, hsub64, hsub_sh, hqeq]
      rw [bv_ofNat_toNat_of_lt (by omega : 64 - P % 64 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 64 - P % 64 < 64), acc_next_append hbuf.lt]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
        bv_ofNat_toNat_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) v.isLt)]
    · simp only [ht, SymState.toState_getReg, symEmitVarLo.res, RegFile.get, E.eval, BinOp.eval,
        hu17, hsub64, hmeq]
    · intro w hw; rw [hqeq] at hw
      by_cases hweq : w = P / 64
      · subst hweq
        simp only [ht, SymState.toState_getMem, symEmitVarLo.res, memEval, Addr.eval, E.eval,
          hu15, hu16, BitVec.add_zero, ↓reduceIte]
        simpa [hv_ofNat] using word_cur_append hbuf.lt v.isLt
      · have hwlt : w < P / 64 := by omega
        have hne : BitVec.ofNat 64 (80 + 8 * w) ≠ BitVec.ofNat 64 (80 + 8 * (P / 64)) := by
          intro heq; have := congrArg BitVec.toNat heq
          rw [bv_ofNat_toNat_of_lt (by omega), hdst_toNat] at this; omega
        simp only [ht, SymState.toState_getMem, symEmitVarLo.res, memEval, Addr.eval, E.eval,
          hu15, BitVec.add_zero, if_neg hne]
        rw [hmem1, hbuf.words w hwlt, word_below_append hwlt]
theorem emit_var_run {im : Image} {pc : Word}
    (hcHi : CodeAt im pc hlp_emit_var_hi)
    (hcLo : CodeAt im (pc + 20#64) hlp_emit_var_lo)
    (hcRet : CodeAt im (pc + 40#64) [W_RET_T6])
    (s : MachineState) (hpc : s.pc = pc)
    (P N W : Nat) (hbuf : BitBuf s P N)
    (hW1 : 1 ≤ W) (hW63 : W ≤ 63) (hPW : P + W ≤ 22024)
    (v : Word) (hv : v.toNat < 2 ^ W)
    (hx11 : s.getReg .x11 = v) (hx12 : s.getReg .x12 = BitVec.ofNat 64 W) :
    ∃ t k, k ≤ 11 ∧ Steps im s k k t ∧
      t.pc = s.getReg .x31 &&& ~~~1#64 ∧
      RegsPreserved [.x5, .x15, .x16, .x17] s t ∧
      MemEqOutside [(80, 80 + S_BYTES)] s t ∧
      BitBuf t (P + W) (N + v.toNat * 2 ^ P) := by
  obtain ⟨u, k, hk, hst1, hupc, hreg1, hmem1, hbuf1⟩ :=
    emit_var_body_run hcHi hcLo s hpc P N W hbuf hW1 hW63 hPW v hv hx11 hx12
  have hst2 := step_ret_t6 hcRet u hupc
  refine ⟨u.setPC (u.getReg .x31 &&& ~~~1#64), k + 1, by omega, hst1.trans hst2,
    by change u.getReg .x31 &&& ~~~1#64 = _; rw [hreg1 .x31 (by decide)],
    hreg1.trans (setPC_regsPreserved _ u _) (fun _ h => h) (fun _ h => h),
    hmem1.trans (fun _ _ => rfl),
    hbuf1.of_frame (rs := []) rfl rfl rfl (fun _ _ => rfl) (fun _ h => by cases h)⟩
theorem emit_pair_run {im : Image} {base : Word}
    (hc64 : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_EMIT_PAIR)) hlp_emit64)
    (hcJump : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_EMIT_VAR)) [jumpAtAbs IDX_EMIT_VAR])
    (hcHi : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_EMIT_VAR_ABS)) hlp_emit_var_hi)
    (hcLo : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_EMIT_VAR_ABS) + 20#64) hlp_emit_var_lo)
    (hcRet : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_EMIT_VAR_ABS) + 40#64) [W_RET_T6])
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * IDX_EMIT_PAIR))
    (P N W : Nat) (hbuf : BitBuf s P N)
    (hW1 : 1 ≤ W) (hW63 : W ≤ 63) (hPW : P + 64 + W ≤ 22024)
    (v0 v1 : Word) (hv1 : v1.toNat < 2 ^ W)
    (hx10 : s.getReg .x10 = v0) (hx11 : s.getReg .x11 = v1)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 W) :
    ∃ t k, k ≤ 19 ∧ Steps im s k k t ∧
      t.pc = s.getReg .x31 &&& ~~~1#64 ∧
      RegsPreserved [.x5, .x15, .x16, .x17] s t ∧
      MemEqOutside [(80, 80 + S_BYTES)] s t ∧
      BitBuf t (P + 64 + W) (N + (v0.toNat + v1.toNat * 2 ^ 64) * 2 ^ P) := by
  obtain ⟨u, hst1, hupc, hreg1, hmem1, hbuf1⟩ :=
    emit64_run hc64 s hpc P N hbuf (by omega) v0 hx10
  have hupc' : u.pc = base + BitVec.ofNat 64 (4 * IDX_EMIT_VAR) := by
    rw [hupc, BitVec.add_assoc, bv_ofNat_add]; rfl
  have hstJ := step_jumpAbs (cur := IDX_EMIT_VAR) (by decide) hcJump u hupc'
  set uj := u.setPC (base + BitVec.ofNat 64 (4 * IDX_EMIT_VAR_ABS)) with huj
  have hregJ : RegsPreserved [.x5, .x15, .x16, .x17] u uj := setPC_regsPreserved _ u _
  have hmemJ : MemEqOutside [(80, 80 + S_BYTES)] u uj := fun a ha => rfl
  have hbufJ : BitBuf uj (P + 64) (N + v0.toNat * 2 ^ P) := hbuf1.setPC _
  obtain ⟨t, k, hk, hst2, htpc, hreg2, hmem2, hbuf2⟩ :=
    emit_var_run hcHi hcLo hcRet uj rfl (P + 64) (N + v0.toNat * 2 ^ P) W hbufJ
      hW1 hW63 hPW v1 hv1 (by rw [hregJ .x11 (by decide), hreg1 .x11 (by decide), hx11])
      (by rw [hregJ .x12 (by decide), hreg1 .x12 (by decide), hx12])
  have hN : N + v0.toNat * 2 ^ P + v1.toNat * 2 ^ (P + 64) =
      N + (v0.toNat + v1.toNat * 2 ^ 64) * 2 ^ P := by
    rw [pow_add]; ring
  rw [hN] at hbuf2
  refine ⟨t, 7 + (1 + k), by omega, hst1.trans (hstJ.trans hst2),
    by rw [htpc, hregJ .x31 (by decide), hreg1 .x31 (by decide)],
    hreg1.trans (hregJ.trans hreg2 (by decide) (fun _ h => h)) (by decide) (fun _ h => h),
    hmem1.trans (hmemJ.trans hmem2), hbuf2⟩
shrincs_block symPackPathPre := symRun {} hlp_pack_path_pre 0x1000#64 16
private theorem indepPackPathPre : allPcIndep hlp_pack_path_pre = true := rfl
private theorem presPackPathPre :
    regFilePreserved [.x10, .x11, .x13, .x29] symPackPathPre.res.st.regs = true := rfl
shrincs_block symPackPathPost := symRun {} hlp_pack_path_post 0x1000#64 16
private theorem indepPackPathPost : allPcIndep hlp_pack_path_post = true := rfl
private theorem presPackPathPost :
    regFilePreserved [.x1, .x5, .x11, .x12, .x13] symPackPathPost.res.st.regs = true := rfl
theorem inMerkle_parts {nd : Node} (h : InMerkle nd) :
    (nodeLo0 nd).toNat + (nodeLo1 nd).toNat * 2 ^ 64 = nd.toNat := by
  have hlt128 : nd.toNat < 2 ^ 128 := by
    have : MERKLE_RADIX < 2 ^ 128 := by decide +kernel
    exact lt_trans h this
  unfold nodeLo0 nodeLo1
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, Nat.shiftRight_eq_div_pow,
    pow_zero, Nat.div_one,
    Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by omega : nd.toNat < 2 ^ 64 * 2 ^ 64))]
  have := Nat.mod_add_div nd.toNat (2 ^ 64)
  rw [Nat.mul_comm] at this
  exact this
theorem bv_ret_base_align {im : Image} {base : Word} {off : Nat} {c : List (BitVec 32)}
    (hc : CodeAt im (base + BitVec.ofNat 64 (4 * off)) c) (hoff : 4 * off < 2 ^ 64)
    (k : Nat) (hk : 4 * k < 2 ^ 64) :
    (base + BitVec.ofNat 64 (4 * k)) &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * k) := by
  have hba : base.toNat % 4 = 0 := by
    have h := hc.2.1
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt hoff] at h
    have h1 : (base.toNat + 4 * off) % 2 ^ 64 % 4 = (base.toNat + 4 * off) % 4 :=
      Nat.mod_mod_of_dvd _ (by decide)
    omega
  apply bv_and_not_one_of_even
  rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt hk]
  have h1 : (base.toNat + 4 * k) % 2 ^ 64 % 2 = (base.toNat + 4 * k) % 2 :=
    Nat.mod_mod_of_dvd _ (by decide)
  omega
theorem pack_path_run {im : Image} {base : Word}
    (hcPP : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_PACK_PATH)) hlp_pack_path)
    (hcPPJmp : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_PACK_PATH_JMP)) [jumpAt IDX_PACK_PATH_JMP IDX_EMIT_PAIR])
    (hcDiv : CodeAt im (base + 0x994#64) CODE_divmod_128_64)
    (hc64 : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_EMIT_PAIR)) hlp_emit64)
    (hcJump : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_EMIT_VAR)) [jumpAtAbs IDX_EMIT_VAR])
    (hcHi : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_EMIT_VAR_ABS)) hlp_emit_var_hi)
    (hcLo : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_EMIT_VAR_ABS) + 20#64) hlp_emit_var_lo)
    (hcRet : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_EMIT_VAR_ABS) + 40#64) [W_RET_T6])
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * IDX_PACK_PATH))
    (P N : Nat) (hbuf : BitBuf s P N)
    (j m wh k : Nat) (hj : j < 36) (hm1 : 1 ≤ m) (hm2 : m < 2048)
    (hwh1 : 1 ≤ wh) (hwh2 : wh ≤ 56) (hk : k < 36) (hPW : P + (64 + wh) ≤ 22024)
    (nd : Node) (hnd : InMerkle nd) (hnode : NodeAt s (BitVec.ofNat 64 (mnodeA j)) nd)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 m)
    (hx5 : s.getReg .x5 = BitVec.ofNat 64 wh)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 (8 * (143 + k)))
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 (mnodeA j))
    (hx14 : s.getReg .x14 = 0x1a20#64)
    (hsp : SFit.stack s 80) :
    ∃ t steps cyc, steps ≤ 684 ∧ cyc ≤ 690 ∧ Steps im s steps cyc t ∧
      t.pc = s.getReg .x31 &&& ~~~1#64 ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x15, .x16, .x17, .x28, .x29] s t ∧
      t.getReg .x13 = BitVec.ofNat 64 (mnodeA (j + 1)) ∧
      t.getMem (BitVec.ofNat 64 (0x1a20 + 8 * (143 + k))) =
        BitVec.ofNat 64 (nd.toNat / m / 2 ^ (64 + wh)) ∧
      MemEqOutside [(80, 80 + S_BYTES), (0x1a20 + 8 * (143 + k), 0x1a20 + 8 * (143 + k) + 8), stk s 80] s t ∧
      BitBuf t (P + (64 + wh)) (N + (nd.toNat / m % 2 ^ (64 + wh)) * 2 ^ P) := by
  have hmnode_al : mnodeA j % 8 = 0 := by unfold mnodeA; omega
  have hmnode_hi : mnodeA j + 16 ≤ 0x1000000 := by unfold mnodeA; omega
  have hsp_al : (s.getReg .x2).toNat % 16 = 0 := hsp.1
  have hsp_lo : 0xf9ff10 ≤ (s.getReg .x2).toNat := by have := hsp.2.1; omega
  have hsp_hi : (s.getReg .x2).toNat ≤ 0xfa0000 := hsp.2.2
  have hsp_sub (d : Nat) (hd0 : 0 < d) (hd : d ≤ 24) :
      s.getReg .x2 + BitVec.ofNat 64 (2 ^ 64 - d) = BitVec.ofNat 64 ((s.getReg .x2).toNat - d) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    omega
  have hsp8 : s.getReg .x2 + 18446744073709551608#64 = BitVec.ofNat 64 ((s.getReg .x2).toNat - 8) :=
    hsp_sub 8 (by decide) (by decide)
  have hsp16 : s.getReg .x2 + 18446744073709551600#64 = BitVec.ofNat 64 ((s.getReg .x2).toNat - 16) :=
    hsp_sub 16 (by decide) (by decide)
  have hsp24 : s.getReg .x2 + 18446744073709551592#64 = BitVec.ofNat 64 ((s.getReg .x2).toNat - 24) :=
    hsp_sub 24 (by decide) (by decide)
  have hav_sp (d : Nat) (hd : d ≤ 24) (hd8 : d % 8 = 0) :
      accessValid (BitVec.ofNat 64 ((s.getReg .x2).toNat - d)) 8 = true :=
    accessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  have hdig_add : (0x1a20#64 : Word) + BitVec.ofNat 64 (8 * (143 + k)) =
      BitVec.ofNat 64 (0x1a20 + 8 * (143 + k)) := by
    rw [show (0x1a20#64 : Word) = BitVec.ofNat 64 0x1a20 from rfl, bv_ofNat_add]
  have hdig_toNat : (0x1a20#64 + BitVec.ofNat 64 (8 * (143 + k))).toNat = 0x1a20 + 8 * (143 + k) := by
    rw [hdig_add]; exact bv_ofNat_toNat_of_lt (by omega)
  have hca_pre : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_PACK_PATH)) hlp_pack_path_pre := by
    have h := CodeAt.sub hcPP 0 7 (by decide)
    simpa only [BitVec.ofNat_eq_ofNat, Nat.mul_zero, BitVec.add_zero, show (hlp_pack_path.drop 0).take 7 = hlp_pack_path_pre from rfl] using h
  have hca_call : CodeAt im (base + BitVec.ofNat 64 (4 * (IDX_PACK_PATH + 7))) [0x8ddfd0ef#32] := by
    have h := CodeAt.sub hcPP 7 1 (by decide)
    rw [BitVec.add_assoc, bv_ofNat_add] at h
    simpa only [show 4 * IDX_PACK_PATH + 4 * 7 = 4 * (IDX_PACK_PATH + 7) from rfl, show (hlp_pack_path.drop 7).take 1 = [0x8ddfd0ef#32] from rfl] using h
  have hca_post : CodeAt im (base + BitVec.ofNat 64 (4 * (IDX_PACK_PATH + 8))) hlp_pack_path_post := by
    have h := CodeAt.sub hcPP 8 8 (by decide)
    rw [BitVec.add_assoc, bv_ofNat_add] at h
    simpa only [show 4 * IDX_PACK_PATH + 4 * 8 = 4 * (IDX_PACK_PATH + 8) from rfl, show (hlp_pack_path.drop 8).take 8 = hlp_pack_path_post from rfl] using h
  have hoblPre : symPackPathPre.res.obligs s := by
    simp only [Result.obligs, symPackPathPre.res, Oblig.all, Oblig.holds,
      Addr.eval, E.eval, BinOp.eval, hx13, BitVec.add_zero, hsp8, hsp16, hsp24,
      Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact hav_sp 8 (by decide) (by decide)
    · exact hav_sp 24 (by decide) (by decide)
    · exact hav_sp 16 (by decide) (by decide)
    · rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
      exact accessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
    · exact accessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  have hstPre := symRun_reloc symPackPathPre indepPackPathPre hca_pre s hpc hoblPre
  set u1 := symPackPathPre.res.st.toState s
    (symPackPathPre.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * IDX_PACK_PATH)) - 0x1000#64)) with hu1
  have hregPre : RegsPreserved [.x10, .x11, .x13, .x29] s u1 := SymState.regsPreserved presPackPathPre s _
  have hmemPre : MemEqOutside [stk s 80] s u1 := by
    apply SymState.memEqOutside s _
    intro kv hkv a ha
    have h0 := ha (stk s 80) (by simp)
    simp only [stk] at h0
    simp only [symPackPathPre.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;> (
      intro heq; have := congrArg BitVec.toNat heq
      simp only [Addr.eval, E.eval, BinOp.eval, hsp8, hsp16, hsp24] at this
      rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega)
  have hu1_pc : u1.pc = base + BitVec.ofNat 64 (4 * (IDX_PACK_PATH + 7)) := by
    simp only [hu1, SymState.toState_pc, symPackPathPre.res, E.eval]
    exact bv_reloc_off base (BitVec.ofNat 64 (4 * IDX_PACK_PATH)) _ _ (by decide)
  have hu1_10 : u1.getReg .x10 = nodeLo0 nd := by
    simp only [hu1, SymState.toState_getReg, symPackPathPre.res, RegFile.get, E.eval, BinOp.eval,
      UnOp.eval, LoadKind.fromWord, hx13, BitVec.add_zero, hnode.1]
  have hu1_11 : u1.getReg .x11 = nodeLo1 nd := by
    simp only [hu1, SymState.toState_getReg, symPackPathPre.res, RegFile.get, E.eval, BinOp.eval,
      UnOp.eval, LoadKind.fromWord, hx13, hnode.2.1]
  have hu1_12 : u1.getReg .x12 = BitVec.ofNat 64 m := (hregPre .x12 (by decide)).trans hx12
  have hu1_29 : u1.getReg .x29 = BitVec.ofNat 64 (0x1a20 + 8 * (143 + k)) := by
    simp only [hu1, SymState.toState_getReg, symPackPathPre.res, RegFile.get, E.eval, BinOp.eval,
      hx14, hx11, hdig_add]
  have hu1_m8 : u1.getMem (BitVec.ofNat 64 ((s.getReg .x2).toNat - 8)) = s.getReg .x1 := by
    simp only [hu1, SymState.toState_getMem, symPackPathPre.res, memEval, Addr.eval, E.eval,
      BinOp.eval, hsp8, ↓reduceIte]
  have hu1_m16 : u1.getMem (BitVec.ofNat 64 ((s.getReg .x2).toNat - 16)) = BitVec.ofNat 64 wh := by
    have hne1 : BitVec.ofNat 64 ((s.getReg .x2).toNat - 16) ≠ BitVec.ofNat 64 ((s.getReg .x2).toNat - 8) := by
      intro h; have := congrArg BitVec.toNat h
      rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega
    have hne2 : BitVec.ofNat 64 ((s.getReg .x2).toNat - 16) ≠ BitVec.ofNat 64 ((s.getReg .x2).toNat - 24) := by
      intro h; have := congrArg BitVec.toNat h
      rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega
    simp only [hu1, SymState.toState_getMem, symPackPathPre.res, memEval, Addr.eval, E.eval,
      BinOp.eval, hsp8, hsp16, hsp24, hne1, hne2, ↓reduceIte, hx5]
  have hu1_m24 : u1.getMem (BitVec.ofNat 64 ((s.getReg .x2).toNat - 24)) = BitVec.ofNat 64 (mnodeA (j + 1)) := by
    have hne1 : BitVec.ofNat 64 ((s.getReg .x2).toNat - 24) ≠ BitVec.ofNat 64 ((s.getReg .x2).toNat - 8) := by
      intro h; have := congrArg BitVec.toNat h
      rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega
    simp only [hu1, SymState.toState_getMem, symPackPathPre.res, memEval, Addr.eval, E.eval,
      BinOp.eval, hsp8, hsp24, hne1, ↓reduceIte, hx13]
    rw [show (32#64 : Word) = BitVec.ofNat 64 32 from rfl, bv_ofNat_add]; congr 1
  have hdecJ : decodeInstruction 0x8ddfd0ef#32 = some (.base (.JAL .x1 2087132#21)) := rfl
  have hfJ : fetch im u1 = some (.base (.JAL .x1 2087132#21)) := by
    rw [hca_call.fetch u1 hu1_pc, hdecJ]
  have hstJcall : Steps im u1 1 1 ((u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 2087132#21)) :=
    Steps.step hfJ (by simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]) (Steps.refl _)
  set u2 := (u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 2087132#21) with hu2
  have hu2_pc : u2.pc = base + 0x994#64 := by
    change u1.pc + signExtend21 2087132#21 = base + 0x994#64
    rw [hu1_pc, BitVec.add_assoc]; congr 1
  have hu2_x1 : u2.getReg .x1 = base + BitVec.ofNat 64 (4 * (IDX_PACK_PATH + 8)) := by
    change ((u1.setReg .x1 (u1.pc + 4#64)).setPC _).getReg .x1 = _
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu1_pc, BitVec.add_assoc]; congr 1
  have hregJ : RegsPreserved [.x1] u1 u2 :=
    (setReg_regsPreserved (by decide) u1 _).trans (setPC_regsPreserved _ _ _) (fun _ h => h) (fun _ h => h)
  have hu2_mem : ∀ a, u2.getMem a = u1.getMem a := fun _ => rfl
  obtain ⟨u3, kDiv, cDiv, hkDiv, hcDiv', hstDiv, hu3_pc, hu3_10, hu3_11, _, hregDiv, hmemDiv⟩ :=
    divmod128_64_spec hcDiv u2 hu2_pc (nodeLo0 nd) (nodeLo1 nd) m (by omega) (by omega)
      ((hregJ .x10 (by decide)).trans hu1_10) ((hregJ .x11 (by decide)).trans hu1_11)
      ((hregJ .x12 (by decide)).trans hu1_12)
  have hu3_pc' : u3.pc = base + BitVec.ofNat 64 (4 * (IDX_PACK_PATH + 8)) := by
    rw [hu3_pc, hu2_x1]
    exact bv_ret_base_align hca_call (by decide) (IDX_PACK_PATH + 8) (by decide)
  have hu3_sp : u3.getReg .x2 = s.getReg .x2 :=
    (hregDiv .x2 (by decide)).trans ((hregJ .x2 (by decide)).trans (hregPre .x2 (by decide)))
  have hu3_29 : u3.getReg .x29 = BitVec.ofNat 64 (0x1a20 + 8 * (143 + k)) :=
    (hregDiv .x29 (by decide)).trans ((hregJ .x29 (by decide)).trans hu1_29)
  have hoblPost : symPackPathPost.res.obligs u3 := by
    simp only [Result.obligs, symPackPathPost.res, Oblig.all, Oblig.holds,
      Addr.eval, E.eval, BinOp.eval, hu3_sp, hu3_29, BitVec.add_zero, hsp8, hsp16, hsp24,
      Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact accessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
    · exact hav_sp 24 (by decide) (by decide)
    · exact hav_sp 16 (by decide) (by decide)
    · exact hav_sp 8 (by decide) (by decide)
  have hstPost := symRun_reloc symPackPathPost indepPackPathPost hca_post u3 hu3_pc' hoblPost
  set u := symPackPathPost.res.st.toState u3
    (symPackPathPost.res.pc.eval u3 + ((base + BitVec.ofNat 64 (4 * (IDX_PACK_PATH + 8))) - 0x1000#64)) with hu
  have hregPost : RegsPreserved [.x1, .x5, .x11, .x12, .x13] u3 u := SymState.regsPreserved presPackPathPost u3 _
  have hu_x1 : u.getReg .x1 = s.getReg .x1 := by
    simp only [hu, SymState.toState_getReg, symPackPathPost.res, RegFile.get, E.eval, BinOp.eval,
      UnOp.eval, LoadKind.fromWord, hu3_sp, hsp8, hmemDiv, hu2_mem, hu1_m8]
  have hreg_u : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x28, .x29] s u := by
    intro r hr
    by_cases hr1 : r = .x1
    · subst hr1; exact hu_x1
    · have hrPost : r ∉ ([.x1, .x5, .x11, .x12, .x13] : List Reg) := by
        intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl
        · exact hr1 rfl
        all_goals exact hr (by decide)
      have hrDiv : r ∉ divmod128Clob := by
        intro h; revert h hr; cases r <;> decide
      have hrJ : r ∉ ([.x1] : List Reg) := by simp [hr1]
      have hrPre : r ∉ ([.x10, .x11, .x13, .x29] : List Reg) := by
        intro h; revert h hr; cases r <;> decide
      exact (hregPost r hrPost).trans ((hregDiv r hrDiv).trans ((hregJ r hrJ).trans (hregPre r hrPre)))
  have hmemPost : MemEqOutside [(0x1a20 + 8 * (143 + k), 0x1a20 + 8 * (143 + k) + 8)] u3 u := by
    apply SymState.memEqOutside u3 _
    intro kv hkv a ha
    have h0 := ha (0x1a20 + 8 * (143 + k), 0x1a20 + 8 * (143 + k) + 8) (by simp)
    simp only [symPackPathPost.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl
    intro heq; have := congrArg BitVec.toNat heq
    simp only [Addr.eval, E.eval, BinOp.eval, hu3_29, BitVec.add_zero] at this
    rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega
  have hmem_u : MemEqOutside [(0x1a20 + 8 * (143 + k), 0x1a20 + 8 * (143 + k) + 8), stk s 80] s u := by
    intro a ha
    have ha1 := ha (0x1a20 + 8 * (143 + k), 0x1a20 + 8 * (143 + k) + 8) (by simp)
    have ha2 := ha (stk s 80) (by simp)
    rw [hmemPost a (by simp [ha1]), hmemDiv a]
    exact hmemPre a (by simp [ha2])
  have hV_eq : (nodeLo0 nd).toNat + (nodeLo1 nd).toNat * 2 ^ 64 = nd.toNat := inMerkle_parts hnd
  set q0 := (nd.toNat / m) % 2 ^ 64
  set q1 := (nd.toNat / m) / 2 ^ 64
  have hq0_lt : q0 < 2 ^ 64 := Nat.mod_lt _ (by positivity)
  have hq1_lt : q1 < 2 ^ 64 := by
    have hnd128 : nd.toNat < 2 ^ 128 := lt_trans hnd (by unfold MERKLE_RADIX; decide +kernel)
    have hq128 : nd.toNat / m < 2 ^ 128 := lt_of_le_of_lt (Nat.div_le_self _ _) hnd128
    exact Nat.div_lt_of_lt_mul (by rw [show (2 : Nat) ^ 64 * 2 ^ 64 = 2 ^ 128 by decide]; exact hq128)
  have hdiv_eq : nd.toNat / m = q0 + q1 * 2 ^ 64 := by
    have := Nat.mod_add_div (nd.toNat / m) (2 ^ 64); rw [Nat.mul_comm] at this; exact this.symm
  have hwh_toNat : (BitVec.ofNat 64 wh).toNat = wh := bv_ofNat_toNat_of_lt (by omega)
  have hsh_sub : (0#64 : Word) - BitVec.ofNat 64 wh = BitVec.ofNat 64 (2 ^ 64 - wh) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    omega
  have hsh_mod : (BitVec.ofNat 64 (2 ^ 64 - wh)).toNat % 64 = 64 - wh := by
    rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  have hq1_hi : BitVec.ofNat 64 q1 >>> wh = BitVec.ofNat 64 (nd.toNat / m / 2 ^ (64 + wh)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt hq1_lt, Nat.shiftRight_eq_div_pow,
      pow_add, ← Nat.div_div_eq_div_mul,
      bv_ofNat_toNat_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) hq1_lt)]
  have hq1_lo : (BitVec.ofNat 64 q1 <<< (64 - wh)) >>> (64 - wh) = BitVec.ofNat 64 (q1 % 2 ^ wh) := by
    apply BitVec.eq_of_toNat_eq
    rw [bv_shl_shr_toNat _ (64 - wh) (by omega), bv_ofNat_toNat_of_lt hq1_lt,
      show 64 - (64 - wh) = wh by omega,
      bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ (by positivity))
        (Nat.pow_lt_pow_right (by decide) (by omega : wh < 64)))]
  have hu10 : u.getReg .x10 = BitVec.ofNat 64 q0 := by
    rw [hregPost .x10 (by decide), hu3_10, hV_eq]
  have hu11 : u.getReg .x11 = BitVec.ofNat 64 (q1 % 2 ^ wh) := by
    simp only [hu, SymState.toState_getReg, symPackPathPost.res, RegFile.get, E.eval, BinOp.eval,
      UnOp.eval, LoadKind.fromWord, hu3_sp, hsp16, hmemDiv, hu2_mem, hu1_m16, hu3_11, hV_eq, hsh_sub, hsh_mod]
    exact hq1_lo
  have hu12 : u.getReg .x12 = BitVec.ofNat 64 wh := by
    simp only [hu, SymState.toState_getReg, symPackPathPost.res, RegFile.get, E.eval, BinOp.eval,
      UnOp.eval, LoadKind.fromWord, hu3_sp, hsp16, hmemDiv, hu2_mem, hu1_m16]
  have hu13 : u.getReg .x13 = BitVec.ofNat 64 (mnodeA (j + 1)) := by
    simp only [hu, SymState.toState_getReg, symPackPathPost.res, RegFile.get, E.eval, BinOp.eval,
      UnOp.eval, LoadKind.fromWord, hu3_sp, hsp24, hmemDiv, hu2_mem, hu1_m24]
  have hudig : u.getMem (BitVec.ofNat 64 (0x1a20 + 8 * (143 + k))) =
      BitVec.ofNat 64 (nd.toNat / m / 2 ^ (64 + wh)) := by
    simp only [hu, SymState.toState_getMem, symPackPathPost.res, memEval, Addr.eval, E.eval,
      BinOp.eval, UnOp.eval, LoadKind.fromWord, hu3_29, hu3_sp, hsp16, hmemDiv, hu2_mem, hu1_m16, hu3_11, hV_eq,
      BitVec.add_zero, ↓reduceIte, hwh_toNat, Nat.mod_eq_of_lt (by omega : wh < 64)]
    exact hq1_hi
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * IDX_PACK_PATH_JMP) := by
    simp only [hu, SymState.toState_pc, symPackPathPost.res, E.eval]
    exact bv_reloc_off base (BitVec.ofNat 64 (4 * (IDX_PACK_PATH + 8))) _ _ (by decide)
  have hstJ := step_jumpAt (cur := IDX_PACK_PATH_JMP) (tgt := IDX_EMIT_PAIR) (by decide) (by decide) hcPPJmp u hupc
  set uj := u.setPC (base + BitVec.ofNat 64 (4 * IDX_EMIT_PAIR)) with huj
  have hbuf1 : BitBuf uj P N :=
    (hbuf.of_frame (hreg_u .x15 (by decide)) (hreg_u .x16 (by decide)) (hreg_u .x17 (by decide))
      hmem_u (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · left; omega
        · simp only [stk]; left; omega)).setPC _
  have hq1_mod_lt : (BitVec.ofNat 64 (q1 % 2 ^ wh)).toNat < 2 ^ wh := by
    rw [bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ (by positivity))
      (Nat.pow_lt_pow_right (by decide) (by omega : wh < 64)))]
    exact Nat.mod_lt _ (by positivity)
  obtain ⟨t, k2, hk2, hst2, htpc, hreg2, hmem2, hbuf2⟩ :=
    emit_pair_run hc64 hcJump hcHi hcLo hcRet uj rfl P N wh hbuf1 hwh1 (by omega)
      (by omega) (BitVec.ofNat 64 q0) (BitVec.ofNat 64 (q1 % 2 ^ wh)) hq1_mod_lt
      (by rw [huj, MachineState.getReg_setPC]; exact hu10)
      (by rw [huj, MachineState.getReg_setPC]; exact hu11)
      (by rw [huj, MachineState.getReg_setPC]; exact hu12)
  have hmod_eq : (BitVec.ofNat 64 q0).toNat + (BitVec.ofNat 64 (q1 % 2 ^ wh)).toNat * 2 ^ 64 =
      nd.toNat / m % 2 ^ (64 + wh) := by
    rw [bv_ofNat_toNat_of_lt hq0_lt,
      bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ (by positivity))
        (Nat.pow_lt_pow_right (by decide) (by omega : wh < 64))),
      hdiv_eq, pow_add]
    have hq1_split : q1 = q1 % 2 ^ wh + 2 ^ wh * (q1 / 2 ^ wh) := (Nat.mod_add_div q1 (2 ^ wh)).symm
    have hlt : q0 + q1 % 2 ^ wh * 2 ^ 64 < 2 ^ 64 * 2 ^ wh := by
      have h1 : q1 % 2 ^ wh + 1 ≤ 2 ^ wh := Nat.mod_lt _ (by positivity)
      have h2 : (q1 % 2 ^ wh + 1) * 2 ^ 64 ≤ 2 ^ wh * 2 ^ 64 := Nat.mul_le_mul_right _ h1
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 ^ wh)] at h2
      omega
    conv_rhs => rw [hq1_split, Nat.add_mul, ← Nat.add_assoc,
      show 2 ^ wh * (q1 / 2 ^ wh) * 2 ^ 64 = (q1 / 2 ^ wh) * (2 ^ 64 * 2 ^ wh) by
        rw [Nat.mul_comm (2 ^ wh), Nat.mul_assoc, Nat.mul_comm (2 ^ wh)],
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  rw [hmod_eq] at hbuf2
  have hreg_uj : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x28, .x29] s uj :=
    hreg_u.trans (setPC_regsPreserved _ u _) (fun _ h => h) (fun _ h => h)
  have hmem_uj : MemEqOutside [(0x1a20 + 8 * (143 + k), 0x1a20 + 8 * (143 + k) + 8), stk s 80] s uj :=
    fun a ha => by rw [huj, MachineState.getMem_setPC]; exact hmem_u a ha
  have hst_all := (((((hstPre.trans hstJcall).trans hstDiv).trans hstPost).trans hstJ).trans hst2)
  refine ⟨t, 7 + 1 + kDiv + 8 + 1 + k2, 7 + 1 + cDiv + 8 + 1 + k2, by omega, by omega,
    Steps.of_eq hst_all (by simp [symPackPathPre.res, symPackPathPost.res]) (by simp [symPackPathPre.res, symPackPathPost.res]),
    by rw [htpc, hreg_uj .x31 (by decide)],
    hreg_uj.trans hreg2 (by decide) (by decide),
    by rw [hreg2 .x13 (by decide), huj, MachineState.getReg_setPC, hu13],
    ?_, ?_, (Nat.add_assoc P 64 wh) ▸ hbuf2⟩
  · rw [hmem2 _ (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      right; rw [bv_ofNat_toNat_of_lt (by omega)]; unfold S_BYTES; omega)]
    rw [huj, MachineState.getMem_setPC]; exact hudig
  · intro a ha
    have h1 := ha (80, 80 + S_BYTES) (by simp)
    have h2 := ha (0x1a20 + 8 * (143 + k), 0x1a20 + 8 * (143 + k) + 8) (by simp)
    have h3 := ha (stk s 80) (by simp)
    rw [hmem2 a (by simp [h1]), hmem_uj a (by simp [h2, h3])]
def Limbs38At (s : MachineState) (ls : List Nat) : Prop :=
  ls.length = 38 ∧ FracCodec.LimbsOK ls ∧
  ∀ i < 38, s.getMem (BitVec.ofNat 64 (0x1800 + 8 * i)) = BitVec.ofNat 64 (ls.getD i 0)
shrincs_block symMulAddPre := symRun {} hlp_muladd_pre 0x1000#64 12
private theorem indepMulAddPre : allPcIndep hlp_muladd_pre = true := rfl
private theorem presMulAddPre : regFilePreserved [.x5, .x6, .x7] symMulAddPre.res.st.regs = true := rfl
shrincs_block symMulAddLoop := symRun {} hlp_muladd_loop 0x1000#64 16
private theorem indepMulAddLoop : allPcIndep hlp_muladd_loop = true := rfl
private theorem presMulAddLoop : regFilePreserved [.x5, .x7, .x28, .x29] symMulAddLoop.res.st.regs = true := rfl
theorem muladd_loop_run {im : Image} {pc : Word} (hc : CodeAt im pc hlp_muladd_loop)
    (D : Nat) (hD : D ≤ 2 ^ 32) :
    ∀ (rem : Nat) (idx : Nat) (_hsum : idx + (rem + 1) = 38)
      (ls : List Nat) (_hlen : ls.length = rem + 1) (_hok : FracCodec.LimbsOK ls)
      (c : Nat) (_hc : c < 2 ^ 32) (s : MachineState),
      s.pc = pc →
      s.getReg .x5 = BitVec.ofNat 64 (0x1800 + 8 * idx) →
      s.getReg .x6 = 0x1930#64 →
      s.getReg .x7 = BitVec.ofNat 64 c →
      s.getReg .x10 = BitVec.ofNat 64 D →
      (∀ i < rem + 1, s.getMem (BitVec.ofNat 64 (0x1800 + 8 * (idx + i))) = BitVec.ofNat 64 (ls.getD i 0)) →
      ∃ t, Steps im s (9 * (rem + 1)) (12 * (rem + 1)) t ∧
        t.pc = pc + 36#64 ∧
        RegsPreserved [.x5, .x7, .x28, .x29] s t ∧
        MemEqOutside [(0x1800 + 8 * idx, 0x1930)] s t ∧
        (∀ i < rem + 1, t.getMem (BitVec.ofNat 64 (0x1800 + 8 * (idx + i))) =
          BitVec.ofNat 64 ((FracCodec.mulAddLimbs32 D ls c).1.getD i 0)) := by
  intro rem
  induction rem with
  | zero =>
    intro idx hsum ls hlen hok c hc_lt s hpc hx5 hx6 hx7 hx10 hmem_in
    rcases ls with _ | ⟨l, ls'⟩
    · simp at hlen
    have hnil : ls' = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    subst hnil
    have hl : l < 2 ^ 32 := hok l (by simp)
    have hno := FracCodec.mulAddStep_noOverflow hD hl hc_lt
    have hcur_toNat : (BitVec.ofNat 64 (0x1800 + 8 * idx)).toNat = 0x1800 + 8 * idx :=
      bv_ofNat_toNat_of_lt (by omega)
    have hobl : symMulAddLoop.res.obligs s := by
      simp only [Result.obligs, symMulAddLoop.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
        hx5, BitVec.add_zero, and_true]
      exact accessValid_of_nat _ 8 (by rw [hcur_toNat]; unfold MEMORY_BYTES; omega)
        (by rw [hcur_toNat]; omega)
    have hst := symRun_reloc symMulAddLoop indepMulAddLoop hc s hpc hobl
    set t := symMulAddLoop.res.st.toState s (symMulAddLoop.res.pc.eval s + (pc - 0x1000#64)) with ht
    have hadd8 : BitVec.ofNat 64 (0x1800 + 8 * idx) + 8#64 = 0x1930#64 := by
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
      apply congrArg (BitVec.ofNat 64); omega
    have hultF : (0x1930#64 : Word).ult 0x1930#64 = false := by decide
    have hs0 : s.getMem (BitVec.ofNat 64 (0x1800 + 8 * idx)) = BitVec.ofNat 64 l := by
      simpa using hmem_in 0 (by omega)
    have hprod : BitVec.ofNat 64 l * BitVec.ofNat 64 D + BitVec.ofNat 64 c =
        BitVec.ofNat 64 (l * D + c) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_mul,
        bv_ofNat_toNat_of_lt (by omega : l < 2 ^ 64),
        bv_ofNat_toNat_of_lt (by omega : D < 2 ^ 64),
        bv_ofNat_toNat_of_lt (by omega : c < 2 ^ 64),
        bv_ofNat_toNat_of_lt hno.1]
      rw [Nat.mod_eq_of_lt (by omega : l * D < 2 ^ 64), Nat.mod_eq_of_lt hno.1]
    refine ⟨t, Steps.of_eq hst (by simp [symMulAddLoop.res]) (by simp [symMulAddLoop.res]),
      by simp only [ht, SymState.toState_pc, symMulAddLoop.res, E.eval, BinOp.eval, CmpOp.eval,
           hx5, hx6, hadd8, hultF, Bool.false_eq_true, ↓reduceIte]
         exact bv_reloc_eq pc _ _ rfl,
      SymState.regsPreserved presMulAddLoop s _, ?_, ?_⟩
    · apply SymState.memEqOutside s _
      intro kv hkv a ha
      have h0 := ha (0x1800 + 8 * idx, 0x1930) (by simp)
      simp only [symMulAddLoop.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl
      intro heq; have := congrArg BitVec.toNat heq
      simp only [Addr.eval, E.eval, hx5, BitVec.add_zero, hcur_toNat] at this; omega
    · intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      simp only [ht, SymState.toState_getMem, symMulAddLoop.res, memEval, Addr.eval, E.eval,
        BinOp.eval, UnOp.eval, LoadKind.fromWord, hx5, hx7, hx10, BitVec.add_zero, Nat.add_zero,
        ↓reduceIte, hs0, hprod, FracCodec.mulAddLimbs32, List.getD_cons_zero]
      apply BitVec.eq_of_toNat_eq
      rw [show (32#64 : Word).toNat % 64 = 32 from rfl, bv_shl_shr_toNat _ 32 (by decide),
        show (64 - 32 : Nat) = 32 from rfl, bv_ofNat_toNat_of_lt hno.1,
        bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide))]
  | succ k ih =>
    intro idx hsum ls hlen hok c hc_lt s hpc hx5 hx6 hx7 hx10 hmem_in
    rcases ls with _ | ⟨l, ls'⟩
    · simp at hlen
    have hl : l < 2 ^ 32 := hok l (by simp)
    have hok' : FracCodec.LimbsOK ls' := fun x hx => hok x (by simp [hx])
    have hno := FracCodec.mulAddStep_noOverflow hD hl hc_lt
    have hcur_toNat : (BitVec.ofNat 64 (0x1800 + 8 * idx)).toNat = 0x1800 + 8 * idx :=
      bv_ofNat_toNat_of_lt (by omega)
    have hobl : symMulAddLoop.res.obligs s := by
      simp only [Result.obligs, symMulAddLoop.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
        hx5, BitVec.add_zero, and_true]
      exact accessValid_of_nat _ 8 (by rw [hcur_toNat]; unfold MEMORY_BYTES; omega)
        (by rw [hcur_toNat]; omega)
    have hst1 := symRun_reloc symMulAddLoop indepMulAddLoop hc s hpc hobl
    set u := symMulAddLoop.res.st.toState s (symMulAddLoop.res.pc.eval s + (pc - 0x1000#64)) with hu
    have hadd8 : BitVec.ofNat 64 (0x1800 + 8 * idx) + 8#64 =
        BitVec.ofNat 64 (0x1800 + 8 * (idx + 1)) := by
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
      apply congrArg (BitVec.ofNat 64); omega
    have hultT : (BitVec.ofNat 64 (0x1800 + 8 * (idx + 1))).ult 0x1930#64 = true := by
      rw [BitVec.ult, bv_ofNat_toNat_of_lt (by omega), show (0x1930#64 : Word).toNat = 0x1930 from rfl,
        decide_eq_true (by omega)]
    have hupc : u.pc = pc := by
      simp only [hu, SymState.toState_pc, symMulAddLoop.res, E.eval, BinOp.eval, CmpOp.eval,
        hx5, hx6, hadd8, hultT, ↓reduceIte]
      have h := bv_reloc_eq pc 0x1000#64 0#64 rfl
      simp only [BitVec.add_zero] at h
      exact h
    have hreg1 : RegsPreserved [.x5, .x7, .x28, .x29] s u := SymState.regsPreserved presMulAddLoop s _
    have hmem1 : MemEqOutside [(0x1800 + 8 * idx, 0x1800 + 8 * (idx + 1))] s u := by
      apply SymState.memEqOutside s _
      intro kv hkv a ha
      have h0 := ha (0x1800 + 8 * idx, 0x1800 + 8 * (idx + 1)) (by simp)
      simp only [symMulAddLoop.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl
      intro heq; have := congrArg BitVec.toNat heq
      simp only [Addr.eval, E.eval, hx5, BitVec.add_zero, hcur_toNat] at this; omega
    have hs0 : s.getMem (BitVec.ofNat 64 (0x1800 + 8 * idx)) = BitVec.ofNat 64 l := by
      simpa using hmem_in 0 (by omega)
    have hprod : BitVec.ofNat 64 l * BitVec.ofNat 64 D + BitVec.ofNat 64 c =
        BitVec.ofNat 64 (l * D + c) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_mul,
        bv_ofNat_toNat_of_lt (by omega : l < 2 ^ 64),
        bv_ofNat_toNat_of_lt (by omega : D < 2 ^ 64),
        bv_ofNat_toNat_of_lt (by omega : c < 2 ^ 64),
        bv_ofNat_toNat_of_lt hno.1]
      rw [Nat.mod_eq_of_lt (by omega : l * D < 2 ^ 64), Nat.mod_eq_of_lt hno.1]
    have hu7 : u.getReg .x7 = BitVec.ofNat 64 ((l * D + c) / 2 ^ 32) := by
      simp only [hu, SymState.toState_getReg, symMulAddLoop.res, RegFile.get, E.eval, BinOp.eval,
        UnOp.eval, LoadKind.fromWord, hx5, hx7, hx10, BitVec.add_zero, hs0, hprod]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, show (32#64 : Word).toNat % 64 = 32 from rfl,
        Nat.shiftRight_eq_div_pow, bv_ofNat_toNat_of_lt hno.1,
        bv_ofNat_toNat_of_lt (by omega : (l * D + c) / 2 ^ 32 < 2 ^ 64)]
    have hu0 : u.getMem (BitVec.ofNat 64 (0x1800 + 8 * idx)) = BitVec.ofNat 64 ((l * D + c) % 2 ^ 32) := by
      simp only [hu, SymState.toState_getMem, symMulAddLoop.res, memEval, Addr.eval, E.eval,
        BinOp.eval, UnOp.eval, LoadKind.fromWord, hx5, hx7, hx10, BitVec.add_zero,
        ↓reduceIte, hs0, hprod]
      apply BitVec.eq_of_toNat_eq
      rw [show (32#64 : Word).toNat % 64 = 32 from rfl, bv_shl_shr_toNat _ 32 (by decide),
        show (64 - 32 : Nat) = 32 from rfl, bv_ofNat_toNat_of_lt hno.1,
        bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide))]
    obtain ⟨t, hst2, htpc, hreg2, hmem2, hlimbs2⟩ :=
      ih (idx + 1) (by omega) ls' (by simpa using hlen) hok' ((l * D + c) / 2 ^ 32) hno.2 u hupc
        (by simp [hu, symMulAddLoop.res, RegFile.get, E.eval, BinOp.eval, hx5, hadd8])
        (by rw [hreg1 .x6 (by decide), hx6]) hu7
        (by rw [hreg1 .x10 (by decide), hx10])
        (fun i hi => by
          rw [hmem1 _ (fun r hr => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
            right; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
          have h := hmem_in (i + 1) (by omega)
          simpa [show idx + (i + 1) = idx + 1 + i by omega] using h)
    refine ⟨t, Steps.of_eq (hst1.trans hst2) (by simp [symMulAddLoop.res]; omega)
        (by simp [symMulAddLoop.res]; omega),
      htpc, hreg1.trans hreg2 (fun _ h => h) (fun _ h => h), ?_, ?_⟩
    · refine (hmem1.mono (fun a ha r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
        have h0 := ha (0x1800 + 8 * idx, 0x1930) (by simp); omega)).trans
        (hmem2.mono (fun a ha r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
          have h0 := ha (0x1800 + 8 * idx, 0x1930) (by simp); omega))
    · intro i hi
      cases i with
      | zero =>
        rw [Nat.add_zero, hmem2 _ (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
          left; rw [hcur_toNat]; omega), hu0]
        rfl
      | succ i' =>
        have h := hlimbs2 i' (by omega)
        simpa [FracCodec.mulAddLimbs32, show idx + (i' + 1) = idx + 1 + i' by omega] using h
theorem muladd_run {im : Image} {base : Word}
    (hcPre : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_MULADD_ABS)) hlp_muladd_pre)
    (hcLoop : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_MULADD_ABS) + BitVec.ofNat 64 20) hlp_muladd_loop)
    (hcRet : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_MULADD_ABS) + BitVec.ofNat 64 56) [W_RET_T6])
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * IDX_MULADD_ABS))
    (ls : List Nat) (hls : Limbs38At s ls)
    (D c : Nat) (hD : D ≤ 2 ^ 32) (hc_lt : c < 2 ^ 32)
    (hfit : FracCodec.ofLimbs ls * D + c < 2 ^ 1216)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 D) (hx11 : s.getReg .x11 = BitVec.ofNat 64 c) :
    ∃ t ls', Steps im s 348 462 t ∧
      t.pc = s.getReg .x31 &&& ~~~1#64 ∧
      RegsPreserved [.x5, .x6, .x7, .x28, .x29] s t ∧
      MemEqOutside [(0x1800, 0x1930)] s t ∧
      Limbs38At t ls' ∧
      FracCodec.ofLimbs ls' = FracCodec.ofLimbs ls * D + c := by
  have hobl1 : symMulAddPre.res.obligs s := by
    simp [Result.obligs, symMulAddPre.res, Oblig.all]
  have hst1 := symRun_reloc symMulAddPre indepMulAddPre hcPre s hpc hobl1
  set u := symMulAddPre.res.st.toState s
    (symMulAddPre.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * IDX_MULADD_ABS)) - 0x1000#64)) with hu
  have hreg1 : RegsPreserved [.x5, .x6, .x7] s u := SymState.regsPreserved presMulAddPre s _
  have hmem1 : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * IDX_MULADD_ABS) + BitVec.ofNat 64 20 := by
    simp only [hu, SymState.toState_pc, symMulAddPre.res, E.eval]
    bv_omega
  obtain ⟨v, hst2, hvpc, hreg2, hmem2, hlimbs2⟩ :=
    muladd_loop_run hcLoop D hD 37 0 (by decide) ls hls.1 hls.2.1 c hc_lt u hupc
      (by simp [hu, symMulAddPre.res, RegFile.get, E.eval, BinOp.eval])
      (by simp [hu, symMulAddPre.res, RegFile.get, E.eval, BinOp.eval])
      (by simp [hu, symMulAddPre.res, RegFile.get, E.eval, BinOp.eval, hx11])
      (by rw [hreg1 .x10 (by decide), hx10])
      (fun i hi => by rw [hmem1]; simpa using hls.2.2 i hi)
  have hvpc' : v.pc = base + BitVec.ofNat 64 (4 * IDX_MULADD_ABS) + BitVec.ofNat 64 56 := by
    rw [hvpc]; bv_omega
  have hst3 := step_ret_t6 hcRet v hvpc'
  set ls' := (FracCodec.mulAddLimbs32 D ls c).1
  have hspec := FracCodec.mulAddLimbs32_spec D ls c
  rw [hls.1] at hspec
  have hcarry0 : (FracCodec.mulAddLimbs32 D ls c).2 = 0 := by
    have : 2 ^ (32 * 38) * (FracCodec.mulAddLimbs32 D ls c).2 < 2 ^ (32 * 38) := by
      have h1216 : (32 * 38 : Nat) = 1216 := rfl
      omega
    rcases Nat.eq_zero_or_pos (FracCodec.mulAddLimbs32 D ls c).2 with h0 | hpos
    · exact h0
    · exfalso
      have := Nat.le_mul_of_pos_right (2 ^ (32 * 38)) hpos
      omega
  have hval : FracCodec.ofLimbs ls' = FracCodec.ofLimbs ls * D + c := by
    rw [hcarry0, Nat.mul_zero, Nat.add_zero] at hspec; exact hspec
  refine ⟨v.setPC (v.getReg .x31 &&& ~~~1#64), ls',
    Steps.of_eq ((hst1.trans hst2).trans hst3) (by simp [symMulAddPre.res]) (by simp [symMulAddPre.res]),
    by change v.getReg .x31 &&& ~~~1#64 = _; rw [hreg2 .x31 (by decide), hreg1 .x31 (by decide)],
    (hreg1.trans hreg2 (by decide) (by decide)).trans (setPC_regsPreserved _ v _) (fun _ h => h) (fun _ h => h),
    fun a ha => (hmem2 a ha).trans (hmem1 a),
    ⟨by simp [ls', hls.1], (FracCodec.mulAddLimbs32_ok hD hls.2.1 hc_lt).1,
     fun i hi => by simpa using hlimbs2 i hi⟩, hval⟩
private theorem wire_consts :
    S_BYTES = 2753 ∧ OFF_CHAIN = 91 ∧ OFF_TOP = 16184 ∧ OFF_CARRY = 16264 ∧
    OFF_STREAM = 16684 ∧ OFF_SMALL = 20820 ∧ AUTH0_LO = 105 ∧ N_MERKLE = 36 ∧
    STREAM_BITS = 4136 := by decide
theorem ofBits_getLsbD (n : Nat) (f : Nat → Bool) (k : Nat) (hk : k < n) :
    (ofBits n f).getLsbD k = f k := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [ofBits, BitVec.getLsbD_cons]
    by_cases heq : k = n
    · subst heq; simp
    · simp [heq, ih (by omega)]
structure HelpersAt (im : Image) (base : Word) : Prop where
  unpack      : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_UNPACK)) unpackCode
  packPath    : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_PACK_PATH)) hlp_pack_path
  packPathJmp : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_PACK_PATH_JMP)) [jumpAt IDX_PACK_PATH_JMP IDX_EMIT_PAIR]
  div128      : CodeAt im (base + 0x994#64) CODE_divmod_128_64
  emit64      : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_EMIT_PAIR)) hlp_emit64
  emitJump    : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_EMIT_VAR)) [jumpAtAbs IDX_EMIT_VAR]
  emitVarHi   : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_EMIT_VAR_ABS)) hlp_emit_var_hi
  emitVarLo   : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_EMIT_VAR_ABS) + 20#64) hlp_emit_var_lo
  emitRet     : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_EMIT_VAR_ABS) + 40#64) [W_RET_T6]
  mulAddPre   : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_MULADD_ABS)) hlp_muladd_pre
  mulAddLoop  : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_MULADD_ABS) + BitVec.ofNat 64 20) hlp_muladd_loop
  mulAddRet   : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_MULADD_ABS) + BitVec.ofNat 64 56) [W_RET_T6]
  radLoop     : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_RADL)) radLoopCode
theorem CodeAt.split {im : Image} {base : Word} {off len : Nat} {a b : List (BitVec 32)}
    (h : CodeAt im (base + BitVec.ofNat 64 (4 * off)) (a ++ b)) (hlen : a.length = len) :
    CodeAt im (base + BitVec.ofNat 64 (4 * off)) a ∧
    CodeAt im (base + BitVec.ofNat 64 (4 * (off + len))) b :=
  ⟨CodeAt.append_left h, CodeAt.of_eq_pc (CodeAt.append_right h) (by rw [hlen]; exact pc_add_off base off len)⟩
theorem CodeAt.splitAt {im : Image} {pc : Word} {a b : List (BitVec 32)} {len : Nat}
    (h : CodeAt im pc (a ++ b)) (hlen : a.length = len) :
    CodeAt im pc a ∧ CodeAt im (pc + BitVec.ofNat 64 (4 * len)) b :=
  ⟨CodeAt.append_left h, by rw [← hlen]; exact CodeAt.append_right h⟩
theorem helpersAt_of_holes {im : Image} {base : Word}
    (hh1 : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_UNPACK)) packH1)
    (hh8 : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_EMIT_PAIR)) packH8)
    (hRL : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_RADL)) radLoopCode)
    (hmul : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_MULADD_ABS)) hlpMuladd)
    (hvar : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_EMIT_VAR_ABS)) hlpEmitVar)
    (hdiv : CodeAt im (base + 0x994#64) CODE_divmod_128_64) : HelpersAt im base := by
  unfold packH1 at hh1
  obtain ⟨p1, hPPJ⟩ := CodeAt.split hh1 (len := 25) rfl
  obtain ⟨dec, hPP⟩ := CodeAt.split p1 (len := 9) rfl
  unfold packH8 at hh8
  obtain ⟨h64, hJ⟩ := CodeAt.split hh8 (len := 7) rfl
  unfold hlpMuladd at hmul
  obtain ⟨q1, h8⟩ := CodeAt.splitAt hmul (len := 14) (by decide)
  obtain ⟨h6, h7⟩ := CodeAt.splitAt q1 (len := 5) (by decide)
  unfold hlpEmitVar at hvar
  obtain ⟨v1, hRet⟩ := CodeAt.splitAt hvar (len := 10) (by decide)
  obtain ⟨h3, h4⟩ := CodeAt.splitAt v1 (len := 5) (by decide)
  exact ⟨dec, hPP, hPPJ, hdiv, h64, hJ, h3, h4, hRet, h6, h7, h8, hRL⟩
shrincs_block symSeg0Pre := symRun {} seg0_pre 0x1000#64 16
private theorem indepSeg0Pre : allPcIndep seg0_pre = true := rfl
private theorem presSeg0Pre :
    regFilePreserved [.x5, .x10, .x11, .x12, .x14, .x15, .x16, .x17]
      symSeg0Pre.res.st.regs = true := rfl
theorem salt_parts (r : MRVal) :
    (r.extractLsb' 0 64).toNat + ((r.extractLsb' 64 SALT_HI).setWidth 64).toNat * 2 ^ 64 = r.toNat ∧
    ((r.extractLsb' 64 SALT_HI).setWidth 64).toNat < 2 ^ 27 := by
  have hsh : SALT_HI = 27 := rfl
  have hrlt : r.toNat < 2 ^ 91 := r.isLt
  have hhi_lt : (r.extractLsb' 64 SALT_HI).toNat < 2 ^ 27 := by
    rw [hsh]; exact (r.extractLsb' 64 27).isLt
  have hsw : ((r.extractLsb' 64 SALT_HI).setWidth 64).toNat = (r.extractLsb' 64 SALT_HI).toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_trans hhi_lt (by decide))]
  refine ⟨?_, by rw [hsw]; exact hhi_lt⟩
  rw [hsw, BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat, Nat.shiftRight_zero,
    Nat.shiftRight_eq_div_pow, hsh,
    Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by
      have : (2 : Nat) ^ 64 * 2 ^ 27 = 2 ^ 91 := by rw [← pow_add]
      linarith))]
  have := Nat.mod_add_div r.toNat (2 ^ 64)
  rw [Nat.mul_comm] at this; exact this
theorem stage0_run {im : Image} {base : Word}
    (hc0 : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_SEG0)) seg0) (hlp : HelpersAt im base)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * IDX_SEG0)) (p : ParsedSig) (nds : List Node)
    (hpm : PackMem s p nds) :
    ∃ t k, k ≤ 30 ∧ Steps im s k k t ∧
      t.pc = base + BitVec.ofNat 64 (4 * IDX_SEG1) ∧
      RegsPreserved leafClob s t ∧
      t.getReg .x14 = 0x1a20#64 ∧
      MemEqOutside [(80, 80 + S_BYTES)] s t ∧
      BitBuf t OFF_CHAIN p.r.toNat := by
  unfold seg0 at hc0
  obtain ⟨hcPre, hcRest⟩ := CodeAt.split hc0 (len := 9) rfl
  obtain ⟨hcCall, hcJmp⟩ := CodeAt.split (a := [callAt 3871 IDX_EMIT_PAIR]) (b := [jumpAt 3872 IDX_SEG1]) hcRest (len := 1) rfl
  have hobl : symSeg0Pre.res.obligs s := by
    simp [Result.obligs, symSeg0Pre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
  have hst1 := symRun_reloc symSeg0Pre indepSeg0Pre hcPre s hpc hobl
  set u := symSeg0Pre.res.st.toState s
    (symSeg0Pre.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * IDX_SEG0)) - 0x1000#64)) with hu
  have hreg1 : RegsPreserved [.x5, .x10, .x11, .x12, .x14, .x15, .x16, .x17] s u :=
    SymState.regsPreserved presSeg0Pre s _
  have hmem1 : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * 3871) := by
    simp only [hu, SymState.toState_pc, symSeg0Pre.res, E.eval]
    exact bv_reloc_off base (BitVec.ofNat 64 (4 * IDX_SEG0)) _ _ (by decide)
  have hst2 := step_callAt (cur := 3871) (tgt := IDX_EMIT_PAIR) (by decide) (by decide) hcCall u hupc
  set v := (u.setReg .x31 (base + BitVec.ofNat 64 (4 * 3872))).setPC
    (base + BitVec.ofNat 64 (4 * IDX_EMIT_PAIR)) with hv
  have hbuf0 : BitBuf v 0 0 := by
    refine ⟨by decide, by decide, ?_, ?_, ?_, fun w hw => by omega⟩
    · rw [hv, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
      simp [hu, symSeg0Pre.res, RegFile.get, E.eval, BinOp.eval]
    · rw [hv, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
      simp [hu, symSeg0Pre.res, RegFile.get, E.eval, BinOp.eval]
    · rw [hv, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
      simp [hu, symSeg0Pre.res, RegFile.get, E.eval, BinOp.eval]
  have hsp := salt_parts p.r
  have hv10 : v.getReg .x10 = p.r.extractLsb' 0 64 := by
    rw [hv, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
    simp only [hu, SymState.toState_getReg, symSeg0Pre.res, RegFile.get, E.eval, UnOp.eval, LoadKind.fromWord]
    exact hpm.r0
  have hv11 : v.getReg .x11 = (p.r.extractLsb' 64 SALT_HI).setWidth 64 := by
    rw [hv, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
    simp only [hu, SymState.toState_getReg, symSeg0Pre.res, RegFile.get, E.eval, UnOp.eval, LoadKind.fromWord]
    exact hpm.r1
  have hv12 : v.getReg .x12 = BitVec.ofNat 64 27 := by
    rw [hv, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
    simp [hu, symSeg0Pre.res, RegFile.get, E.eval]
  have hv14 : v.getReg .x14 = 0x1a20#64 := by
    rw [hv, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
    simp [hu, symSeg0Pre.res, RegFile.get, E.eval, BinOp.eval]
  have hv31 : v.getReg .x31 = base + BitVec.ofNat 64 (4 * 3872) := by
    rw [hv, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
  obtain ⟨w, k3, hk3, hst3, hwpc, hreg3, hmem3, hbuf3⟩ :=
    emit_pair_run hlp.emit64 hlp.emitJump hlp.emitVarHi hlp.emitVarLo hlp.emitRet v rfl 0 0 27 hbuf0
      (by decide) (by decide) (by decide) _ _ hsp.2 hv10 hv11 hv12
  have hN : 0 + ((p.r.extractLsb' 0 64).toNat + ((p.r.extractLsb' 64 SALT_HI).setWidth 64).toNat * 2 ^ 64) * 2 ^ 0 =
      p.r.toNat := by rw [Nat.zero_add, pow_zero, Nat.mul_one]; exact hsp.1
  rw [hN] at hbuf3
  have hwpc' : w.pc = base + BitVec.ofNat 64 (4 * 3872) := by
    rw [hwpc, hv31]; exact bv_ret_base_align hcJmp (by decide) 3872 (by decide)
  have hst4 := step_jumpAt (cur := 3872) (tgt := IDX_SEG1) (by decide) (by decide) hcJmp w hwpc'
  set t := w.setPC (base + BitVec.ofNat 64 (4 * IDX_SEG1)) with ht
  have hreg2 : RegsPreserved [.x31] u v :=
    (setReg_regsPreserved (by decide) u _).trans (setPC_regsPreserved _ _ _) (fun _ h => h) (fun _ h => h)
  refine ⟨t, 9 + 1 + k3 + 1, by omega,
    (((Steps.of_eq hst1 (by simp [symSeg0Pre.res]) (by simp [symSeg0Pre.res])).trans hst2).trans hst3).trans hst4,
    rfl,
    ((hreg1.trans hreg2 (by decide) (by decide)).trans hreg3 (fun _ h => h) (by decide)).trans
      (setPC_regsPreserved _ w _) (fun _ h => h) (fun _ h => h),
    by rw [ht, MachineState.getReg_setPC, hreg3 .x14 (by decide), hv14],
    fun a ha => by rw [ht, MachineState.getMem_setPC]; exact (hmem3 a ha).trans (hmem1 a),
    hbuf3.setPC _⟩
shrincs_block symSeg1Init := symRun {} seg1_init 0x1000#64 8
private theorem indepSeg1Init : allPcIndep seg1_init = true := rfl
private theorem presSeg1Init : regFilePreserved [.x13, .x28, .x29] symSeg1Init.res.st.regs = true := rfl
shrincs_block symSeg1Body := symRun {} seg1_body 0x1000#64 16
private theorem indepSeg1Body : allPcIndep seg1_body = true := rfl
private theorem presSeg1Body :
    regFilePreserved [.x6, .x7, .x10, .x11, .x12] symSeg1Body.res.st.regs = true := rfl
shrincs_block symSeg1Tail := symRun {} seg1_tail 0x1000#64 8
private theorem indepSeg1Tail : allPcIndep seg1_tail = true := rfl
private theorem presSeg1Tail : regFilePreserved [.x13, .x29] symSeg1Tail.res.st.regs = true := rfl
theorem node_split121 (nd : Node) :
    (nodeLo1 nd >>> 57 ||| BitVec.ofNat 64 (nodeHiBit nd) <<< 7) = BitVec.ofNat 64 (nd.toNat / 2 ^ 121) ∧
    (nodeLo0 nd).toNat + (((nodeLo1 nd <<< 7) >>> 7)).toNat * 2 ^ 64 = nd.toNat % 2 ^ 121 ∧
    (((nodeLo1 nd <<< 7) >>> 7)).toNat < 2 ^ 57 := by
  have h129 : nd.toNat < 2 ^ 129 := nd.isLt
  have hlo0 : (nodeLo0 nd).toNat = nd.toNat % 2 ^ 64 := by
    unfold nodeLo0; simp [BitVec.extractLsb'_toNat]
  have hlo1 : (nodeLo1 nd).toNat = nd.toNat / 2 ^ 64 % 2 ^ 64 := by
    unfold nodeLo1; simp [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have hhi : nodeHiBit nd = nd.toNat / 2 ^ 128 := by
    unfold nodeHiBit
    have hq2 : nd.toNat / 2 ^ 128 < 2 := Nat.div_lt_of_lt_mul (by
      have : (2 : Nat) ^ 128 * 2 = 2 ^ 129 := by rw [← pow_succ]
      linarith)
    have hbit : nd.getLsbD 128 = decide (nd.toNat / 2 ^ 128 = 1) := by
      rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
      rcases (show nd.toNat / 2 ^ 128 = 0 ∨ nd.toNat / 2 ^ 128 = 1 by omega) with h | h <;> (rw [h]; rfl)
    rw [hbit]
    rcases (show nd.toNat / 2 ^ 128 = 0 ∨ nd.toNat / 2 ^ 128 = 1 by omega) with h | h <;> (rw [h]; rfl)
  have hsh : (((nodeLo1 nd <<< 7) >>> 7)).toNat = (nodeLo1 nd).toNat % 2 ^ 57 := by
    simpa using bv_shl_shr_toNat (nodeLo1 nd) 7 (by decide)
  have hmod57 : (nodeLo1 nd).toNat % 2 ^ 57 = nd.toNat / 2 ^ 64 % 2 ^ 57 := by
    rw [hlo1]; exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by decide))
  refine ⟨?_, ?_, by rw [hsh]; exact Nat.mod_lt _ (by decide)⟩
  · have hlo1_div : (nodeLo1 nd >>> 57) = BitVec.ofNat 64 ((nodeLo1 nd).toNat / 2 ^ 57) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
        bv_ofNat_toNat_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) (nodeLo1 nd).isLt)]
    have hlo1_lt7 : (nodeLo1 nd).toNat / 2 ^ 57 < 2 ^ 7 :=
      Nat.div_lt_of_lt_mul (by
        have h := (nodeLo1 nd).isLt
        have : (2 : Nat) ^ 57 * 2 ^ 7 = 2 ^ 64 := by rw [← pow_add]
        linarith)
    have hhi_lt2 : nodeHiBit nd < 2 := by unfold nodeHiBit; split <;> decide
    rw [hlo1_div, bv_or_shift_eq_add hlo1_lt7 (by decide) (by omega : nodeHiBit nd * 2 ^ 7 < 2 ^ 64)]
    congr 1
    rw [hlo1, hhi]
    have h128 : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := by rw [← pow_add]
    have h121 : (2 : Nat) ^ 121 = 2 ^ 64 * 2 ^ 57 := by rw [← pow_add]
    have h64_57 : (2 : Nat) ^ 64 = 2 ^ 57 * 2 ^ 7 := by rw [← pow_add]
    rw [h128, h121, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    set q := nd.toNat / 2 ^ 64
    have hsplit : q = q % 2 ^ 64 + 2 ^ 57 * (2 ^ 7 * (q / 2 ^ 64)) := by
      have h := Nat.mod_add_div q (2 ^ 64)
      rw [h64_57, Nat.mul_assoc] at h; exact h.symm
    conv_rhs => rw [hsplit, Nat.add_mul_div_left _ _ (by positivity)]
    rw [Nat.mul_comm (2 ^ 7)]
  · rw [hlo0, hsh, hmod57, show (121 : Nat) = 64 + 57 from rfl, pow_add, Nat.mod_mul, Nat.mul_comm (2 ^ 64)]
theorem stage1_loop_run {im : Image} {base : Word}
    (hcBody : CodeAt im (base + BitVec.ofNat 64 (4 * 672)) seg1_body)
    (hcCall : CodeAt im (base + BitVec.ofNat 64 (4 * 682)) [callAt 682 IDX_EMIT_PAIR])
    (hcTail : CodeAt im (base + BitVec.ofNat 64 (4 * 683)) seg1_tail)
    (hlp : HelpersAt im base)
    (p : ParsedSig) :
    ∀ (rem : Nat) (idx : Nat) (_hsum : idx + (rem + 1) = 133) (N : Nat) (s : MachineState),
      s.pc = base + BitVec.ofNat 64 (4 * 672) →
      s.getReg .x13 = BitVec.ofNat 64 (slotA idx) →
      s.getReg .x14 = 0x1a20#64 →
      s.getReg .x28 = 0x30a0#64 →
      s.getReg .x29 = BitVec.ofNat 64 (0x1a20 + 8 * (10 + idx)) →
      BitBuf s (OFF_CHAIN + 121 * idx) N →
      (∀ k < OFF_CHAIN + 121 * idx, N.testBit k = (encodeSig p).getLsbD k) →
      (∀ i, idx ≤ i → i < 133 → NodeAt s (BitVec.ofNat 64 (slotA i)) (p.chainLike i)) →
      ∃ t steps N', steps ≤ 33 * (rem + 1) ∧ Steps im s steps steps t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 686) ∧
        RegsPreserved leafClob s t ∧
        t.getReg .x13 = 0x30a0#64 ∧
        t.getReg .x14 = 0x1a20#64 ∧
        MemEqOutside [(80, 80 + S_BYTES), (0x1a20 + 8 * (10 + idx), 0x1a20 + 8 * 143)] s t ∧
        BitBuf t OFF_TOP N' ∧
        (∀ k < OFF_TOP, N'.testBit k = (encodeSig p).getLsbD k) ∧
        (∀ i, idx ≤ i → i < 133 →
          t.getMem (BitVec.ofNat 64 (0x1a20 + 8 * (10 + i))) =
            BitVec.ofNat 64 ((p.chainLike i).toNat / 2 ^ 121)) := by
  intro rem
  induction rem with
  | zero =>
    intro idx hsum N s hpc hx13 hx14 hx28 hx29 hbuf hbits hchains
    have hidx : idx = 132 := by omega
    subst hidx
    have hnd := hchains 132 le_rfl (by decide)
    have hwc := wire_consts
    have hsl_toNat : (BitVec.ofNat 64 (slotA 132)).toNat = slotA 132 := bv_ofNat_toNat_of_lt (by unfold slotA; omega)
    have hsl8 : (BitVec.ofNat 64 (slotA 132) + 8#64).toNat = slotA 132 + 8 := by decide
    have hsl16 : (BitVec.ofNat 64 (slotA 132) + 16#64).toNat = slotA 132 + 16 := by decide
    have hdig_toNat : (BitVec.ofNat 64 (0x1a20 + 8 * (10 + 132))).toNat = 0x1a20 + 8 * (10 + 132) :=
      bv_ofNat_toNat_of_lt (by omega)
    have hobl1 : symSeg1Body.res.obligs s := by
      simp only [Result.obligs, symSeg1Body.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
        hx13, hx29, BitVec.add_zero, and_true]
      exact ⟨accessValid_of_nat _ 8 (by rw [hdig_toNat]; unfold MEMORY_BYTES; omega) (by rw [hdig_toNat]),
        accessValid_of_nat _ 8 (by rw [hsl16]; unfold slotA MEMORY_BYTES; omega) (by rw [hsl16]; unfold slotA; omega),
        accessValid_of_nat _ 8 (by rw [hsl8]; unfold slotA MEMORY_BYTES; omega) (by rw [hsl8]; unfold slotA; omega),
        accessValid_of_nat _ 8 (by rw [hsl_toNat]; unfold slotA MEMORY_BYTES; omega) (by rw [hsl_toNat]; unfold slotA; omega)⟩
    have hst1 := symRun_reloc symSeg1Body indepSeg1Body hcBody s hpc hobl1
    set u := symSeg1Body.res.st.toState s
      (symSeg1Body.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 672)) - 0x1000#64)) with hu
    have hreg1 : RegsPreserved [.x6, .x7, .x10, .x11, .x12] s u := SymState.regsPreserved presSeg1Body s _
    have hmem1 : MemEqOutside [(0x1a20 + 8 * (10 + 132), 0x1a20 + 8 * 143)] s u := by
      apply SymState.memEqOutside s _
      intro kv hkv a ha
      have h0 := ha (0x1a20 + 8 * (10 + 132), 0x1a20 + 8 * 143) (by simp)
      simp only [symSeg1Body.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl
      intro heq; have := congrArg BitVec.toNat heq
      simp only [Addr.eval, E.eval, hx29, BitVec.add_zero, hdig_toNat] at this; omega
    have hupc : u.pc = base + BitVec.ofNat 64 (4 * 682) := by
      simp only [hu, SymState.toState_pc, symSeg1Body.res, E.eval]
      exact bv_reloc_off base (BitVec.ofNat 64 (4 * 672)) _ _ (by decide)
    obtain ⟨hhi_eq, hlo_eq, hlo_lt⟩ := node_split121 (p.chainLike 132)
    have hudig : u.getMem (BitVec.ofNat 64 (0x1a20 + 8 * (10 + 132))) =
        BitVec.ofNat 64 ((p.chainLike 132).toNat / 2 ^ 121) := by
      simp only [hu, SymState.toState_getMem, symSeg1Body.res, memEval, Addr.eval, E.eval,
        BinOp.eval, UnOp.eval, LoadKind.fromWord, hx13, hx29, BitVec.add_zero, ↓reduceIte,
        hnd.2.1, hnd.2.2, show (57#64 : Word).toNat % 64 = 57 from rfl,
        show (7#64 : Word).toNat % 64 = 7 from rfl, hhi_eq]
    have hst2 := step_callAt (cur := 682) (tgt := IDX_EMIT_PAIR) (by decide) (by decide) hcCall u hupc
    set v := (u.setReg .x31 (base + BitVec.ofNat 64 (4 * 683))).setPC
      (base + BitVec.ofNat 64 (4 * IDX_EMIT_PAIR)) with hv
    have hreg2 : RegsPreserved [.x31] u v :=
      (setReg_regsPreserved (by decide) u _).trans (setPC_regsPreserved _ _ _) (fun _ h => h) (fun _ h => h)
    have hbuf1 : BitBuf v (OFF_CHAIN + 121 * 132) N :=
      (hbuf.of_frame (hreg1 .x15 (by decide)) (hreg1 .x16 (by decide)) (hreg1 .x17 (by decide)) hmem1
        (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; left; omega)).of_frame
        (rs := []) (hreg2 .x15 (by decide)) (hreg2 .x16 (by decide)) (hreg2 .x17 (by decide))
        (fun _ _ => rfl) (fun _ h => by cases h)
    obtain ⟨w, k3, hk3, hst3, hwpc, hreg3, hmem3, hbuf3⟩ :=
      emit_pair_run hlp.emit64 hlp.emitJump hlp.emitVarHi hlp.emitVarLo hlp.emitRet v rfl
        (OFF_CHAIN + 121 * 132) N 57 hbuf1 (by decide) (by decide) (by decide)
        (nodeLo0 (p.chainLike 132)) ((nodeLo1 (p.chainLike 132) <<< 7) >>> 7) hlo_lt
        (by rw [hreg2 .x10 (by decide)]; simp [hu, symSeg1Body.res, RegFile.get, E.eval, UnOp.eval, LoadKind.fromWord, hx13, hnd.1])
        (by rw [hreg2 .x11 (by decide)]; simp [hu, symSeg1Body.res, RegFile.get, E.eval, BinOp.eval, UnOp.eval, LoadKind.fromWord, hx13, hnd.2.1])
        (by rw [hreg2 .x12 (by decide)]; simp [hu, symSeg1Body.res, RegFile.get, E.eval])
    have hwpc' : w.pc = base + BitVec.ofNat 64 (4 * 683) := by
      rw [hwpc, hv, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
      exact bv_ret_base_align hcTail (by decide) 683 (by decide)
    have hw13 : w.getReg .x13 = BitVec.ofNat 64 (slotA 132) := by
      rw [hreg3 .x13 (by decide), hreg2 .x13 (by decide), hreg1 .x13 (by decide), hx13]
    have hw28 : w.getReg .x28 = 0x30a0#64 := by
      rw [hreg3 .x28 (by decide), hreg2 .x28 (by decide), hreg1 .x28 (by decide), hx28]
    have hw29 : w.getReg .x29 = BitVec.ofNat 64 (0x1a20 + 8 * (10 + 132)) := by
      rw [hreg3 .x29 (by decide), hreg2 .x29 (by decide), hreg1 .x29 (by decide), hx29]
    have hobl4 : symSeg1Tail.res.obligs w := by simp [Result.obligs, symSeg1Tail.res, Oblig.all]
    have hst4 := symRun_reloc symSeg1Tail indepSeg1Tail hcTail w hwpc' hobl4
    set t := symSeg1Tail.res.st.toState w
      (symSeg1Tail.res.pc.eval w + ((base + BitVec.ofNat 64 (4 * 683)) - 0x1000#64)) with ht
    have hreg4 : RegsPreserved [.x13, .x29] w t := SymState.regsPreserved presSeg1Tail w _
    have hmem4 : ∀ a, t.getMem a = w.getMem a := SymState.memEq_of_nil rfl w _
    have hadd32 : BitVec.ofNat 64 (slotA 132) + 32#64 = 0x30a0#64 := by decide
    have hultF : (0x30a0#64 : Word).ult 0x30a0#64 = false := by decide
    have hP_eq : OFF_CHAIN + 121 * 132 + 64 + 57 = OFF_TOP := by decide
    rw [hlo_eq, hP_eq] at hbuf3
    refine ⟨t, 10 + 1 + k3 + 3, N + (p.chainLike 132).toNat % 2 ^ 121 * 2 ^ (OFF_CHAIN + 121 * 132), by omega,
      (((Steps.of_eq hst1 (by simp [symSeg1Body.res]) (by simp [symSeg1Body.res])).trans hst2).trans
        hst3).trans (Steps.of_eq hst4 (by simp [symSeg1Tail.res]) (by simp [symSeg1Tail.res])),
      by simp only [ht, SymState.toState_pc, symSeg1Tail.res, E.eval, BinOp.eval, CmpOp.eval,
           hw13, hw28, hadd32, hultF, Bool.false_eq_true, ↓reduceIte]
         exact bv_reloc_off base (BitVec.ofNat 64 (4 * 683)) _ _ (by decide),
      ((hreg1.trans hreg2 (by decide) (by decide)).trans hreg3 (fun _ h => h) (by decide)).trans
        hreg4 (fun _ h => h) (by decide),
      by simp [ht, symSeg1Tail.res, RegFile.get, E.eval, BinOp.eval, hw13, hadd32],
      by rw [hreg4 .x14 (by decide), hreg3 .x14 (by decide), hreg2 .x14 (by decide), hreg1 .x14 (by decide), hx14],
      fun a ha => by
        rw [hmem4 a, hmem3 a (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; exact ha _ (by simp))]
        exact hmem1 a (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; exact ha _ (by simp)),
      hbuf3.of_frame (rs := []) (hreg4 .x15 (by decide)) (hreg4 .x16 (by decide)) (hreg4 .x17 (by decide))
        (fun a _ => hmem4 a) (fun _ h => by cases h),
      ?_, ?_⟩
    · intro k hk
      rw [testBit_append hbuf.lt]
      by_cases hk1 : k < OFF_CHAIN + 121 * 132
      · rw [if_pos hk1]; exact hbits k hk1
      · rw [if_neg hk1, Nat.testBit_mod_two_pow]
        have hklt : k - (OFF_CHAIN + 121 * 132) < 121 := by omega
        rw [decide_eq_true hklt, Bool.true_and]
        unfold encodeSig
        rw [ofBits_getLsbD _ _ _ (by omega)]
        rw [if_neg (by omega), if_pos hk]
        have hq : (k - OFF_CHAIN) / 121 = 132 := by omega
        have hr : (k - OFF_CHAIN) % 121 = k - (OFF_CHAIN + 121 * 132) := by omega
        rw [hq, hr, BitVec.getLsbD]
    · intro i hi1 hi2
      have hi : i = 132 := by omega
      subst hi
      rw [hmem4, hmem3 _ (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
        right; rw [hdig_toNat]; omega)]
      exact hudig
  | succ rem' ih =>
    intro idx hsum N s hpc hx13 hx14 hx28 hx29 hbuf hbits hchains
    have hwc := wire_consts
    have hidx_lt : idx < 132 := by omega
    have hnd := hchains idx le_rfl (by omega)
    have hsl_toNat : (BitVec.ofNat 64 (slotA idx)).toNat = slotA idx := bv_ofNat_toNat_of_lt (by unfold slotA; omega)
    have hsl8 : (BitVec.ofNat 64 (slotA idx) + 8#64).toNat = slotA idx + 8 := by
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]; exact bv_ofNat_toNat_of_lt (by unfold slotA; omega)
    have hsl16 : (BitVec.ofNat 64 (slotA idx) + 16#64).toNat = slotA idx + 16 := by
      rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add]; exact bv_ofNat_toNat_of_lt (by unfold slotA; omega)
    have hdig_toNat : (BitVec.ofNat 64 (0x1a20 + 8 * (10 + idx))).toNat = 0x1a20 + 8 * (10 + idx) :=
      bv_ofNat_toNat_of_lt (by omega)
    have hobl1 : symSeg1Body.res.obligs s := by
      simp only [Result.obligs, symSeg1Body.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
        hx13, hx29, BitVec.add_zero, and_true]
      exact ⟨accessValid_of_nat _ 8 (by rw [hdig_toNat]; unfold MEMORY_BYTES; omega) (by rw [hdig_toNat]; omega),
        accessValid_of_nat _ 8 (by rw [hsl16]; unfold slotA MEMORY_BYTES; omega) (by rw [hsl16]; unfold slotA; omega),
        accessValid_of_nat _ 8 (by rw [hsl8]; unfold slotA MEMORY_BYTES; omega) (by rw [hsl8]; unfold slotA; omega),
        accessValid_of_nat _ 8 (by rw [hsl_toNat]; unfold slotA MEMORY_BYTES; omega) (by rw [hsl_toNat]; unfold slotA; omega)⟩
    have hst1 := symRun_reloc symSeg1Body indepSeg1Body hcBody s hpc hobl1
    set u := symSeg1Body.res.st.toState s
      (symSeg1Body.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 672)) - 0x1000#64)) with hu
    have hreg1 : RegsPreserved [.x6, .x7, .x10, .x11, .x12] s u := SymState.regsPreserved presSeg1Body s _
    have hmem1 : MemEqOutside [(0x1a20 + 8 * (10 + idx), 0x1a20 + 8 * (10 + idx + 1))] s u := by
      apply SymState.memEqOutside s _
      intro kv hkv a ha
      have h0 := ha (0x1a20 + 8 * (10 + idx), 0x1a20 + 8 * (10 + idx + 1)) (by simp)
      simp only [symSeg1Body.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl
      intro heq; have := congrArg BitVec.toNat heq
      simp only [Addr.eval, E.eval, hx29, BitVec.add_zero, hdig_toNat] at this; omega
    have hupc : u.pc = base + BitVec.ofNat 64 (4 * 682) := by
      simp only [hu, SymState.toState_pc, symSeg1Body.res, E.eval]
      exact bv_reloc_off base (BitVec.ofNat 64 (4 * 672)) _ _ (by decide)
    obtain ⟨hhi_eq, hlo_eq, hlo_lt⟩ := node_split121 (p.chainLike idx)
    have hudig : u.getMem (BitVec.ofNat 64 (0x1a20 + 8 * (10 + idx))) =
        BitVec.ofNat 64 ((p.chainLike idx).toNat / 2 ^ 121) := by
      simp only [hu, SymState.toState_getMem, symSeg1Body.res, memEval, Addr.eval, E.eval,
        BinOp.eval, UnOp.eval, LoadKind.fromWord, hx13, hx29, BitVec.add_zero, ↓reduceIte,
        hnd.2.1, hnd.2.2, show (57#64 : Word).toNat % 64 = 57 from rfl,
        show (7#64 : Word).toNat % 64 = 7 from rfl, hhi_eq]
    have hst2 := step_callAt (cur := 682) (tgt := IDX_EMIT_PAIR) (by decide) (by decide) hcCall u hupc
    set v := (u.setReg .x31 (base + BitVec.ofNat 64 (4 * 683))).setPC
      (base + BitVec.ofNat 64 (4 * IDX_EMIT_PAIR)) with hv
    have hreg2 : RegsPreserved [.x31] u v :=
      (setReg_regsPreserved (by decide) u _).trans (setPC_regsPreserved _ _ _) (fun _ h => h) (fun _ h => h)
    have hbuf1 : BitBuf v (OFF_CHAIN + 121 * idx) N :=
      (hbuf.of_frame (hreg1 .x15 (by decide)) (hreg1 .x16 (by decide)) (hreg1 .x17 (by decide)) hmem1
        (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; left; omega)).of_frame
        (rs := []) (hreg2 .x15 (by decide)) (hreg2 .x16 (by decide)) (hreg2 .x17 (by decide))
        (fun _ _ => rfl) (fun _ h => by cases h)
    obtain ⟨w, k3, hk3, hst3, hwpc, hreg3, hmem3, hbuf3⟩ :=
      emit_pair_run hlp.emit64 hlp.emitJump hlp.emitVarHi hlp.emitVarLo hlp.emitRet v rfl
        (OFF_CHAIN + 121 * idx) N 57 hbuf1 (by decide) (by decide) (by omega)
        (nodeLo0 (p.chainLike idx)) ((nodeLo1 (p.chainLike idx) <<< 7) >>> 7) hlo_lt
        (by rw [hreg2 .x10 (by decide)]; simp [hu, symSeg1Body.res, RegFile.get, E.eval, UnOp.eval, LoadKind.fromWord, hx13, hnd.1])
        (by rw [hreg2 .x11 (by decide)]; simp [hu, symSeg1Body.res, RegFile.get, E.eval, BinOp.eval, UnOp.eval, LoadKind.fromWord, hx13, hnd.2.1])
        (by rw [hreg2 .x12 (by decide)]; simp [hu, symSeg1Body.res, RegFile.get, E.eval])
    have hwpc' : w.pc = base + BitVec.ofNat 64 (4 * 683) := by
      rw [hwpc, hv, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
      exact bv_ret_base_align hcTail (by decide) 683 (by decide)
    have hw13 : w.getReg .x13 = BitVec.ofNat 64 (slotA idx) := by
      rw [hreg3 .x13 (by decide), hreg2 .x13 (by decide), hreg1 .x13 (by decide), hx13]
    have hw28 : w.getReg .x28 = 0x30a0#64 := by
      rw [hreg3 .x28 (by decide), hreg2 .x28 (by decide), hreg1 .x28 (by decide), hx28]
    have hw29 : w.getReg .x29 = BitVec.ofNat 64 (0x1a20 + 8 * (10 + idx)) := by
      rw [hreg3 .x29 (by decide), hreg2 .x29 (by decide), hreg1 .x29 (by decide), hx29]
    have hobl4 : symSeg1Tail.res.obligs w := by simp [Result.obligs, symSeg1Tail.res, Oblig.all]
    have hst4 := symRun_reloc symSeg1Tail indepSeg1Tail hcTail w hwpc' hobl4
    set s' := symSeg1Tail.res.st.toState w
      (symSeg1Tail.res.pc.eval w + ((base + BitVec.ofNat 64 (4 * 683)) - 0x1000#64)) with hs'
    have hreg4 : RegsPreserved [.x13, .x29] w s' := SymState.regsPreserved presSeg1Tail w _
    have hmem4 : ∀ a, s'.getMem a = w.getMem a := SymState.memEq_of_nil rfl w _
    have hadd32 : BitVec.ofNat 64 (slotA idx) + 32#64 = BitVec.ofNat 64 (slotA (idx + 1)) := by
      rw [show (32#64 : Word) = BitVec.ofNat 64 32 from rfl, bv_ofNat_add]; congr 1
    have hadd8 : BitVec.ofNat 64 (0x1a20 + 8 * (10 + idx)) + 8#64 =
        BitVec.ofNat 64 (0x1a20 + 8 * (10 + (idx + 1))) := by
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]; congr 1
    have hultT : (BitVec.ofNat 64 (slotA (idx + 1))).ult 0x30a0#64 = true := by
      rw [BitVec.ult, bv_ofNat_toNat_of_lt (by unfold slotA; omega),
        show (0x30a0#64 : Word).toNat = 0x30a0 from rfl, decide_eq_true (by unfold slotA; omega)]
    have hs'pc : s'.pc = base + BitVec.ofNat 64 (4 * 672) := by
      simp only [hs', SymState.toState_pc, symSeg1Tail.res, E.eval, BinOp.eval, CmpOp.eval,
        hw13, hw28, hadd32, hultT, ↓reduceIte]
      exact bv_reloc_off base (BitVec.ofNat 64 (4 * 683)) _ _ (by decide)
    set N1 := N + (p.chainLike idx).toNat % 2 ^ 121 * 2 ^ (OFF_CHAIN + 121 * idx)
    have hbuf3' : BitBuf s' (OFF_CHAIN + 121 * (idx + 1)) N1 := by
      rw [hlo_eq, show OFF_CHAIN + 121 * idx + 64 + 57 = OFF_CHAIN + 121 * (idx + 1) by omega] at hbuf3
      exact hbuf3.of_frame (rs := []) (hreg4 .x15 (by decide)) (hreg4 .x16 (by decide)) (hreg4 .x17 (by decide))
        (fun a _ => hmem4 a) (fun _ h => by cases h)
    have hbits1 : ∀ k < OFF_CHAIN + 121 * (idx + 1), N1.testBit k = (encodeSig p).getLsbD k := by
      intro k hk
      rw [testBit_append hbuf.lt]
      by_cases hk1 : k < OFF_CHAIN + 121 * idx
      · rw [if_pos hk1]; exact hbits k hk1
      · rw [if_neg hk1, Nat.testBit_mod_two_pow]
        have hklt : k - (OFF_CHAIN + 121 * idx) < 121 := by omega
        rw [decide_eq_true hklt, Bool.true_and]
        unfold encodeSig
        rw [ofBits_getLsbD _ _ _ (by omega)]
        rw [if_neg (by omega), if_pos (by omega)]
        have hq : (k - OFF_CHAIN) / 121 = idx := by omega
        have hr : (k - OFF_CHAIN) % 121 = k - (OFF_CHAIN + 121 * idx) := by omega
        rw [hq, hr, BitVec.getLsbD]
    have hmem_step : MemEqOutside [(80, 80 + S_BYTES), (0x1a20 + 8 * (10 + idx), 0x1a20 + 8 * (10 + idx + 1))] s s' :=
      fun a ha => by
        rw [hmem4 a, hmem3 a (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; exact ha _ (by simp))]
        exact hmem1 a (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; exact ha _ (by simp))
    have hchains' : ∀ i, idx + 1 ≤ i → i < 133 → NodeAt s' (BitVec.ofNat 64 (slotA i)) (p.chainLike i) := by
      intro i hi1 hi2
      exact (hchains i (by omega) hi2).of_memEqOutside hmem_step
        (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl <;> (right; rw [bv_ofNat_toNat_of_lt (by unfold slotA; omega)]; unfold slotA; omega))
        (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          have ha : (BitVec.ofNat 64 (slotA i) + 8#64).toNat = slotA i + 8 := by
            rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]; exact bv_ofNat_toNat_of_lt (by unfold slotA; omega)
          rcases hr with rfl | rfl <;> (right; rw [ha]; unfold slotA; omega))
        (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          have ha : (BitVec.ofNat 64 (slotA i) + 16#64).toNat = slotA i + 16 := by
            rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add]; exact bv_ofNat_toNat_of_lt (by unfold slotA; omega)
          rcases hr with rfl | rfl <;> (right; rw [ha]; unfold slotA; omega))
    obtain ⟨t, st_tail, N', hst_tail_le, hst_tail, htpc, hreg_tail, ht13, ht14, hmem_tail, hbuf_tail, hbits_tail, hdigs_tail⟩ :=
      ih (idx + 1) (by omega) N1 s' hs'pc
        (by simp [hs', symSeg1Tail.res, RegFile.get, E.eval, BinOp.eval, hw13, hadd32])
        (by rw [hreg4 .x14 (by decide), hreg3 .x14 (by decide), hreg2 .x14 (by decide), hreg1 .x14 (by decide), hx14])
        (by rw [hreg4 .x28 (by decide), hw28])
        (by simp [hs', symSeg1Tail.res, RegFile.get, E.eval, BinOp.eval, hw29, hadd8])
        hbuf3' hbits1 hchains'
    have hreg_step : RegsPreserved leafClob s s' :=
      ((hreg1.trans hreg2 (by decide) (by decide)).trans hreg3 (fun _ h => h) (by decide)).trans
        hreg4 (fun _ h => h) (by decide)
    refine ⟨t, 10 + 1 + k3 + 3 + st_tail, N', by omega,
      ((((Steps.of_eq hst1 (by simp [symSeg1Body.res]) (by simp [symSeg1Body.res])).trans hst2).trans
        hst3).trans (Steps.of_eq hst4 (by simp [symSeg1Tail.res]) (by simp [symSeg1Tail.res]))).trans hst_tail,
      htpc, hreg_step.trans hreg_tail (fun _ h => h) (fun _ h => h), ht13, ht14, ?_, hbuf_tail, hbits_tail, ?_⟩
    · refine (hmem_step.mono (fun a ha r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact ha _ (by simp)
        · have h0 := ha (0x1a20 + 8 * (10 + idx), 0x1a20 + 8 * 143) (by simp); omega)).trans
        (hmem_tail.mono (fun a ha r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · exact ha _ (by simp)
          · have h0 := ha (0x1a20 + 8 * (10 + idx), 0x1a20 + 8 * 143) (by simp); omega))
    · intro i hi1 hi2
      by_cases hieq : i = idx
      · subst hieq
        rw [hmem_tail _ (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · right; rw [hdig_toNat]; omega
          · left; rw [hdig_toNat]; omega)]
        rw [hmem4, hmem3 _ (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
          right; rw [hdig_toNat]; omega)]
        exact hudig
      · exact hdigs_tail i (by omega) hi2
theorem stage1_run {im : Image} {base : Word}
    (hc1 : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_SEG1)) seg1) (hlp : HelpersAt im base)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * IDX_SEG1))
    (p : ParsedSig) (nds : List Node)
    (hpm : PackMem s p nds)
    (hx14 : s.getReg .x14 = 0x1a20#64)
    (hbuf : BitBuf s OFF_CHAIN p.r.toNat) :
    ∃ t steps N, steps ≤ 4394 ∧ Steps im s steps steps t ∧
      t.pc = base + BitVec.ofNat 64 (4 * IDX_SEG2) ∧
      RegsPreserved leafClob s t ∧
      t.getReg .x13 = 0x30a0#64 ∧
      t.getReg .x14 = 0x1a20#64 ∧
      MemEqOutside [(80, 80 + S_BYTES), (0x1a70, 0x1e98)] s t ∧
      BitBuf t OFF_TOP N ∧
      (∀ k < OFF_TOP, N.testBit k = (encodeSig p).getLsbD k) ∧
      (∀ i < 133, t.getMem (BitVec.ofNat 64 (0x1a20 + 8 * (10 + i))) =
        BitVec.ofNat 64 ((p.chainLike i).toNat / 2 ^ 121)) := by
  unfold seg1 at hc1
  obtain ⟨hc1Pre, hcJmp⟩ := CodeAt.split hc1 (len := 18) rfl
  obtain ⟨hcA, hcTail⟩ := CodeAt.split hc1Pre (len := 15) rfl
  obtain ⟨hcB, hcCall⟩ := CodeAt.split hcA (len := 14) rfl
  obtain ⟨hcInit, hcBody⟩ := CodeAt.split hcB (len := 4) rfl
  have hobl1 : symSeg1Init.res.obligs s := by simp [Result.obligs, symSeg1Init.res, Oblig.all]
  have hst1 := symRun_reloc symSeg1Init indepSeg1Init hcInit s hpc hobl1
  set u := symSeg1Init.res.st.toState s
    (symSeg1Init.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * IDX_SEG1)) - 0x1000#64)) with hu
  have hreg1 : RegsPreserved [.x13, .x28, .x29] s u := SymState.regsPreserved presSeg1Init s _
  have hmem1 : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * 672) := by
    simp only [hu, SymState.toState_pc, symSeg1Init.res, E.eval]
    exact bv_reloc_off base (BitVec.ofNat 64 (4 * IDX_SEG1)) _ _ (by decide)
  have hbits0 : ∀ k < OFF_CHAIN + 121 * 0, p.r.toNat.testBit k = (encodeSig p).getLsbD k := by
    intro k hk
    have hwc := wire_consts
    unfold encodeSig
    rw [ofBits_getLsbD _ _ _ (by omega), if_pos (by omega), BitVec.getLsbD]
  obtain ⟨w, st2, N, hst2_le, hst2, hwpc, hreg2, hw13, hw14, hmem2, hbuf2, hbits2, hdigs2⟩ :=
    stage1_loop_run hcBody hcCall hcTail hlp p 132 0 (by decide) p.r.toNat u hupc
      (by simp [hu, symSeg1Init.res, RegFile.get, E.eval]; rfl)
      (by rw [hreg1 .x14 (by decide), hx14])
      (by simp [hu, symSeg1Init.res, RegFile.get, E.eval, BinOp.eval])
      (by simp [hu, symSeg1Init.res, RegFile.get, E.eval, BinOp.eval, hx14])
      (hbuf.of_frame (rs := []) (hreg1 .x15 (by decide)) (hreg1 .x16 (by decide)) (hreg1 .x17 (by decide))
        (fun a _ => hmem1 a) (fun _ h => by cases h))
      hbits0
      (fun i _ hi => (hpm.chains i hi).of_memEqOutside (ranges := []) (fun a _ => hmem1 a)
        (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h))
  have hst3 := step_jumpAt (cur := 686) (tgt := IDX_SEG2) (by decide) (by decide) hcJmp w hwpc
  set t := w.setPC (base + BitVec.ofNat 64 (4 * IDX_SEG2)) with ht
  exact ⟨t, 4 + st2 + 1, N, by omega,
    ((Steps.of_eq hst1 (by simp [symSeg1Init.res]) (by simp [symSeg1Init.res])).trans hst2).trans hst3,
    rfl, (hreg1.trans hreg2 (by decide) (fun _ h => h)).trans (setPC_regsPreserved _ w _) (fun _ h => h) (fun _ h => h),
    by rw [ht, MachineState.getReg_setPC, hw13], by rw [ht, MachineState.getReg_setPC, hw14],
    fun a ha => by rw [ht, MachineState.getMem_setPC]; exact (hmem2 a ha).trans (hmem1 a),
    hbuf2.setPC _,
    hbits2, fun i hi => by rw [ht, MachineState.getMem_setPC]; exact hdigs2 i (Nat.zero_le _) hi⟩
private def hlpPackPostTail : List (BitVec 32) := hlp_pack_path_post.drop 3
shrincs_block symPackPostTail := symRun {} hlpPackPostTail 0x1000#64 8
private theorem indepPackPostTail : allPcIndep hlpPackPostTail = true := rfl
private theorem presPackPostTail : regFilePreserved [.x5, .x11] symPackPostTail.res.st.regs = true := rfl
shrincs_block symSeg2Init := symRun {} seg2_init 0x1000#64 8
private theorem indepSeg2Init : allPcIndep seg2_init = true := rfl
private theorem presSeg2Init : regFilePreserved [.x12, .x28, .x29, .x30] symSeg2Init.res.st.regs = true := rfl
shrincs_block symSeg2Load := symRun {} seg2_load 0x1000#64 4
private theorem indepSeg2Load : allPcIndep seg2_load = true := rfl
private theorem presSeg2Load : regFilePreserved [.x10, .x11] symSeg2Load.res.st.regs = true := rfl
shrincs_block symSeg2Tail := symRun {} seg2_tail 0x1000#64 6
private theorem indepSeg2Tail : allPcIndep seg2_tail = true := rfl
private theorem presSeg2Tail : regFilePreserved [.x12, .x28, .x29] symSeg2Tail.res.st.regs = true := rfl
theorem w2_split {x wh : Nat} (hx : x < 2 ^ 128) (hwh1 : 1 ≤ wh) (hwh2 : wh < 64) :
    (BitVec.ofNat 64 (x / 2 ^ 64) >>> wh) = BitVec.ofNat 64 (x / 2 ^ (64 + wh)) ∧
    (BitVec.ofNat 64 x).toNat + (((BitVec.ofNat 64 (x / 2 ^ 64) <<< (64 - wh)) >>> (64 - wh))).toNat * 2 ^ 64 =
      x % 2 ^ (64 + wh) ∧
    (((BitVec.ofNat 64 (x / 2 ^ 64) <<< (64 - wh)) >>> (64 - wh))).toNat < 2 ^ wh := by
  have hhi_lt : x / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by
    have : (2 : Nat) ^ 64 * 2 ^ 64 = 2 ^ 128 := by rw [← pow_add]
    linarith)
  have hsh : (((BitVec.ofNat 64 (x / 2 ^ 64) <<< (64 - wh)) >>> (64 - wh))).toNat =
      (x / 2 ^ 64) % 2 ^ wh := by
    rw [bv_shl_shr_toNat _ (64 - wh) (by omega), bv_ofNat_toNat_of_lt hhi_lt,
      show 64 - (64 - wh) = wh by omega]
  refine ⟨?_, ?_, by rw [hsh]; exact Nat.mod_lt _ (by positivity)⟩
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt hhi_lt, Nat.shiftRight_eq_div_pow,
      pow_add, ← Nat.div_div_eq_div_mul,
      bv_ofNat_toNat_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) hhi_lt)]
  · rw [BitVec.toNat_ofNat, hsh, pow_add, Nat.mod_mul, Nat.mul_comm (2 ^ 64)]
private theorem pack_post_tail_run {im : Image} {base : Word}
    (hlp : HelpersAt im base)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * (IDX_PACK_PATH + 11)))
    (P N wh dst x : Nat) (hbuf : BitBuf s P N)
    (hwh1 : 1 ≤ wh) (hwh63 : wh ≤ 63) (hPW : P + 64 + wh ≤ 22024)
    (hdst_lo : 0x1a48 ≤ dst) (hdst_hi : dst + 8 ≤ 0x1a70) (hdst8 : dst % 8 = 0)
    (hx : x < 2 ^ 128)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 x)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 (x / 2 ^ 64))
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 wh)
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 dst) :
    ∃ t k, k ≤ 25 ∧ Steps im s k k t ∧
      t.pc = s.getReg .x31 &&& ~~~1#64 ∧
      RegsPreserved [.x5, .x11, .x15, .x16, .x17] s t ∧
      MemEqOutside [(80, 80 + S_BYTES), (dst, dst + 8)] s t ∧
      t.getMem (BitVec.ofNat 64 dst) = BitVec.ofNat 64 (x / 2 ^ (64 + wh)) ∧
      BitBuf t (P + 64 + wh) (N + x % 2 ^ (64 + wh) * 2 ^ P) := by
  have hca_tail : CodeAt im (base + BitVec.ofNat 64 (4 * (IDX_PACK_PATH + 11))) hlpPackPostTail := by
    have h0 := CodeAt.sub hlp.packPath 11 5 (by decide)
    rw [BitVec.add_assoc, bv_ofNat_add] at h0
    simpa only [show 4 * IDX_PACK_PATH + 4 * 11 = 4 * (IDX_PACK_PATH + 11) from rfl,
      show (hlp_pack_path.drop 11).take 5 = hlpPackPostTail from rfl] using h0
  have hobl : symPackPostTail.res.obligs s := by
    simp only [Result.obligs, symPackPostTail.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx29, BitVec.add_zero]
    apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> (try unfold MEMORY_BYTES) <;> omega
  have hst1 := symRun_reloc symPackPostTail indepPackPostTail hca_tail s hpc hobl
  set u := symPackPostTail.res.st.toState s
    (symPackPostTail.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * (IDX_PACK_PATH + 11))) - 0x1000#64)) with hu
  have hreg1 : RegsPreserved [.x5, .x11] s u := SymState.regsPreserved presPackPostTail s _
  have hmem1 : MemEqOutside [(dst, dst + 8)] s u := by
    intro a ha
    have hd := ha (dst, dst + 8) (by simp)
    have hne : a ≠ BitVec.ofNat 64 dst := fun h => by
      subst h; rw [bv_ofNat_toNat_of_lt (by omega)] at hd; omega
    simp only [hu, SymState.toState_getMem, symPackPostTail.res, memEval, Addr.eval, E.eval, hx29, BitVec.add_zero, if_neg hne]
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * IDX_PACK_PATH_JMP) := by
    simp only [hu, SymState.toState_pc, symPackPostTail.res, E.eval]
    exact bv_reloc_off base (BitVec.ofNat 64 (4 * (IDX_PACK_PATH + 11))) _ _ (by decide)
  obtain ⟨hhi_eq, hlo_eq, hlo_lt⟩ := w2_split hx hwh1 (by omega)
  have hwh_toNat : (BitVec.ofNat 64 wh).toNat = wh := bv_ofNat_toNat_of_lt (by omega)
  have hsh_sub : (0#64 : Word) - BitVec.ofNat 64 wh = BitVec.ofNat 64 (2 ^ 64 - wh) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_zero, hwh_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega
  have hsh_mod : (BitVec.ofNat 64 (2 ^ 64 - wh)).toNat % 64 = 64 - wh := by
    rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  have hu_mem : u.getMem (BitVec.ofNat 64 dst) = BitVec.ofNat 64 (x / 2 ^ (64 + wh)) := by
    simp only [hu, SymState.toState_getMem, symPackPostTail.res, memEval, Addr.eval, E.eval,
      BinOp.eval, hx11, hx12, hx29, BitVec.add_zero, if_pos rfl, hwh_toNat, Nat.mod_eq_of_lt (by omega : wh < 64)]
    exact hhi_eq
  have hu11 : u.getReg .x11 = (BitVec.ofNat 64 (x / 2 ^ 64) <<< (64 - wh)) >>> (64 - wh) := by
    simp only [hu, SymState.toState_getReg, symPackPostTail.res, RegFile.get, E.eval, BinOp.eval,
      hx11, hx12, hsh_sub, hsh_mod]
  have hstJ := step_jumpAt (cur := IDX_PACK_PATH_JMP) (tgt := IDX_EMIT_PAIR) (by decide) (by decide)
    hlp.packPathJmp u hupc
  set uj := u.setPC (base + BitVec.ofNat 64 (4 * IDX_EMIT_PAIR)) with huj
  have hbuf_uj : BitBuf uj P N :=
    (hbuf.of_frame (hreg1 .x15 (by decide)) (hreg1 .x16 (by decide)) (hreg1 .x17 (by decide)) hmem1
      (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; left; omega)).setPC _
  obtain ⟨t, ke, hke, hstE, htpc, hregE, hmemE, hbufE⟩ :=
    emit_pair_run hlp.emit64 hlp.emitJump hlp.emitVarHi hlp.emitVarLo hlp.emitRet uj rfl
      P N wh hbuf_uj hwh1 hwh63 hPW (BitVec.ofNat 64 x)
      ((BitVec.ofNat 64 (x / 2 ^ 64) <<< (64 - wh)) >>> (64 - wh)) hlo_lt
      (by rw [huj, MachineState.getReg_setPC, hreg1 .x10 (by decide), hx10])
      (by rw [huj, MachineState.getReg_setPC, hu11])
      (by rw [huj, MachineState.getReg_setPC, hreg1 .x12 (by decide), hx12])
  rw [hlo_eq] at hbufE
  have hdst_out : (BitVec.ofNat 64 dst).toNat < 80 ∨ 80 + S_BYTES ≤ (BitVec.ofNat 64 dst).toNat := by
    rw [bv_ofNat_toNat_of_lt (by omega)]; right; unfold S_BYTES; omega
  have hreg1j : RegsPreserved [.x5, .x11] s uj :=
    hreg1.trans (setPC_regsPreserved ([] : List Reg) u _) (fun _ h => h) (by decide)
  refine ⟨t, 5 + 1 + ke, by omega,
    ((Steps.of_eq hst1 (by simp [symPackPostTail.res]) (by simp [symPackPostTail.res])).trans hstJ).trans hstE,
    by rw [htpc, huj, MachineState.getReg_setPC, hreg1 .x31 (by decide)],
    hreg1j.trans hregE (by decide) (by decide),
    fun a ha => by
      rw [hmemE a (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact ha _ (by simp)),
          huj, MachineState.getMem_setPC]
      exact hmem1 a (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact ha _ (by simp)),
    by rw [hmemE _ (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact hdst_out),
           huj, MachineState.getMem_setPC, hu_mem],
    hbufE⟩
private def seg2Val (p : ParsedSig) (i : Nat) : Nat :=
  if i = 0 then p.authTopRem else p.carried (i - 1)
private def seg2Wh (i : Nat) : Nat := if i = 0 then 16 else 41
private def seg2Off (i : Nat) : Nat := if i = 0 then OFF_TOP else OFF_CARRY + AUTH0_LO * (i - 1)
private theorem stage2_loop_run {im : Image} {base : Word}
    (hcLoad : CodeAt im (base + BitVec.ofNat 64 (4 * 3987)) seg2_load)
    (hcCall : CodeAt im (base + BitVec.ofNat 64 (4 * 3989)) [callAt 3989 (IDX_PACK_PATH + 11)])
    (hcTail : CodeAt im (base + BitVec.ofNat 64 (4 * 3990)) seg2_tail)
    (hlp : HelpersAt im base)
    (p : ParsedSig) (hval_lt : ∀ i < 5, seg2Val p i < 2 ^ 128) :
    ∀ (rem i : Nat) (_hsum : i + (rem + 1) = 5) (N : Nat) (s : MachineState),
      s.pc = base + BitVec.ofNat 64 (4 * 3987) →
      s.getReg .x12 = BitVec.ofNat 64 (seg2Wh i) →
      s.getReg .x13 = 0x30a0#64 →
      s.getReg .x14 = 0x1a20#64 →
      s.getReg .x28 = BitVec.ofNat 64 (0x1090 + 16 * i) →
      s.getReg .x29 = BitVec.ofNat 64 (0x1a48 + 8 * i) →
      s.getReg .x30 = 0x10e0#64 →
      BitBuf s (seg2Off i) N →
      (∀ k < seg2Off i, N.testBit k = (encodeSig p).getLsbD k) →
      (∀ c, i ≤ c → c < 5 → W2At s (BitVec.ofNat 64 (0x1090 + 16 * c)) (seg2Val p c)) →
      ∃ t steps N', steps ≤ 32 * (rem + 1) ∧ Steps im s steps steps t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 3994) ∧
        RegsPreserved leafClob s t ∧
        t.getReg .x13 = 0x30a0#64 ∧
        t.getReg .x14 = 0x1a20#64 ∧
        MemEqOutside [(80, 80 + S_BYTES), (0x1a48 + 8 * i, 0x1a70)] s t ∧
        BitBuf t OFF_STREAM N' ∧
        (∀ k < OFF_STREAM, N'.testBit k = (encodeSig p).getLsbD k) ∧
        (∀ c, i ≤ c → c < 5 →
          t.getMem (BitVec.ofNat 64 (0x1a48 + 8 * c)) =
            BitVec.ofNat 64 (seg2Val p c / 2 ^ (64 + seg2Wh c))) := by
  intro rem
  induction rem with
  | zero =>
    intro i hsum N s hpc hx12 hx13 hx14 hx28 hx29 hx30 hbuf hbits hvals
    rcases wire_consts with ⟨hSB, hOC, hOT, hOCar, hOS, hOSm, hA0, hNM, hStrB⟩
    have hi4 : i = 4 := by omega
    subst hi4
    have hw2 := hvals 4 (le_refl _) (by decide)
    have hobl1 : symSeg2Load.res.obligs s := by
      simp only [Result.obligs, symSeg2Load.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx28, BitVec.add_zero]
      decide
    have hst1 := symRun_reloc symSeg2Load indepSeg2Load hcLoad s hpc hobl1
    set u := symSeg2Load.res.st.toState s
      (symSeg2Load.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 3987)) - 0x1000#64)) with hu
    have hreg1 : RegsPreserved [.x10, .x11] s u := SymState.regsPreserved presSeg2Load s _
    have hmem1 : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
    have hupc : u.pc = base + BitVec.ofNat 64 (4 * 3989) := by
      simp only [hu, SymState.toState_pc, symSeg2Load.res, E.eval]
      exact bv_reloc_off base (BitVec.ofNat 64 (4 * 3987)) _ _ (by decide)
    have hst2 := step_callAt (cur := 3989) (tgt := IDX_PACK_PATH + 11) (by decide) (by decide) hcCall u hupc
    set v := (u.setReg .x31 (base + BitVec.ofNat 64 (4 * 3990))).setPC
      (base + BitVec.ofNat 64 (4 * (IDX_PACK_PATH + 11))) with hv
    have hreg2 : RegsPreserved [.x31] u v :=
      (setReg_regsPreserved (by decide) u _).trans (setPC_regsPreserved _ _ _) (fun _ h => h) (fun _ h => h)
    have hbuf_v : BitBuf v (seg2Off 4) N :=
      (hbuf.of_frame (rs := []) (hreg1 .x15 (by decide)) (hreg1 .x16 (by decide)) (hreg1 .x17 (by decide))
        (fun a _ => hmem1 a) (fun _ h => by cases h)).of_frame (rs := [])
        (hreg2 .x15 (by decide)) (hreg2 .x16 (by decide)) (hreg2 .x17 (by decide))
        (fun _ _ => rfl) (fun _ h => by cases h)
    have hseg4 : seg2Off 4 = OFF_CARRY + AUTH0_LO * 3 := rfl
    obtain ⟨w, k3, hk3, hst3, hwpc, hreg3, hmem3, hw_dig, hbuf3⟩ :=
      pack_post_tail_run hlp v rfl (seg2Off 4) N 41 (0x1a48 + 8 * 4) (seg2Val p 4) hbuf_v
        (by decide) (by decide) (by omega) (by decide) (by decide) (by decide) (hval_lt 4 (by decide))
        (by rw [hreg2 .x10 (by decide)]; simp [hu, symSeg2Load.res, RegFile.get, E.eval, UnOp.eval, LoadKind.fromWord, hx28]; exact hw2.1)
        (by rw [hreg2 .x11 (by decide)]; simp [hu, symSeg2Load.res, RegFile.get, E.eval, UnOp.eval, LoadKind.fromWord, hx28]; exact hw2.2)
        (by rw [hreg2 .x12 (by decide), hreg1 .x12 (by decide), hx12]; rfl)
        (by rw [hreg2 .x29 (by decide), hreg1 .x29 (by decide), hx29])
    have hwpc' : w.pc = base + BitVec.ofNat 64 (4 * 3990) := by
      rw [hwpc, hv, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
      exact bv_ret_base_align hcTail (by decide) 3990 (by decide)
    have hw28 : w.getReg .x28 = BitVec.ofNat 64 (0x1090 + 16 * 4) := by
      rw [hreg3 .x28 (by decide), hreg2 .x28 (by decide), hreg1 .x28 (by decide), hx28]
    have hw30 : w.getReg .x30 = 0x10e0#64 := by
      rw [hreg3 .x30 (by decide), hreg2 .x30 (by decide), hreg1 .x30 (by decide), hx30]
    have hst4 := symRun_reloc symSeg2Tail indepSeg2Tail hcTail w hwpc' (by simp [Result.obligs, symSeg2Tail.res, Oblig.all])
    set t := symSeg2Tail.res.st.toState w
      (symSeg2Tail.res.pc.eval w + ((base + BitVec.ofNat 64 (4 * 3990)) - 0x1000#64)) with ht
    have hreg4 : RegsPreserved [.x12, .x28, .x29] w t := SymState.regsPreserved presSeg2Tail w _
    have hmem4 : ∀ a, t.getMem a = w.getMem a := SymState.memEq_of_nil rfl w _
    have hadd16 : BitVec.ofNat 64 (0x1090 + 16 * 4) + 16#64 = 0x10e0#64 := by decide
    have hultF : (0x10e0#64 : Word).ult 0x10e0#64 = false := by decide
    have hoff_eq : seg2Off 4 + 64 + 41 = OFF_STREAM := by omega
    rw [hoff_eq] at hbuf3
    have hreg12 : RegsPreserved leafClob s v := hreg1.trans hreg2 (by decide) (by decide)
    have hreg123 : RegsPreserved leafClob s w := hreg12.trans hreg3 (fun _ h => h) (by decide)
    refine ⟨t, 2 + 1 + k3 + 4, N + seg2Val p 4 % 2 ^ (64 + 41) * 2 ^ seg2Off 4, by omega,
      (((Steps.of_eq hst1 (by simp [symSeg2Load.res]) (by simp [symSeg2Load.res])).trans hst2).trans
        hst3).trans (Steps.of_eq hst4 (by simp [symSeg2Tail.res]) (by simp [symSeg2Tail.res])),
      by simp only [ht, SymState.toState_pc, symSeg2Tail.res, E.eval, BinOp.eval, CmpOp.eval,
           hw28, hw30, hadd16, hultF, Bool.false_eq_true, ↓reduceIte]
         exact bv_reloc_off base (BitVec.ofNat 64 (4 * 3990)) _ _ (by decide),
      hreg123.trans hreg4 (fun _ h => h) (by decide),
      by rw [hreg4 .x13 (by decide), hreg3 .x13 (by decide), hreg2 .x13 (by decide), hreg1 .x13 (by decide), hx13],
      by rw [hreg4 .x14 (by decide), hreg3 .x14 (by decide), hreg2 .x14 (by decide), hreg1 .x14 (by decide), hx14],
      fun a ha => by
        rw [hmem4 a, hmem3 a (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · exact ha _ (by simp)
          · have h0 := ha (0x1a48 + 8 * 4, 0x1a70) (by simp); omega)]
        exact hmem1 a,
      hbuf3.of_frame (rs := []) (hreg4 .x15 (by decide)) (hreg4 .x16 (by decide)) (hreg4 .x17 (by decide))
        (fun a _ => hmem4 a) (fun _ h => by cases h),
      ?_, ?_⟩
    · intro k hk
      rw [testBit_append hbuf.lt]
      by_cases hk1 : k < seg2Off 4
      · rw [if_pos hk1]; exact hbits k hk1
      · rw [if_neg hk1, Nat.testBit_mod_two_pow]
        have hklt : k - seg2Off 4 < 64 + 41 := by omega
        rw [decide_eq_true hklt, Bool.true_and]
        unfold encodeSig
        rw [ofBits_getLsbD _ _ _ (by omega)]
        have hk_ge_ch : ¬ (k < OFF_CHAIN) := by omega
        have hk_ge_top : ¬ (k < OFF_TOP) := by omega
        have hk_ge_car : ¬ (k < OFF_CARRY) := by omega
        rw [if_neg hk_ge_ch, if_neg hk_ge_top, if_neg hk_ge_car, if_pos hk]
        have hq : (k - OFF_CARRY) / AUTH0_LO = 3 := by rw [hA0] at *; omega
        have hr : (k - OFF_CARRY) % AUTH0_LO = k - seg2Off 4 := by rw [hA0] at *; omega
        rw [hq, hr]; rfl
    · intro c hc1 hc2
      have hc4 : c = 4 := by omega
      subst hc4; rw [hmem4]; exact hw_dig
  | succ rem ih =>
    intro i hsum N s hpc hx12 hx13 hx14 hx28 hx29 hx30 hbuf hbits hvals
    rcases wire_consts with ⟨hSB, hOC, hOT, hOCar, hOS, hOSm, hA0, hNM, hStrB⟩
    have hi_lt : i < 4 := by omega
    have hw2 := hvals i (le_refl _) (by omega)
    have hobl1 : symSeg2Load.res.obligs s := by
      simp only [Result.obligs, symSeg2Load.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx28, BitVec.add_zero]
      interval_cases i <;> decide
    have hst1 := symRun_reloc symSeg2Load indepSeg2Load hcLoad s hpc hobl1
    set u := symSeg2Load.res.st.toState s
      (symSeg2Load.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 3987)) - 0x1000#64)) with hu
    have hreg1 : RegsPreserved [.x10, .x11] s u := SymState.regsPreserved presSeg2Load s _
    have hmem1 : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
    have hupc : u.pc = base + BitVec.ofNat 64 (4 * 3989) := by
      simp only [hu, SymState.toState_pc, symSeg2Load.res, E.eval]
      exact bv_reloc_off base (BitVec.ofNat 64 (4 * 3987)) _ _ (by decide)
    have hst2 := step_callAt (cur := 3989) (tgt := IDX_PACK_PATH + 11) (by decide) (by decide) hcCall u hupc
    set v := (u.setReg .x31 (base + BitVec.ofNat 64 (4 * 3990))).setPC
      (base + BitVec.ofNat 64 (4 * (IDX_PACK_PATH + 11))) with hv
    have hreg2 : RegsPreserved [.x31] u v :=
      (setReg_regsPreserved (by decide) u _).trans (setPC_regsPreserved _ _ _) (fun _ h => h) (fun _ h => h)
    have hbuf_v : BitBuf v (seg2Off i) N :=
      (hbuf.of_frame (rs := []) (hreg1 .x15 (by decide)) (hreg1 .x16 (by decide)) (hreg1 .x17 (by decide))
        (fun a _ => hmem1 a) (fun _ h => by cases h)).of_frame (rs := [])
        (hreg2 .x15 (by decide)) (hreg2 .x16 (by decide)) (hreg2 .x17 (by decide))
        (fun _ _ => rfl) (fun _ h => by cases h)
    have hwh_bounds : 1 ≤ seg2Wh i ∧ seg2Wh i ≤ 63 := by unfold seg2Wh; split_ifs <;> omega
    have hPW : seg2Off i + 64 + seg2Wh i ≤ 22024 := by
      unfold seg2Off seg2Wh; split_ifs <;> rw [hA0] at * <;> omega
    obtain ⟨w, k3, hk3, hst3, hwpc, hreg3, hmem3, hw_dig, hbuf3⟩ :=
      pack_post_tail_run hlp v rfl (seg2Off i) N (seg2Wh i) (0x1a48 + 8 * i) (seg2Val p i) hbuf_v
        hwh_bounds.1 hwh_bounds.2 hPW (by omega) (by omega) (by omega) (hval_lt i (by omega))
        (by rw [hreg2 .x10 (by decide)]; simp [hu, symSeg2Load.res, RegFile.get, E.eval, UnOp.eval, LoadKind.fromWord, hx28]; exact hw2.1)
        (by rw [hreg2 .x11 (by decide)]; simp [hu, symSeg2Load.res, RegFile.get, E.eval, UnOp.eval, LoadKind.fromWord, hx28]; exact hw2.2)
        (by rw [hreg2 .x12 (by decide), hreg1 .x12 (by decide), hx12])
        (by rw [hreg2 .x29 (by decide), hreg1 .x29 (by decide), hx29])
    have hwpc' : w.pc = base + BitVec.ofNat 64 (4 * 3990) := by
      rw [hwpc, hv, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
      exact bv_ret_base_align hcTail (by decide) 3990 (by decide)
    have hw28 : w.getReg .x28 = BitVec.ofNat 64 (0x1090 + 16 * i) := by
      rw [hreg3 .x28 (by decide), hreg2 .x28 (by decide), hreg1 .x28 (by decide), hx28]
    have hw29 : w.getReg .x29 = BitVec.ofNat 64 (0x1a48 + 8 * i) := by
      rw [hreg3 .x29 (by decide), hreg2 .x29 (by decide), hreg1 .x29 (by decide), hx29]
    have hw30 : w.getReg .x30 = 0x10e0#64 := by
      rw [hreg3 .x30 (by decide), hreg2 .x30 (by decide), hreg1 .x30 (by decide), hx30]
    have hst4 := symRun_reloc symSeg2Tail indepSeg2Tail hcTail w hwpc' (by simp [Result.obligs, symSeg2Tail.res, Oblig.all])
    set m := symSeg2Tail.res.st.toState w
      (symSeg2Tail.res.pc.eval w + ((base + BitVec.ofNat 64 (4 * 3990)) - 0x1000#64)) with hm
    have hreg4 : RegsPreserved [.x12, .x28, .x29] w m := SymState.regsPreserved presSeg2Tail w _
    have hmem4 : ∀ a, m.getMem a = w.getMem a := SymState.memEq_of_nil rfl w _
    have hadd16 : BitVec.ofNat 64 (0x1090 + 16 * i) + 16#64 = BitVec.ofNat 64 (0x1090 + 16 * (i + 1)) := by
      rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add]; apply congrArg (BitVec.ofNat 64); omega
    have hadd8 : BitVec.ofNat 64 (0x1a48 + 8 * i) + 8#64 = BitVec.ofNat 64 (0x1a48 + 8 * (i + 1)) := by
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]; apply congrArg (BitVec.ofNat 64); omega
    have hultT : (BitVec.ofNat 64 (0x1090 + 16 * (i + 1))).ult 0x10e0#64 = true := by
      interval_cases i <;> decide
    have hmpc : m.pc = base + BitVec.ofNat 64 (4 * 3987) := by
      simp only [hm, SymState.toState_pc, symSeg2Tail.res, E.eval, BinOp.eval, CmpOp.eval,
        hw28, hw30, hadd16, hultT, ↓reduceIte]
      exact bv_reloc_off base (BitVec.ofNat 64 (4 * 3990)) _ _ (by decide)
    have hoff_next : seg2Off i + 64 + seg2Wh i = seg2Off (i + 1) := by
      interval_cases i <;> simp [seg2Off, seg2Wh, hOT, hOCar, hA0]
    rw [hoff_next] at hbuf3
    set N1 := N + seg2Val p i % 2 ^ (64 + seg2Wh i) * 2 ^ seg2Off i
    have hbits1 : ∀ k < seg2Off (i + 1), N1.testBit k = (encodeSig p).getLsbD k := by
      intro k hk
      rw [testBit_append hbuf.lt]
      by_cases hk1 : k < seg2Off i
      · rw [if_pos hk1]; exact hbits k hk1
      · rw [if_neg hk1, Nat.testBit_mod_two_pow]
        have hklt : k - seg2Off i < 64 + seg2Wh i := by omega
        rw [decide_eq_true hklt, Bool.true_and]
        unfold encodeSig
        rw [ofBits_getLsbD _ _ _ (by unfold seg2Off at hk; rw [hA0] at *; omega)]
        by_cases hi0 : i = 0
        · subst hi0
          have h0off : seg2Off 0 = OFF_TOP := rfl
          have h1off : seg2Off 1 = OFF_CARRY := by simp [seg2Off, hOCar, hA0]
          rw [h0off] at hk1 hklt ⊢; rw [h1off] at hk
          rw [if_neg (by omega), if_neg hk1, if_pos hk]; rfl
        · have hioff : seg2Off i = OFF_CARRY + AUTH0_LO * (i - 1) := by simp [seg2Off, hi0]
          have hi1off : seg2Off (i + 1) = OFF_CARRY + AUTH0_LO * i := by simp [seg2Off]
          have hival : seg2Val p i = p.carried (i - 1) := by simp [seg2Val, hi0]
          rw [hioff] at hk1 hklt ⊢; rw [hi1off] at hk; rw [hival]
          have h1 : ¬ (k < OFF_CHAIN) := by rw [hA0] at *; omega
          have h2 : ¬ (k < OFF_TOP) := by rw [hA0] at *; omega
          have h3 : ¬ (k < OFF_CARRY) := by rw [hA0] at *; omega
          have h4 : k < OFF_STREAM := by rw [hA0] at *; omega
          rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4]
          have hq : (k - OFF_CARRY) / AUTH0_LO = i - 1 := by rw [hA0] at *; omega
          have hr : (k - OFF_CARRY) % AUTH0_LO = k - (OFF_CARRY + AUTH0_LO * (i - 1)) := by rw [hA0] at *; omega
          rw [hq, hr]
    have hmem_m : MemEqOutside [(80, 80 + S_BYTES), (0x1a48 + 8 * i, 0x1a48 + 8 * i + 8)] s m :=
      fun a ha => by
        rw [hmem4 a, hmem3 a (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl <;> exact ha _ (by simp))]
        exact hmem1 a
    have hvals_m : ∀ c, i + 1 ≤ c → c < 5 → W2At m (BitVec.ofNat 64 (0x1090 + 16 * c)) (seg2Val p c) := by
      intro c hc1 hc2
      have h0 := hvals c (by omega) hc2
      have ha0 : (BitVec.ofNat 64 (0x1090 + 16 * c)).toNat = 0x1090 + 16 * c := bv_ofNat_toNat_of_lt (by omega)
      have ha8 : (BitVec.ofNat 64 (0x1090 + 16 * c) + 8#64).toNat = 0x1090 + 16 * c + 8 := by
        rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]; exact bv_ofNat_toNat_of_lt (by omega)
      exact ⟨(hmem_m _ (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl <;> [right; left] <;> rw [ha0] <;> omega)).trans h0.1,
        (hmem_m _ (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl <;> [right; left] <;> rw [ha8] <;> omega)).trans h0.2⟩
    obtain ⟨t, st_rest, N', hst_le, hst_rest, htpc, hreg_rest, ht13, ht14, hmem_rest, hbuf_t, hbits_t, hdigs_t⟩ :=
      ih (i + 1) (by omega) N1 m hmpc
        (by simp [hm, symSeg2Tail.res, RegFile.get, E.eval, seg2Wh])
        (by rw [hreg4 .x13 (by decide), hreg3 .x13 (by decide), hreg2 .x13 (by decide), hreg1 .x13 (by decide), hx13])
        (by rw [hreg4 .x14 (by decide), hreg3 .x14 (by decide), hreg2 .x14 (by decide), hreg1 .x14 (by decide), hx14])
        (by simp [hm, symSeg2Tail.res, RegFile.get, E.eval, BinOp.eval, hw28, hadd16])
        (by simp [hm, symSeg2Tail.res, RegFile.get, E.eval, BinOp.eval, hw29, hadd8])
        (by rw [hreg4 .x30 (by decide), hw30])
        (hbuf3.of_frame (rs := []) (hreg4 .x15 (by decide)) (hreg4 .x16 (by decide)) (hreg4 .x17 (by decide))
          (fun a _ => hmem4 a) (fun _ h => by cases h))
        hbits1 hvals_m
    have hreg12 : RegsPreserved leafClob s v := hreg1.trans hreg2 (by decide) (by decide)
    have hreg123 : RegsPreserved leafClob s w := hreg12.trans hreg3 (fun _ h => h) (by decide)
    have hreg_pre : RegsPreserved leafClob s m := hreg123.trans hreg4 (fun _ h => h) (by decide)
    refine ⟨t, 2 + 1 + k3 + 4 + st_rest, N', by omega,
      ((((Steps.of_eq hst1 (by simp [symSeg2Load.res]) (by simp [symSeg2Load.res])).trans hst2).trans
        hst3).trans (Steps.of_eq hst4 (by simp [symSeg2Tail.res]) (by simp [symSeg2Tail.res]))).trans hst_rest,
      htpc, hreg_pre.trans hreg_rest (fun _ h => h) (fun _ h => h), ht13, ht14, ?_, hbuf_t, hbits_t, ?_⟩
    · intro a ha
      rw [hmem_rest a (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact ha _ (by simp)
        · have h0 := ha (0x1a48 + 8 * i, 0x1a70) (by simp); omega)]
      exact hmem_m a (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact ha _ (by simp)
        · have h0 := ha (0x1a48 + 8 * i, 0x1a70) (by simp); omega)
    · intro c hc1 hc2
      by_cases hci : c = i
      · subst c
        have ha_i : (BitVec.ofNat 64 (0x1a48 + 8 * i)).toNat = 0x1a48 + 8 * i := bv_ofNat_toNat_of_lt (by omega)
        rw [hmem_rest _ (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · right; rw [ha_i]; omega
          · left; rw [ha_i]; omega), hmem4]
        exact hw_dig
      · exact hdigs_t c (by omega) hc2
theorem stage2_run {im : Image} {base : Word}
    (hc2A : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_SEG2)) seg2_A)
    (hc2B : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_SEG2B)) seg2_B) (hlp : HelpersAt im base)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * IDX_SEG2))
    (p : ParsedSig) (henc : Encodable p)
    (htop : W2At s ADDR_CARRY p.authTopRem)
    (hcar : ∀ l < 4, W2At s (ADDR_CARRY + BitVec.ofNat 64 (16 * (l + 1))) (p.carried l))
    (hx13 : s.getReg .x13 = 0x30a0#64) (hx14 : s.getReg .x14 = 0x1a20#64)
    (N : Nat) (hbuf : BitBuf s OFF_TOP N)
    (hbits : ∀ k < OFF_TOP, N.testBit k = (encodeSig p).getLsbD k) :
    ∃ t steps N', steps ≤ 166 ∧ Steps im s steps steps t ∧
      t.pc = base + BitVec.ofNat 64 (4 * IDX_SEG3) ∧
      RegsPreserved leafClob s t ∧
      t.getReg .x13 = 0x30a0#64 ∧
      t.getReg .x14 = 0x1a20#64 ∧
      MemEqOutside [(80, 80 + S_BYTES), (0x1a48, 0x1a70)] s t ∧
      BitBuf t OFF_STREAM N' ∧
      (∀ k < OFF_STREAM, N'.testBit k = (encodeSig p).getLsbD k) ∧
      t.getMem (BitVec.ofNat 64 (0x1a20 + 8 * 5)) = BitVec.ofNat 64 (p.authTopRem / 2 ^ 80) ∧
      (∀ l < 4, t.getMem (BitVec.ofNat 64 (0x1a20 + 8 * (6 + l))) =
        BitVec.ofNat 64 (p.carried l / 2 ^ AUTH0_LO)) := by
  have hsubInit : (seg2_A.drop 0).take 5 = seg2_init := by
    simp only [seg2_A, seg2_init, seg2_load, seg2_tail, List.append_assoc, List.cons_append, List.nil_append, List.drop_zero, List.take_succ_cons, List.take_zero]
  have hsubLoad : (seg2_A.drop 5).take 2 = seg2_load := by
    simp only [seg2_A, seg2_init, seg2_load, seg2_tail, List.append_assoc, List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero]
  have hsubCall : (seg2_A.drop 7).take 1 = [callAt 3989 (IDX_PACK_PATH + 11)] := by
    simp only [seg2_A, seg2_init, seg2_load, seg2_tail, List.append_assoc, List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero]
  have hsubTail : (seg2_A.drop 8).take 4 = seg2_tail := by
    simp only [seg2_A, seg2_init, seg2_load, seg2_tail, List.append_assoc, List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero]
  have hlenA : seg2_A.length = 12 := by simp [seg2_A, seg2_init, seg2_load, seg2_tail]
  have hcInit : CodeAt im (base + BitVec.ofNat 64 (4 * 3982)) seg2_init := by
    have h0 := CodeAt.sub hc2A 0 5 (by rw [hlenA]; omega)
    rw [show BitVec.ofNat 64 (4 * 0) = 0#64 from rfl, BitVec.add_zero, hsubInit] at h0; exact h0
  have hcLoad : CodeAt im (base + BitVec.ofNat 64 (4 * 3987)) seg2_load := by
    have h0 := CodeAt.sub hc2A 5 2 (by rw [hlenA]; omega)
    rw [BitVec.add_assoc, bv_ofNat_add, show 4 * IDX_SEG2 + 4 * 5 = 4 * 3987 from rfl, hsubLoad] at h0; exact h0
  have hcCall : CodeAt im (base + BitVec.ofNat 64 (4 * 3989)) [callAt 3989 (IDX_PACK_PATH + 11)] := by
    have h0 := CodeAt.sub hc2A 7 1 (by rw [hlenA]; omega)
    rw [BitVec.add_assoc, bv_ofNat_add, show 4 * IDX_SEG2 + 4 * 7 = 4 * 3989 from rfl, hsubCall] at h0; exact h0
  have hcTail : CodeAt im (base + BitVec.ofNat 64 (4 * 3990)) seg2_tail := by
    have h0 := CodeAt.sub hc2A 8 4 (by rw [hlenA])
    rw [BitVec.add_assoc, bv_ofNat_add, show 4 * IDX_SEG2 + 4 * 8 = 4 * 3990 from rfl, hsubTail] at h0; exact h0
  have hstI := symRun_reloc symSeg2Init indepSeg2Init hcInit s hpc (by simp [Result.obligs, symSeg2Init.res, Oblig.all])
  set u := symSeg2Init.res.st.toState s
    (symSeg2Init.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * IDX_SEG2)) - 0x1000#64)) with hu
  have hregI : RegsPreserved [.x12, .x28, .x29, .x30] s u := SymState.regsPreserved presSeg2Init s _
  have hmemI : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * 3987) := by
    simp only [hu, SymState.toState_pc, symSeg2Init.res, E.eval]
    exact bv_reloc_off base (BitVec.ofNat 64 (4 * IDX_SEG2)) _ _ (by decide)
  have hval_lt : ∀ i < 5, seg2Val p i < 2 ^ 128 := by
    intro i hi; unfold seg2Val; split_ifs with h0
    · exact lt_trans henc.2.2.1 (by decide +kernel)
    · have hl : i - 1 < 4 := by omega
      unfold ParsedSig.carried; rw [dif_pos hl]
      have hlt := henc.2.2.2.1 ⟨i - 1, hl⟩
      have hrad : htAuth0HiRadix (i - 1) * 2 ^ AUTH0_LO < 2 ^ 128 := by
        rcases (show i - 1 = 0 ∨ i - 1 = 1 ∨ i - 1 = 2 ∨ i - 1 = 3 by omega) with h | h | h | h <;> rw [h] <;> decide +kernel
      exact lt_trans hlt hrad
  have hvals : ∀ c, 0 ≤ c → c < 5 → W2At u (BitVec.ofNat 64 (0x1090 + 16 * c)) (seg2Val p c) := by
    intro c _ hc; unfold seg2Val; split_ifs with h0
    · subst h0; exact ⟨(hmemI _).trans htop.1, (hmemI _).trans htop.2⟩
    · have hl : c - 1 < 4 := by omega
      have h1 := hcar (c - 1) hl
      have ha : ADDR_CARRY + BitVec.ofNat 64 (16 * (c - 1 + 1)) = BitVec.ofNat 64 (0x1090 + 16 * c) := by
        rw [show (ADDR_CARRY : Word) = BitVec.ofNat 64 0x1090 from rfl, bv_ofNat_add]; congr 1; omega
      rw [ha] at h1; exact ⟨(hmemI _).trans h1.1, (hmemI _).trans h1.2⟩
  obtain ⟨t0, stL, N', hstL_le, hstL, ht0pc, hregL, ht013, ht014, hmemL, hbufL, hbitsL, hdigsL⟩ :=
    stage2_loop_run hcLoad hcCall hcTail hlp p hval_lt 4 0 (by decide) N u hupc
      (by simp [hu, symSeg2Init.res, RegFile.get, E.eval, seg2Wh])
      ((hregI .x13 (by decide)).trans hx13) ((hregI .x14 (by decide)).trans hx14)
      (by simp [hu, symSeg2Init.res, RegFile.get, E.eval, BinOp.eval])
      (by simp [hu, symSeg2Init.res, RegFile.get, E.eval, BinOp.eval, hx14])
      (by simp [hu, symSeg2Init.res, RegFile.get, E.eval, BinOp.eval])
      (hbuf.of_frame (rs := []) (hregI .x15 (by decide)) (hregI .x16 (by decide)) (hregI .x17 (by decide))
        (fun a _ => hmemI a) (fun _ h => by cases h))
      hbits hvals
  have hstJ := step_jumpAt (cur := 3994) (tgt := IDX_SEG3) (by decide) (by decide) hc2B t0 ht0pc
  set t := t0.setPC (base + BitVec.ofNat 64 (4 * IDX_SEG3)) with ht
  have hregIL : RegsPreserved leafClob s t0 := hregI.trans hregL (by decide) (fun _ h => h)
  refine ⟨t, 5 + stL + 1, N', by omega,
    ((Steps.of_eq hstI (by simp [symSeg2Init.res]) (by simp [symSeg2Init.res])).trans hstL).trans hstJ,
    rfl, hregIL.trans (setPC_regsPreserved _ t0 _) (fun _ h => h) (fun _ h => h),
    by rw [ht, MachineState.getReg_setPC, ht013], by rw [ht, MachineState.getReg_setPC, ht014],
    fun a ha => by rw [ht, MachineState.getMem_setPC, hmemL a ha, hmemI a],
    hbufL.setPC _, hbitsL,
    by rw [ht, MachineState.getMem_setPC]; exact hdigsL 0 (by decide) (by decide),
    fun l hl => by
      rw [ht, MachineState.getMem_setPC]
      have h0 := hdigsL (l + 1) (by omega) (by omega)
      simpa only [seg2Val, seg2Wh, show l + 1 ≠ 0 by omega, ite_false, Nat.add_sub_cancel,
        show 0x1a20 + 8 * (6 + l) = 0x1a48 + 8 * (l + 1) by omega, show AUTH0_LO = 64 + 41 from rfl] using h0⟩
theorem route_params_ok (f : Fin 4) (j : Nat) (hj : j < 36) :
    let m := (routeMods f).getD j 1
    let b := (routeBits f).getD j 0
    let k := (routeDigitIndices f).getD j 0
    1 ≤ m ∧ m < 2048 ∧ b ≤ 55 ∧ k < 36 ∧ GoodArg m (56 - b) k := by
  revert j
  fin_cases f <;> decide +kernel
theorem routeTab_ok (f : Fin 4) (j : Nat) (hj : j < 36) :
    BitVec.ofNat 64 (routeTab.getD (37 * f.val + j) 0) =
      (((arg20 ((routeMods f).getD j 1) (56 - (routeBits f).getD j 0)
        (8 * (143 + (routeDigitIndices f).getD j 0))).zeroExtend 32 <<< 12).signExtend 64) := by
  revert j
  fin_cases f <;> decide +kernel
theorem routeTab_nz (f : Fin 4) (j : Nat) (hj : j < 36) :
    routeTab.getD (37 * f.val + j) 0 ≠ 0 ∧ routeTab.getD (37 * f.val + j) 0 < 2 ^ 64 := by
  revert j
  fin_cases f <;> decide +kernel
theorem routeTab_end (f : Fin 4) : routeTab.getD (37 * f.val + 36) 0 = 0 := by
  fin_cases f <;> decide
theorem callUnpack_run {im : Image} {base : Word}
    (hlp : HelpersAt im base)
    (cur j m wh k : Nat) (hgood : GoodArg m wh k) (hcur : cur < 262144)
    (hc : CodeAt im (base + BitVec.ofNat 64 (4 * cur)) [callAt cur IDX_UNPACK])
    (hj : j < 36) (hm1 : 1 ≤ m) (hm2 : m < 2048) (hwh1 : 1 ≤ wh) (hwh2 : wh ≤ 56) (hk : k < 36)
    (P N : Nat) (hPW : P + (64 + wh) ≤ 22024)
    (nd : Node) (hnd : InMerkle nd)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * cur))
    (hx10 : s.getReg .x10 = (((arg20 m wh (8 * (143 + k))).zeroExtend 32 <<< 12).signExtend 64))
    (hbuf : BitBuf s P N) (hnode : NodeAt s (BitVec.ofNat 64 (mnodeA j)) nd)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 (mnodeA j))
    (hx14 : s.getReg .x14 = 0x1a20#64)
    (hsp : SFit.stack s 80) :
    ∃ t steps cyc, steps ≤ 694 ∧ cyc ≤ 700 ∧ Steps im s steps cyc t ∧
      t.pc = base + BitVec.ofNat 64 (4 * (cur + 1)) ∧
      RegsPreserved [.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x15,.x16,.x17,.x28,.x29,.x31] s t ∧
      t.getReg .x13 = BitVec.ofNat 64 (mnodeA (j + 1)) ∧
      t.getReg .x14 = 0x1a20#64 ∧
      t.getMem (BitVec.ofNat 64 (0x1a20 + 8 * (143 + k))) =
        BitVec.ofNat 64 (nd.toNat / m / 2 ^ (64 + wh)) ∧
      MemEqOutside [(80, 80 + S_BYTES), (0x1a20 + 8 * (143 + k), 0x1a20 + 8 * (143 + k) + 8), stk s 80] s t ∧
      BitBuf t (P + (64 + wh)) (N + (nd.toNat / m % 2 ^ (64 + wh)) * 2 ^ P) := by
  have s1 := step_callAt hcur (by decide) hc s hpc
  let u2 := (s.setReg .x31 (base + BitVec.ofNat 64 (4 * (cur + 1)))).setPC
      (base + BitVec.ofNat 64 (4 * IDX_UNPACK))
  have hu2_10 : u2.getReg .x10 = (((arg20 m wh (8 * (143 + k))).zeroExtend 32 <<< 12).signExtend 64) := by
    simp only [u2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide : (Reg.x31) ≠ .x10)]
    exact hx10
  obtain ⟨u4,s2,hu4_pc,hu4_12,hu4_5,hu4_11,regs,mem⟩ :=
    unpack_run hlp.unpack u2 rfl m wh k hu2_10 hgood
  have hmem_u4 : ∀ a, u4.getMem a = s.getMem a := fun a => mem a
  have hreg_u4 : RegsPreserved [.x5,.x6,.x11,.x12,.x31] s u4 := by
    intro r hr
    have hr31 : r ≠ .x31 := fun h => hr (by simp [h])
    rw [regs r (by simp at hr ⊢; tauto)]
    simp only [u2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr31.symm]
  have hu4_31 : u4.getReg .x31 = base + BitVec.ofNat 64 (4 * (cur + 1)) := by
    rw [regs .x31 (by decide)]; rfl
  have hu4_sp : SFit.stack u4 80 := by
    unfold SFit.stack at hsp ⊢; rw [hreg_u4 .x2 (by decide)]; exact hsp
  have hstk_u4 : stk u4 80 = stk s 80 := by unfold stk; rw [hreg_u4 .x2 (by decide)]
  obtain ⟨t, st_pp, cyc_pp, hst_pp_le, hcyc_pp_le, hst_pp, htpc, hreg_pp, ht13, htdig, hmem_pp, hbuf_pp⟩ :=
    pack_path_run hlp.packPath hlp.packPathJmp hlp.div128 hlp.emit64 hlp.emitJump hlp.emitVarHi hlp.emitVarLo hlp.emitRet u4 hu4_pc
      P N (hbuf.of_frame (rs := []) (hreg_u4 .x15 (by decide)) (hreg_u4 .x16 (by decide)) (hreg_u4 .x17 (by decide))
        (fun a _ => hmem_u4 a) (fun _ h => by cases h))
      j m wh k hj hm1 hm2 hwh1 hwh2 hk hPW nd hnd
      (hnode.of_memEqOutside (ranges := []) (fun a _ => hmem_u4 a)
        (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h))
      hu4_12 hu4_5 hu4_11 (by rw [hreg_u4 .x13 (by decide), hx13]) (by rw [hreg_u4 .x14 (by decide), hx14]) hu4_sp
  rw [hstk_u4] at hmem_pp
  have htpc' : t.pc = base + BitVec.ofNat 64 (4 * (cur + 1)) := by
    rw [htpc, hu4_31]
    exact bv_ret_base_align hc (by omega) (cur + 1) (by omega)
  refine ⟨t, 10 + st_pp, 10 + cyc_pp, by omega, by omega,
    (s1.trans s2).trans hst_pp,
    htpc', hreg_u4.trans hreg_pp (by decide) (by decide), ht13,
    by rw [hreg_pp .x14 (by decide), hreg_u4 .x14 (by decide), hx14],
    htdig, fun a ha => (hmem_pp a ha).trans (hmem_u4 a), hbuf_pp⟩
def streamPrefix (pos : HTPos) (nds : List Node) (n : Nat) : Nat :=
  ((List.range n).map fun j =>
    (nds.getD j 0).toNat / slotMod pos j % 2 ^ slotWidth pos j * 2 ^ slotOff pos j).sum
theorem slotOff_succ (pos : HTPos) (n : Nat) (hn : n < N_MERKLE) :
    slotOff pos (n + 1) = slotOff pos n + slotWidth pos n := by
  unfold slotOff slotWidth
  have hlen : (slotBits pos).length = N_MERKLE := (stream_route pos).1
  rw [List.take_succ_eq_append_getElem (by omega), List.map_append, List.sum_append,
    List.map_singleton, List.sum_singleton]
  congr 2
  rw [List.getD_eq_getElem _ _ (by omega)]
theorem streamPrefix_succ (pos : HTPos) (nds : List Node) (n : Nat) :
    streamPrefix pos nds (n + 1) =
      streamPrefix pos nds n +
        (nds.getD n 0).toNat / slotMod pos n % 2 ^ slotWidth pos n * 2 ^ slotOff pos n := by
  unfold streamPrefix
  rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
theorem streamPrefix_lt (pos : HTPos) (nds : List Node) (n : Nat) (hn : n ≤ N_MERKLE) :
    streamPrefix pos nds n < 2 ^ slotOff pos n := by
  induction n with
  | zero => simp [streamPrefix, slotOff]
  | succ n ih =>
    rw [streamPrefix_succ, slotOff_succ pos n (by omega)]
    exact append_lt (ih (by omega)) (Nat.mod_lt _ (by positivity))
theorem streamPrefix_36 (pos : HTPos) (nds : List Node) :
    streamPrefix pos nds 36 = (streamOf pos nds).toNat := by
  unfold streamOf
  rw [BitVec.toNat_ofNat]
  have hlt := streamPrefix_lt pos nds 36 le_rfl
  rw [(stream_route pos).2] at hlt
  exact (Nat.mod_eq_of_lt hlt).symm
private theorem nat_append_pow_eq (a b c e1 e2 : Nat) :
    a + b * 2 ^ e1 + c * 2 ^ (e1 + e2) = a + (b + c * 2 ^ e2) * 2 ^ e1 := by
  rw [pow_add, Nat.add_mul, Nat.add_assoc]
  congr 1; rw [Nat.mul_comm (2 ^ e1) (2 ^ e2), ← Nat.mul_assoc]
shrincs_block symSeg3Head := symRun {} seg3_head 0x1000#64 6
private theorem indepSeg3Head : allPcIndep seg3_head = true := rfl
private theorem presSeg3Head : regFilePreserved [.x10, .x30] symSeg3Head.res.st.regs = true := rfl
theorem decode_seg3_back : decodeInstruction 0xff1ff06f#32 =
    some (.base (.JAL .x0 (BitVec.ofNat 21 (2 ^ 21 - 16)))) := rfl
theorem seg3_head_run {im : Image} {base : Word}
    (hc : CodeAt im (base + BitVec.ofNat 64 (4 * 718)) seg3_head)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 718)) (i : Nat) (hi : i < 148)
    (hx30 : s.getReg .x30 = BitVec.ofNat 64 (0xfd6000 + 8 * i)) (hr : RouteTabAt s) :
    ∃ u, Steps im s 3 3 u ∧
      u.pc = (if routeTab.getD i 0 = 0 then base + BitVec.ofNat 64 (4 * 723)
        else base + BitVec.ofNat 64 (4 * 721)) ∧
      u.getReg .x10 = BitVec.ofNat 64 (routeTab.getD i 0) ∧
      u.getReg .x30 = BitVec.ofNat 64 (0xfd6000 + 8 * (i + 1)) ∧
      RegsPreserved [.x10, .x30] s u ∧ (∀ a, u.getMem a = s.getMem a) := by
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  have hobl : symSeg3Head.res.obligs s := by
    simp only [Result.obligs, symSeg3Head.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx30,
      BitVec.add_zero]
    apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
  have hst := symRun_reloc symSeg3Head indepSeg3Head hc s hpc hobl
  set u := symSeg3Head.res.st.toState s
    (symSeg3Head.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 718)) - 0x1000#64)) with hu
  have hreg : RegsPreserved [.x10, .x30] s u := SymState.regsPreserved presSeg3Head s _
  have hmem : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have hval := hr i (by omega)
  have h10 : u.getReg .x10 = BitVec.ofNat 64 (routeTab.getD i 0) := by
    simp only [hu, SymState.toState_getReg, symSeg3Head.res, RegFile.get, E.eval, BinOp.eval,
      UnOp.eval, LoadKind.fromWord, memEval, hx30, BitVec.add_zero]
    exact hval
  have h30 : u.getReg .x30 = BitVec.ofNat 64 (0xfd6000 + 8 * (i + 1)) := by
    simp only [hu, SymState.toState_getReg, symSeg3Head.res, RegFile.get, E.eval, BinOp.eval, hx30]
    rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
    congr 1
  refine ⟨u, Steps.of_eq hst (by simp [symSeg3Head.res]) (by simp [symSeg3Head.res]), ?_, h10, h30,
    hreg, hmem⟩
  have hlt : routeTab.getD i 0 < 2 ^ 64 := by
    have : ∀ i < 148, routeTab.getD i 0 < 2 ^ 64 := by decide +kernel
    exact this i hi
  by_cases hz : routeTab.getD i 0 = 0
  · rw [if_pos hz]
    simp only [hu, SymState.toState_pc, symSeg3Head.res, E.eval, CmpOp.eval, hx30, BitVec.add_zero,
      memEval, hval, hz, show (BitVec.ofNat 64 0 == 0#64) = true from rfl, ↓reduceIte]
    exact bv_reloc_off base (BitVec.ofNat 64 (4 * 718)) _ _ (by decide)
  · rw [if_neg hz]
    have hne : (BitVec.ofNat 64 (routeTab.getD i 0) == 0#64) = false := by
      rw [beq_eq_false_iff_ne]
      intro h
      apply hz
      have := congrArg BitVec.toNat h
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this
    simp only [hu, SymState.toState_pc, symSeg3Head.res, E.eval, CmpOp.eval, hx30, BitVec.add_zero,
      memEval, hval, hne, Bool.false_eq_true, ↓reduceIte]
    exact bv_reloc_off base (BitVec.ofNat 64 (4 * 718)) _ _ (by decide)
theorem slotLoop_run {im : Image} {base : Word}
    (hlp : HelpersAt im base)
    (hcL : CodeAt im (base + BitVec.ofNat 64 (4 * 718)) seg3_loop)
    (f : Fin 4) (j : Nat) (hj : j < 36)
    (P N : Nat) (nd : Node) (hnd : InMerkle nd)
    (hPW : P + (64 + (56 - (routeBits f).getD j 0)) ≤ 22024)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 718))
    (hx30 : s.getReg .x30 = BitVec.ofNat 64 (0xfd6000 + 8 * (37 * f.val + j))) (hr : RouteTabAt s)
    (hbuf : BitBuf s P N) (hnode : NodeAt s (BitVec.ofNat 64 (mnodeA j)) nd)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 (mnodeA j))
    (hx14 : s.getReg .x14 = 0x1a20#64)
    (hsp : SFit.stack s 80) :
    let m := (routeMods f).getD j 1
    let wh := 56 - (routeBits f).getD j 0
    let k := (routeDigitIndices f).getD j 0
    ∃ t steps cyc, steps ≤ 698 ∧ cyc ≤ 704 ∧ Steps im s steps cyc t ∧
      t.pc = base + BitVec.ofNat 64 (4 * 718) ∧
      RegsPreserved leafClob s t ∧
      t.getReg .x30 = BitVec.ofNat 64 (0xfd6000 + 8 * (37 * f.val + (j + 1))) ∧
      t.getReg .x13 = BitVec.ofNat 64 (mnodeA (j + 1)) ∧
      t.getReg .x14 = 0x1a20#64 ∧
      t.getMem (BitVec.ofNat 64 (0x1a20 + 8 * (143 + k))) =
        BitVec.ofNat 64 (nd.toNat / m / 2 ^ (64 + wh)) ∧
      MemEqOutside [(80, 80 + S_BYTES), (0x1a20 + 8 * (143 + k), 0x1a20 + 8 * (143 + k) + 8), stk s 80] s t ∧
      BitBuf t (P + (64 + wh)) (N + (nd.toNat / m % 2 ^ (64 + wh)) * 2 ^ P) := by
  intro m wh k
  obtain ⟨hm1, hm2, hb55, hk36, hgood⟩ := route_params_ok f j hj
  have hf4 := f.isLt
  obtain ⟨hcH, hcR⟩ := CodeAt.split (a := seg3_head) (b := [callAt 721 IDX_UNPACK, 0xff1ff06f#32])
    hcL (len := 3) rfl
  obtain ⟨hcC, hcB⟩ := CodeAt.split (a := [callAt 721 IDX_UNPACK]) (b := [0xff1ff06f#32]) hcR (len := 1) rfl
  change CodeAt im (base + BitVec.ofNat 64 (4 * 721)) [callAt 721 IDX_UNPACK] at hcC
  change CodeAt im (base + BitVec.ofNat 64 (4 * 722)) [0xff1ff06f#32] at hcB
  obtain ⟨u, su, upc, u10, u30, ureg, umem⟩ :=
    seg3_head_run hcH s hpc (37 * f.val + j) (by omega) hx30 hr
  obtain ⟨hnz, _⟩ := routeTab_nz f j hj
  rw [if_neg hnz] at upc
  have hu10 := u10.trans (routeTab_ok f j hj)
  obtain ⟨v, st, cy, hst, hcy, sv, vpc, vreg, v13, v14, vdig, vmem, vbuf⟩ :=
    callUnpack_run hlp 721 j m wh k hgood (by decide) hcC hj hm1 hm2 (by omega) (by omega)
      hk36 P N hPW nd hnd u upc hu10
      (hbuf.of_frame (rs := []) (ureg .x15 (by decide)) (ureg .x16 (by decide)) (ureg .x17 (by decide))
        (fun a _ => umem a) (fun _ h => by cases h))
      (hnode.of_memEqOutside (ranges := []) (fun a _ => umem a)
        (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h))
      (by rw [ureg .x13 (by decide), hx13]) (by rw [ureg .x14 (by decide), hx14])
      (by unfold SFit.stack at hsp ⊢; rw [ureg .x2 (by decide)]; exact hsp)
  have hstk_u : stk u 80 = stk s 80 := by unfold stk; rw [ureg .x2 (by decide)]
  rw [hstk_u] at vmem
  have hfB : fetch im v = some (.base (.JAL .x0 (BitVec.ofNat 21 (2 ^ 21 - 16)))) := by
    rw [hcB.fetch v vpc, decode_seg3_back]
  have sb := Steps.of_j hfB
  have hback : v.pc + signExtend21 (BitVec.ofNat 21 (2 ^ 21 - 16)) = base + BitVec.ofNat 64 (4 * 718) := by
    rw [vpc, signExtend21_ofNat_sub (by decide) (by decide)]
    bv_omega
  rw [hback] at sb
  refine ⟨_, 3 + st + 1, 3 + cy + 1, by omega, by omega, (su.trans sv).trans sb, rfl,
    (RegsPreserved.trans (c := leafClob) ureg vreg (by decide) (by decide)).trans
      (setPC_regsPreserved leafClob v _) (fun _ h => h) (fun _ h => h),
    ?_, v13, v14, vdig, fun a ha => (vmem a ha).trans (umem a),
    vbuf.setPC _⟩
  change v.getReg .x30 = _
  rw [vreg .x30 (by decide), u30]
  congr 2
theorem slotLoop_exit {im : Image} {base : Word}
    (hcL : CodeAt im (base + BitVec.ofNat 64 (4 * 718)) seg3_loop) (f : Fin 4)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 718))
    (hx30 : s.getReg .x30 = BitVec.ofNat 64 (0xfd6000 + 8 * (37 * f.val + 36))) (hr : RouteTabAt s) :
    ∃ u, Steps im s 3 3 u ∧ u.pc = base + BitVec.ofNat 64 (4 * 723) ∧
      RegsPreserved [.x10, .x30] s u ∧ (∀ a, u.getMem a = s.getMem a) := by
  have hf4 := f.isLt
  obtain ⟨u, su, upc, _, _, ureg, umem⟩ :=
    seg3_head_run (CodeAt.append_left (b := [callAt 721 IDX_UNPACK, 0xff1ff06f#32]) hcL) s hpc (37 * f.val + 36) (by omega) hx30 hr
  rw [if_pos (routeTab_end f)] at upc
  exact ⟨u, su, upc, ureg, umem⟩
theorem routeSlots_run {im : Image} {base : Word}
    (hlp : HelpersAt im base)
    (pos : HTPos) (nds : List Node) (hnds : ∀ x ∈ nds, InMerkle x)
    (f : Fin 4) (hf : f.val = pos.flags)
    (hmods : slotMods pos = routeMods f) (hbits_eq : slotBits pos = routeBits f)
    (N0 : Nat) (_hN0 : N0 < 2 ^ OFF_STREAM) :
    ∀ (n : Nat) (_hn : n ≤ 36) (s : MachineState),
      CodeAt im (base + BitVec.ofNat 64 (4 * 718)) seg3_loop →
      s.pc = base + BitVec.ofNat 64 (4 * 718) →
      s.getReg .x30 = BitVec.ofNat 64 (0xfd6000 + 8 * (37 * f.val)) →
      RouteTabAt s →
      s.getReg .x13 = BitVec.ofNat 64 (mnodeA 0) →
      s.getReg .x14 = 0x1a20#64 →
      BitBuf s OFF_STREAM N0 →
      (∀ j < 36, NodeAt s (BitVec.ofNat 64 (mnodeA j)) (nds.getD j 0)) →
      SFit.stack s 80 →
      ∃ t steps cyc, steps ≤ 698 * n ∧ cyc ≤ 704 * n ∧ Steps im s steps cyc t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 718) ∧
        RegsPreserved leafClob s t ∧
        t.getReg .x30 = BitVec.ofNat 64 (0xfd6000 + 8 * (37 * f.val + n)) ∧
        RouteTabAt t ∧
        t.getReg .x13 = BitVec.ofNat 64 (mnodeA n) ∧
        t.getReg .x14 = 0x1a20#64 ∧
        MemEqOutside [(80, 80 + S_BYTES), (0x1e98, 0x1fb8), stk s 80] s t ∧
        BitBuf t (OFF_STREAM + slotOff pos n) (N0 + streamPrefix pos nds n * 2 ^ OFF_STREAM) ∧
        (∀ j < n, t.getMem (BitVec.ofNat 64 (0x1a20 + 8 * (143 + slotIndex pos j))) =
          BitVec.ofNat 64 ((nds.getD j 0).toNat / (slotMods pos).getD j 1 /
            2 ^ (120 - (slotBits pos).getD j 0))) := by
  have hwc := wire_consts
  intro n
  induction n with
  | zero =>
    intro _ s _ hpc hx30 hr hx13 hx14 hbuf _ _
    exact ⟨s, 0, 0, by omega, by omega, Steps.refl s, hpc, RegsPreserved.refl _ _,
      by simpa using hx30, hr, hx13, hx14, MemEqOutside.refl _ _,
      by simpa [slotOff, streamPrefix] using hbuf, fun _ h => by omega⟩
  | succ n ih =>
    intro hn s hcL hpc hx30 hr hx13 hx14 hbuf hnodes hsp
    have hsp_lo : 0xf9ff10 ≤ (s.getReg .x2).toNat := by have := hsp.2.1; omega
    have hsp_hi : (s.getReg .x2).toNat ≤ 0xfa0000 := hsp.2.2
    obtain ⟨u, st1, cyc1, hst1_le, hcyc1_le, hst1, hupc, hreg1, hu30, hur, hu13, hu14, hmem1, hbuf1, hdigs1⟩ :=
      ih (by omega) s hcL hpc hx30 hr hx13 hx14 hbuf hnodes hsp
    obtain ⟨hm1, hm2, hb55, hk36, hgood⟩ := route_params_ok f n (by omega)
    set m := (routeMods f).getD n 1
    set b := (routeBits f).getD n 0
    set k := (routeDigitIndices f).getD n 0
    have hm_eq : m = slotMod pos n := by unfold slotMod; rw [hmods]
    have hb_eq : b = (slotBits pos).getD n 0 := by rw [hbits_eq]
    have hk_eq : k = slotIndex pos n := by dsimp only [k]; unfold slotIndex routeDigitIndices; rw [← hf]
    have hwh_eq : 64 + (56 - b) = slotWidth pos n := by unfold slotWidth; rw [← hb_eq]; omega
    have hnd_in : InMerkle (nds.getD n 0) := by
      by_cases hlt : n < nds.length
      · rw [List.getD_eq_getElem _ _ hlt]; exact hnds _ (List.getElem_mem hlt)
      · rw [List.getD_eq_default _ _ (by omega)]; unfold InMerkle MERKLE_RADIX; decide
    have hnode_u : NodeAt u (BitVec.ofNat 64 (mnodeA n)) (nds.getD n 0) :=
      (hnodes n (by omega)).of_memEqOutside hmem1
        (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl
          · right; rw [bv_ofNat_toNat_of_lt (by unfold mnodeA; omega)]; unfold mnodeA; omega
          · right; rw [bv_ofNat_toNat_of_lt (by unfold mnodeA; omega)]; unfold mnodeA; omega
          · left; simp only [stk]; rw [bv_ofNat_toNat_of_lt (by unfold mnodeA; omega)]; unfold mnodeA; omega)
        (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          have ha : (BitVec.ofNat 64 (mnodeA n) + 8#64).toNat = mnodeA n + 8 := by
            rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]; exact bv_ofNat_toNat_of_lt (by unfold mnodeA; omega)
          rcases hr with rfl | rfl | rfl
          · right; rw [ha]; unfold mnodeA; omega
          · right; rw [ha]; unfold mnodeA; omega
          · left; simp only [stk]; rw [ha]; unfold mnodeA; omega)
        (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          have ha : (BitVec.ofNat 64 (mnodeA n) + 16#64).toNat = mnodeA n + 16 := by
            rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add]; exact bv_ofNat_toNat_of_lt (by unfold mnodeA; omega)
          rcases hr with rfl | rfl | rfl
          · right; rw [ha]; unfold mnodeA; omega
          · right; rw [ha]; unfold mnodeA; omega
          · left; simp only [stk]; rw [ha]; unfold mnodeA; omega)
    have hPW : OFF_STREAM + slotOff pos n + (64 + (56 - b)) ≤ 22024 := by
      rw [hwh_eq, Nat.add_assoc, ← slotOff_succ pos n (by omega)]
      have hle : slotOff pos (n + 1) ≤ slotOff pos N_MERKLE := by
        unfold slotOff
        have h1 : (slotBits pos).take N_MERKLE =
            (slotBits pos).take (n + 1) ++ ((slotBits pos).drop (n + 1)).take (N_MERKLE - (n + 1)) := by
          have := List.take_add (l := slotBits pos) (i := n + 1) (j := N_MERKLE - (n + 1))
          rw [show n + 1 + (N_MERKLE - (n + 1)) = N_MERKLE by omega] at this; exact this
        rw [h1, List.map_append, List.sum_append]; omega
      rw [(stream_route pos).2] at hle
      omega
    have hsp_u : SFit.stack u 80 := by unfold SFit.stack at hsp ⊢; rw [hreg1 .x2 (by decide)]; exact hsp
    have hstk_u : stk u 80 = stk s 80 := by unfold stk; rw [hreg1 .x2 (by decide)]
    obtain ⟨t, st2, cyc2, hst2_le, hcyc2_le, hst2, htpc, hreg2, ht30, ht13, ht14, htdig, hmem2, hbuf2⟩ :=
      slotLoop_run hlp hcL f n (by omega) (OFF_STREAM + slotOff pos n)
        (N0 + streamPrefix pos nds n * 2 ^ OFF_STREAM) (nds.getD n 0) hnd_in hPW
        u hupc hu30 hur hbuf1 hnode_u hu13 hu14 hsp_u
    rw [hstk_u] at hmem2
    dsimp only [m, b, k] at hm_eq hb_eq hk_eq hwh_eq
    rw [hm_eq, hk_eq] at htdig
    rw [hwh_eq, hm_eq] at hbuf2
    have hP_eq : OFF_STREAM + slotOff pos n + slotWidth pos n = OFF_STREAM + slotOff pos (n + 1) := by
      rw [Nat.add_assoc, slotOff_succ pos n (by omega)]
    have hN_eq : N0 + streamPrefix pos nds n * 2 ^ OFF_STREAM +
        (nds.getD n 0).toNat / slotMod pos n % 2 ^ slotWidth pos n * 2 ^ (OFF_STREAM + slotOff pos n) =
        N0 + streamPrefix pos nds (n + 1) * 2 ^ OFF_STREAM := by
      rw [streamPrefix_succ]
      exact nat_append_pow_eq N0 (streamPrefix pos nds n)
        ((nds.getD n 0).toNat / slotMod pos n % 2 ^ slotWidth pos n) OFF_STREAM (slotOff pos n)
    rw [hP_eq, hN_eq] at hbuf2
    have hmem2' : MemEqOutside [(80, 80 + S_BYTES), (0x1e98, 0x1fb8), stk s 80] u t :=
      hmem2.mono (fun a ha r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact ha _ (by simp)
        · have h0 := ha (0x1e98, 0x1fb8) (by simp); omega
        · exact ha _ (by simp))
    have htr : RouteTabAt t := hur.frame hmem2' (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · omega
      · omega
      · simp only [stk]; omega)
    refine ⟨t, st1 + st2, cyc1 + cyc2, by omega, by omega, hst1.trans hst2, htpc,
      hreg1.trans hreg2 (fun _ h => h) (fun _ h => h), ht30, htr, ht13, ht14,
      hmem1.trans hmem2', hbuf2, ?_⟩
    intro j hj
    by_cases hjeq : j = n
    · subst hjeq
      have hw' : 64 + (56 - (routeBits f).getD j 0) = 120 - (slotBits pos).getD j 0 := by
        dsimp only [b] at hb55; omega
      simpa only [slotMod, hw'] using htdig
    · have hjlt : j < n := by omega
      have hne_idx : slotIndex pos j ≠ slotIndex pos n := by
        intro heq
        have hspec := (slot_order_spec pos.flags (slot_mod_spec pos).1).1
        have h1 := (hspec j (by omega)).2
        have h2 := (hspec n (by omega)).2
        unfold slotIndex at heq
        rw [heq] at h1; omega
      have hidx36 : slotIndex pos j < 36 := ((slot_order_spec pos.flags (slot_mod_spec pos).1).1 j (by omega)).1
      have hja : (BitVec.ofNat 64 (0x1a20 + 8 * (143 + slotIndex pos j))).toNat =
          0x1a20 + 8 * (143 + slotIndex pos j) := bv_ofNat_toNat_of_lt (by omega)
      change t.getMem (BitVec.ofNat 64 (0x1a20 + 8 * (143 + slotIndex pos j))) = _
      rw [hmem2 _ (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · right; rw [hja]; omega
        · rw [hk_eq, hja]; omega
        · left; simp only [stk]; rw [hja]; omega)]
      exact hdigs1 j hjlt
shrincs_block symSeg3DispPre := symRun {} seg3_disp_pre 0x1000#64 16
shrincs_block symSeg3Setup := symRun {} seg3_setup 0x1000#64 6
private theorem indepSeg3DispPre : allPcIndep seg3_disp_pre = true := rfl
private theorem indepSeg3Setup : allPcIndep seg3_setup = true := rfl
private theorem presSeg3DispPre : regFilePreserved [.x5, .x6, .x7] symSeg3DispPre.res.st.regs = true := rfl
private theorem presSeg3Setup : regFilePreserved [.x5, .x30] symSeg3Setup.res.st.regs = true := rfl
theorem stage3_disp_run {im : Image} {base : Word}
    (hcPre : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_SEG3)) seg3_disp_pre)
    (hcJmp : CodeAt im (base + BitVec.ofNat 64 (4 * 1409)) [jumpAt 1409 IDX_SEG3B])
    (hcSet : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_SEG3B)) seg3_setup)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * IDX_SEG3))
    (gd : GoodDigest) (hdig : PackLeaves s gd) :
    ∃ t, Steps im s 14 17 t ∧
      t.pc = base + BitVec.ofNat 64 (4 * 718) ∧
      t.getReg .x30 = BitVec.ofNat 64 (0xfd6000 + 8 * (37 * gd.pos.flags)) ∧
      RegsPreserved [.x5, .x6, .x7, .x30] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hobl0 : symSeg3DispPre.res.obligs s := by
    simp [Result.obligs, symSeg3DispPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
  have hst0 := symRun_reloc symSeg3DispPre indepSeg3DispPre hcPre s hpc hobl0
  set u := symSeg3DispPre.res.st.toState s
    (symSeg3DispPre.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * IDX_SEG3)) - 0x1000#64)) with hu
  have hreg0 : RegsPreserved [.x5, .x6, .x7] s u := SymState.regsPreserved presSeg3DispPre s _
  have hmem0 : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * 1409) := by
    simp only [hu, SymState.toState_pc, symSeg3DispPre.res, E.eval]
    exact bv_reloc_off base (BitVec.ofNat 64 (4 * IDX_SEG3)) _ _ (by decide)
  have hlf1 : s.getMem 0x10f0#64 = BitVec.ofNat 64 gd.pos.lf1.val := by
    simpa [ADDR_POS, HTPos.leafAt] using hdig.leaf 1 (by decide)
  have hlf3 : s.getMem 0x1100#64 = BitVec.ofNat 64 gd.pos.lf3.val := by
    simpa [ADDR_POS, HTPos.leafAt] using hdig.leaf 3 (by decide)
  have hsh1 : ((if (BitVec.ofNat 64 gd.pos.lf1.val).ult 960#64 then (1 : Word) else 0) ^^^ 1#64) =
      BitVec.ofNat 64 (shallow 1 gd.pos.lf1.val) := by
    have hlt : gd.pos.lf1.val < 992 := gd.pos.lf1.isLt
    have hdef : shallow 1 gd.pos.lf1.val = if 960 ≤ gd.pos.lf1.val then 1 else 0 := rfl
    rw [hdef, BitVec.ult, bv_ofNat_toNat_of_lt (by omega : gd.pos.lf1.val < 2 ^ 64),
      show (960#64 : Word).toNat = 960 from rfl]
    by_cases h : 960 ≤ gd.pos.lf1.val
    · rw [if_pos h, decide_eq_false (by omega)]; rfl
    · rw [if_neg h, decide_eq_true (by omega)]; rfl
  have hsh3 : ((if (BitVec.ofNat 64 gd.pos.lf3.val).ult 312#64 then (1 : Word) else 0) ^^^ 1#64) =
      BitVec.ofNat 64 (shallow 3 gd.pos.lf3.val) := by
    have hlt : gd.pos.lf3.val < 412 := gd.pos.lf3.isLt
    have hdef : shallow 3 gd.pos.lf3.val = if 312 ≤ gd.pos.lf3.val then 1 else 0 := rfl
    rw [hdef, BitVec.ult, bv_ofNat_toNat_of_lt (by omega : gd.pos.lf3.val < 2 ^ 64),
      show (312#64 : Word).toNat = 312 from rfl]
    by_cases h : 312 ≤ gd.pos.lf3.val
    · rw [if_pos h, decide_eq_false (by omega)]; rfl
    · rw [if_neg h, decide_eq_true (by omega)]; rfl
  have hu6 : u.getReg .x6 = BitVec.ofNat 64 gd.pos.flags := by
    simp only [hu, SymState.toState_getReg, symSeg3DispPre.res, RegFile.get, E.eval, BinOp.eval,
      UnOp.eval, LoadKind.fromWord, show (0x1000#64 + 0xf0#64 : Word) = 0x10f0#64 from rfl,
      show (0x1000#64 + 0x100#64 : Word) = 0x1100#64 from rfl, hlf1, hlf3, hsh1, hsh3,
      show (1#64 : Word).toNat % 64 = 1 from rfl]
    unfold HTPos.flags
    have h1 : shallow 1 gd.pos.lf1.val < 2 := by unfold shallow; split <;> decide
    have h3 : shallow 3 gd.pos.lf3.val < 2 := by unfold shallow; split <;> decide
    rw [bv_or_shift_eq_add h1 (by decide) (by omega : shallow 3 gd.pos.lf3.val * 2 ^ 1 < 2 ^ 64)]
    congr 1; omega
  have hfl : gd.pos.flags < 4 := (slot_mod_spec gd.pos).1
  have hst0j := step_jumpAt (cur := 1409) (tgt := IDX_SEG3B) (by decide) (by decide) hcJmp u hupc
  set uj := u.setPC (base + BitVec.ofNat 64 (4 * IDX_SEG3B)) with huj
  have hst1 := symRun_reloc symSeg3Setup indepSeg3Setup hcSet uj rfl
    (by simp [Result.obligs, symSeg3Setup.res, Oblig.all])
  set v := symSeg3Setup.res.st.toState uj
    (symSeg3Setup.res.pc.eval uj + ((base + BitVec.ofNat 64 (4 * IDX_SEG3B)) - 0x1000#64)) with hv
  have hreg1 : RegsPreserved [.x5, .x30] u v :=
    (setPC_regsPreserved _ u _).trans (SymState.regsPreserved presSeg3Setup uj _) (fun _ h => h) (fun _ h => h)
  have hmem1 : ∀ a, v.getMem a = u.getMem a := fun a =>
    (SymState.memEq_of_nil rfl uj _ a).trans (by rw [huj, MachineState.getMem_setPC])
  have hvpc : v.pc = base + BitVec.ofNat 64 (4 * 718) := by
    simp only [hv, SymState.toState_pc, symSeg3Setup.res, E.eval]
    exact bv_reloc_off base (BitVec.ofNat 64 (4 * IDX_SEG3B)) _ _ (by decide)
  have hv30 : v.getReg .x30 = BitVec.ofNat 64 (0xfd6000 + 8 * (37 * gd.pos.flags)) := by
    simp only [hv, huj, SymState.toState_getReg, symSeg3Setup.res, RegFile.get, E.eval, BinOp.eval,
      MachineState.getReg_setPC, hu6]
    rcases (show gd.pos.flags = 0 ∨ gd.pos.flags = 1 ∨ gd.pos.flags = 2 ∨ gd.pos.flags = 3 by omega) with
      hf | hf | hf | hf <;> rw [hf] <;> decide
  refine ⟨v,
    Steps.of_eq ((hst0.trans hst0j).trans hst1) (by simp [symSeg3DispPre.res, symSeg3Setup.res])
      (by simp [symSeg3DispPre.res, symSeg3Setup.res]),
    hvpc, hv30, (RegsPreserved.trans (c := [.x5, .x6, .x7, .x30]) hreg0 hreg1 (by decide) (by decide)),
    fun a => (hmem1 a).trans (hmem0 a)⟩
theorem stage3_run {im : Image} {base : Word}
    (hc3A : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_SEG3)) seg3_disp)
    (hc3B : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_SEG3B)) seg3_body) (hlp : HelpersAt im base)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * IDX_SEG3))
    (p : ParsedSig) (nds : List Node) (gd : GoodDigest)
    (hnds : ∀ x ∈ nds, InMerkle x) (hpf : PackFields p gd nds)
    (hdig : PackLeaves s gd) (hroute : RouteTabAt s)
    (hnodes : ∀ j < 36, NodeAt s (BitVec.ofNat 64 (mnodeA j)) (nds.getD j 0))
    (hx13 : s.getReg .x13 = 0x30a0#64) (hx14 : s.getReg .x14 = 0x1a20#64)
    (N : Nat) (hbuf : BitBuf s OFF_STREAM N)
    (hbits : ∀ k < OFF_STREAM, N.testBit k = (encodeSig p).getLsbD k)
    (hsp : SFit.stack s 80) :
    ∃ t steps cyc N', steps ≤ 25200 ∧ cyc ≤ 25400 ∧ Steps im s steps cyc t ∧
      t.pc = base + BitVec.ofNat 64 (4 * IDX_SEG4) ∧
      RegsPreserved leafClob s t ∧
      t.getReg .x14 = 0x1a20#64 ∧
      MemEqOutside [(80, 80 + S_BYTES), (0x1e98, 0x1fb8), stk s 80] s t ∧
      BitBuf t OFF_SMALL N' ∧
      (∀ k < OFF_SMALL, N'.testBit k = (encodeSig p).getLsbD k) ∧
      (∀ k < 36, t.getMem (BitVec.ofNat 64 (0x1a20 + 8 * (143 + k))) =
        BitVec.ofNat 64 (if h : k < N_MERKLE then p.hi ⟨k, h⟩ else 0)) := by
  have hwc := wire_consts
  unfold seg3_disp at hc3A
  obtain ⟨hcPre, hcJmp0⟩ := CodeAt.split hc3A (len := 9) rfl
  unfold seg3_body at hc3B
  obtain ⟨hc3BPre, hcJmpE⟩ := CodeAt.split hc3B (len := 9) rfl
  obtain ⟨hcSet, hcL⟩ := CodeAt.split hc3BPre (len := 4) rfl
  obtain ⟨u, hst0, hupc, hu30, hreg0, hmem0⟩ := stage3_disp_run hcPre hcJmp0 hcSet s hpc gd hdig
  set f : Fin 4 := ⟨gd.pos.flags, (slot_mod_spec gd.pos).1⟩
  have hrl := route_layout gd.pos
  have hru : RouteTabAt u := hroute.keep fun a _ _ => hmem0 a
  obtain ⟨v, st1, cyc1, hst1_le, hcyc1_le, hst1, hvpc, hreg1, hv30, hvr, _, hv14, hmem1, hbuf1, hdigs1⟩ :=
    routeSlots_run hlp gd.pos nds hnds f rfl hrl.1 hrl.2 N hbuf.lt 36 le_rfl u
      hcL hupc hu30 hru (by rw [hreg0 .x13 (by decide), hx13]; rfl)
      (by rw [hreg0 .x14 (by decide), hx14])
      (hbuf.of_frame (rs := []) (hreg0 .x15 (by decide)) (hreg0 .x16 (by decide)) (hreg0 .x17 (by decide))
        (fun a _ => hmem0 a) (fun _ h => by cases h))
      (fun j hj => (hnodes j hj).of_memEqOutside (ranges := []) (fun a _ => hmem0 a)
        (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h))
      (by unfold SFit.stack at hsp ⊢; rw [hreg0 .x2 (by decide)]; exact hsp)
  have hstk_u3 : stk u 80 = stk s 80 := by unfold stk; rw [hreg0 .x2 (by decide)]
  rw [hstk_u3] at hmem1
  obtain ⟨w, hstE, hwpc, hregE, hmemE⟩ := slotLoop_exit hcL f v hvpc hv30 hvr
  have hbuf_eq : OFF_STREAM + slotOff gd.pos 36 = OFF_SMALL := by
    rw [(stream_route gd.pos).2]
  have hN_eq : N + streamPrefix gd.pos nds 36 * 2 ^ OFF_STREAM =
      N + p.stream.toNat * 2 ^ OFF_STREAM := by
    rw [streamPrefix_36, hpf.2]
  rw [hbuf_eq, hN_eq] at hbuf1
  have hbits_v : ∀ k < OFF_SMALL, (N + p.stream.toNat * 2 ^ OFF_STREAM).testBit k = (encodeSig p).getLsbD k := by
    intro k hk
    rw [testBit_append hbuf.lt]
    by_cases hk1 : k < OFF_STREAM
    · rw [if_pos hk1]; exact hbits k hk1
    · rw [if_neg hk1]
      unfold encodeSig
      rw [ofBits_getLsbD _ _ _ (by omega)]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg hk1, if_pos hk, BitVec.getLsbD]
  have hdigs_v : ∀ k < 36, w.getMem (BitVec.ofNat 64 (0x1a20 + 8 * (143 + k))) =
      BitVec.ofNat 64 (if h : k < N_MERKLE then p.hi ⟨k, h⟩ else 0) := by
    intro k hk
    rw [hmemE, dif_pos hk, hpf.1 ⟨k, hk⟩]
    unfold highOf
    have hsb := (slot_order_spec gd.pos.flags (slot_mod_spec gd.pos).1).2 k hk
    have hsi : slotIndex gd.pos (slotBack gd.pos k) = k := hsb.2
    have hd := hdigs1 (slotBack gd.pos k) hsb.1
    rwa [hsi] at hd
  have hstJ := step_jumpAt (cur := 723) (tgt := IDX_SEG4) (by decide) (by decide) hcJmpE w hwpc
  set wj := w.setPC (base + BitVec.ofNat 64 (4 * IDX_SEG4)) with hwj
  refine ⟨wj, 14 + st1 + 3 + 1, 17 + cyc1 + 3 + 1, N + p.stream.toNat * 2 ^ OFF_STREAM,
    by omega, by omega, ((hst0.trans hst1).trans hstE).trans hstJ, rfl,
    ((RegsPreserved.trans (c := leafClob) hreg0 hreg1 (by decide) (fun _ h => h)).trans
      hregE (fun _ h => h) (by decide)).trans (setPC_regsPreserved _ w _) (fun _ h => h) (fun _ h => h),
    by rw [hwj, MachineState.getReg_setPC, hregE .x14 (by decide), hv14],
    fun a ha => by rw [hwj, MachineState.getMem_setPC]; exact (hmemE a).trans ((hmem1 a ha).trans (hmem0 a)),
    (hbuf1.of_frame (rs := []) (hregE .x15 (by decide)) (hregE .x16 (by decide)) (hregE .x17 (by decide))
      (fun a _ => hmemE a) (fun _ h => by cases h)).setPC _,
    hbits_v, fun k hk => by rw [hwj, MachineState.getMem_setPC]; exact hdigs_v k hk⟩
def AllSmallDigsAt (s : MachineState) (p : ParsedSig) : Prop :=
  ∀ k < 179, s.getMem (BitVec.ofNat 64 (0x1a20 + 8 * k)) =
    BitVec.ofNat 64 ((smallDigits p).getD k 0)
theorem smallDigits_len (p : ParsedSig) : (smallDigits p).length = 179 := by
  simp [smallDigits, N_CHAINS, N_MERKLE]
theorem smallRad_pos : ∀ r ∈ smallRad, 0 < r := by decide
theorem smallRad_lt2048 : ∀ r ∈ smallRad, r < 2048 := by decide
theorem valid_drop {rs xs : List Nat} (h : FracCodec.valid rs xs = true) (st : Nat) :
    FracCodec.valid (rs.drop st) (xs.drop st) = true := by
  induction st generalizing rs xs with
  | zero => simpa using h
  | succ st ih =>
    cases rs with
    | nil => cases xs with
      | nil => rfl
      | cons _ _ => simp [FracCodec.valid] at h
    | cons r rs => cases xs with
      | nil => simp [FracCodec.valid] at h
      | cons x xs => exact ih (FracCodec.valid_cons.mp h).2
theorem valid_take {rs xs : List Nat} (h : FracCodec.valid rs xs = true) (m : Nat) :
    FracCodec.valid (rs.take m) (xs.take m) = true := by
  induction m generalizing rs xs with
  | zero => rfl
  | succ m ih =>
    cases rs with
    | nil => cases xs with
      | nil => rfl
      | cons _ _ => simp [FracCodec.valid] at h
    | cons r rs => cases xs with
      | nil => simp [FracCodec.valid] at h
      | cons x xs =>
        obtain ⟨hx, hv⟩ := FracCodec.valid_cons.mp h
        exact FracCodec.valid_cons.mpr ⟨hx, ih hv⟩
theorem smallRad_drop_prod_le (st : Nat) : (smallRad.drop st).prod ≤ smallRad.prod := by
  have h1 : smallRad = smallRad.take st ++ smallRad.drop st := (List.take_append_drop st smallRad).symm
  have hpos : 0 < (smallRad.take st).prod :=
    FracCodec.prod_pos (fun r hr => smallRad_pos r (List.mem_of_mem_take hr))
  calc (smallRad.drop st).prod
      = 1 * (smallRad.drop st).prod := (Nat.one_mul _).symm
    _ ≤ (smallRad.take st).prod * (smallRad.drop st).prod := Nat.mul_le_mul_right _ hpos
    _ = (smallRad.take st ++ smallRad.drop st).prod := List.prod_append.symm
    _ = smallRad.prod := by rw [← h1]
theorem smallDigits_valid {p : ParsedSig} (henc : Encodable p) :
    FracCodec.valid smallRad (smallDigits p) = true := by
  rw [FracCodec.valid_iff_getD]
  refine ⟨by rw [smallDigits_len, smallRad_length], fun k hk => ?_⟩
  rw [smallDigits_len] at hk
  by_cases h11 : k < 11
  · have hsd : (smallDigits p).getD k 0 =
        ([p.nonce 0, p.nonce 1, p.nonce 2, p.nonce 3, p.nonce 4, p.authTopRem / 2 ^ 80,
          p.auth0Rem 0 / 2 ^ AUTH0_LO, p.auth0Rem 1 / 2 ^ AUTH0_LO,
          p.auth0Rem 2 / 2 ^ AUTH0_LO, p.auth0Rem 3 / 2 ^ AUTH0_LO, p.guard.toNat / 2 ^ 121]).getD k 0 := by
      unfold smallDigits
      rw [List.append_assoc, List.getD_eq_getElem _ _ (by simp [N_CHAINS, N_MERKLE]; omega),
        List.getElem_append_left (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
    have hsr : smallRad.getD k 0 =
        ([mNonce 0, mNonce 1, mNonce 2, mNonce 3, mNonce 4, AUTH_TOP_HI,
          htAuth0HiRadix 0, htAuth0HiRadix 1, htAuth0HiRadix 2, htAuth0HiRadix 3, HI_1]).getD k 0 := by
      unfold smallRad
      rw [List.append_assoc, List.getD_eq_getElem _ _ (by simp [N_CHAINS, pathRad]; omega),
        List.getElem_append_left (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
    rw [hsd, hsr]
    interval_cases k
    · exact henc.2.1 0
    · exact henc.2.1 1
    · exact henc.2.1 2
    · exact henc.2.1 3
    · exact henc.2.1 4
    · exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact henc.2.2.1)
    · exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact henc.2.2.2.1 0)
    · exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact henc.2.2.2.1 1)
    · exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact henc.2.2.2.1 2)
    · exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact henc.2.2.2.1 3)
    · exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact henc.2.2.2.2.1)
  · by_cases h143 : k < 143
    · set i := k - 11
      have hi : i < N_CHAINS := by change k - 11 < 132; omega
      have hsd : (smallDigits p).getD k 0 = (p.chainLike (1 + i)).toNat / 2 ^ 121 := by
        unfold smallDigits
        rw [List.getD_eq_getElem _ _ (by simp [N_CHAINS, N_MERKLE]; omega),
          List.getElem_append_left (by simp [N_CHAINS]; omega),
          List.getElem_append_right (by simp; omega)]
        simp [i, hi]
      have hsr : smallRad.getD k 0 = HI_A := by
        unfold smallRad
        rw [List.getD_eq_getElem _ _ (by simp [N_CHAINS, pathRad]; omega),
          List.getElem_append_left (by simp [N_CHAINS]; omega),
          List.getElem_append_right (by simp; omega)]
        simp [List.getElem_replicate]
      rw [hsd, hsr]
      have hcl : p.chainLike (1 + i) = p.chains ⟨i, hi⟩ := by
        unfold ParsedSig.chainLike
        simp [hi]
      rw [hcl]
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact henc.2.2.2.2.2.1 ⟨i, hi⟩)
    · set j := k - 143
      have hj : j < N_MERKLE := by change k - 143 < 36; omega
      have hsd : (smallDigits p).getD k 0 = p.hi ⟨j, hj⟩ := by
        unfold smallDigits
        rw [List.getD_eq_getElem _ _ (by simp [N_CHAINS, N_MERKLE]; omega),
          List.getElem_append_right (by simp [N_CHAINS]; omega)]
        simp [j, N_CHAINS]
      have hsr : smallRad.getD k 0 = pathRad.getD j 0 := by
        unfold smallRad
        rw [List.getD_eq_getElem _ _ (by simp [N_CHAINS, pathRad]; omega),
          List.getElem_append_right (by simp [N_CHAINS]; omega),
          List.getD_eq_getElem _ _ (by simp [pathRad]; change k - 143 < 36; omega)]
        simp [j, N_CHAINS]
      rw [hsd, hsr]
      exact henc.2.2.2.2.2.2.1 ⟨j, hj⟩
theorem encode_drop_lt {p : ParsedSig} (henc : Encodable p) (st : Nat) :
    FracCodec.encode (smallRad.drop st) ((smallDigits p).drop st) < 2 ^ SMALL_BITS := by
  have h1 : FracCodec.encode (smallRad.drop st) ((smallDigits p).drop st) < (smallRad.drop st).prod :=
    FracCodec.encode_lt (valid_drop (smallDigits_valid henc) st)
  exact lt_of_lt_of_le (lt_of_lt_of_le h1 (smallRad_drop_prod_le st)) smallRad_prod
private theorem two_pow_lt_two_pow {a b : Nat} (h : a < b) : (2 : Nat) ^ a < 2 ^ b :=
  Nat.pow_lt_pow_right (by decide) h
private theorem pow_small_lt_1216 : (2 : Nat) ^ SMALL_BITS < 2 ^ 1216 :=
  two_pow_lt_two_pow (by decide)
theorem encode_drop_split (p : ParsedSig) (st m : Nat) (_h : st + m ≤ 179) :
    FracCodec.encode (smallRad.drop st) ((smallDigits p).drop st) =
      FracCodec.encode (smallRad.drop (st + m)) ((smallDigits p).drop (st + m)) *
        ((smallRad.drop st).take m).prod +
      FracCodec.encode ((smallRad.drop st).take m) (((smallDigits p).drop st).take m) := by
  have hr : smallRad.drop st = (smallRad.drop st).take m ++ smallRad.drop (st + m) := by
    conv_lhs => rw [← List.take_append_drop m (smallRad.drop st)]
    rw [List.drop_drop, Nat.add_comm]
  have hd : (smallDigits p).drop st = ((smallDigits p).drop st).take m ++ (smallDigits p).drop (st + m) := by
    conv_lhs => rw [← List.take_append_drop m ((smallDigits p).drop st)]
    rw [List.drop_drop, Nat.add_comm]
  have hlen : (((smallDigits p).drop st).take m).length = ((smallRad.drop st).take m).length := by
    simp [List.length_take, List.length_drop, smallDigits_len, smallRad_length]
  conv_lhs => rw [hr, hd]
  rw [FracCodec.encode_append _ _ hlen, Nat.add_comm, Nat.mul_comm]
shrincs_block symSeg4ZeroPre := symRun {} seg4_zero_pre 0x1000#64 8
private theorem indepSeg4ZeroPre : allPcIndep seg4_zero_pre = true := rfl
private theorem presSeg4ZeroPre : regFilePreserved [.x5, .x6] symSeg4ZeroPre.res.st.regs = true := rfl
shrincs_block symSeg4P1Pre := symRun {} seg4_p1_pre 0x1000#64 4
private theorem indepSeg4P1Pre : allPcIndep seg4_p1_pre = true := rfl
private theorem presSeg4P1Pre : regFilePreserved [.x12, .x13] symSeg4P1Pre.res.st.regs = true := rfl
theorem stage4_zero_run {im : Image} {base : Word}
    (hcZb : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_SEG4)) seg4_zero_blk)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * IDX_SEG4))
    (hx14 : s.getReg .x14 = 0x1a20#64) :
    ∃ t, Steps im s 121 121 t ∧
      t.pc = base + BitVec.ofNat 64 (4 * IDX_SEG4B) ∧
      RegsPreserved [.x5, .x6, .x12, .x13] s t ∧
      t.getReg .x12 = 0x1fb0#64 ∧
      t.getReg .x13 = 0xfd6000#64 ∧
      MemEqOutside [(0x1800, 0x1930)] s t ∧
      Limbs38At t (List.replicate 38 0) := by
  unfold seg4_zero_blk at hcZb
  obtain ⟨h9, hcJmp⟩ := CodeAt.split hcZb (len := 9) rfl
  obtain ⟨hcZ, hcP1Pre⟩ := CodeAt.split h9 (len := 7) rfl
  unfold seg4_zero at hcZ
  obtain ⟨hcPre, hcLoop⟩ := CodeAt.split hcZ (len := 4) rfl
  have hst1 := symRun_reloc symSeg4ZeroPre indepSeg4ZeroPre hcPre s hpc
    (by simp [Result.obligs, symSeg4ZeroPre.res, Oblig.all])
  set u := symSeg4ZeroPre.res.st.toState s
    (symSeg4ZeroPre.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * IDX_SEG4)) - 0x1000#64)) with hu
  have hreg1 : RegsPreserved [.x5, .x6] s u := SymState.regsPreserved presSeg4ZeroPre s _
  have hmem1 : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * (IDX_SEG4 + 4)) := by
    simp only [hu, SymState.toState_pc, symSeg4ZeroPre.res, E.eval]
    exact bv_reloc_off base (BitVec.ofNat 64 (4 * IDX_SEG4)) _ _ (by decide)
  obtain ⟨t, hst2, htpc, hreg2, hzero, hmem2⟩ :=
    zeroLoop_spec hcLoop 0x1800 0x1930 (by decide) (by decide) (by decide) (by decide)
      37 0x1800 (by decide) le_rfl (by decide) u hupc
      (by simp [hu, symSeg4ZeroPre.res, RegFile.get, E.eval, BinOp.eval])
      (by simp [hu, symSeg4ZeroPre.res, RegFile.get, E.eval, BinOp.eval])
  have htpc' : t.pc = base + BitVec.ofNat 64 (4 * 1602) := by
    rw [htpc, BitVec.add_assoc, bv_ofNat_add]; rfl
  have ht14 : t.getReg .x14 = 0x1a20#64 :=
    (hreg2 .x14 (by decide)).trans ((hreg1 .x14 (by decide)).trans hx14)
  have hst2p := symRun_reloc symSeg4P1Pre indepSeg4P1Pre hcP1Pre t htpc'
    (by simp [Result.obligs, symSeg4P1Pre.res, Oblig.all])
  set t1 := symSeg4P1Pre.res.st.toState t
    (symSeg4P1Pre.res.pc.eval t + ((base + BitVec.ofNat 64 (4 * 1602)) - 0x1000#64)) with ht1
  have hreg2p : RegsPreserved [.x12, .x13] t t1 := SymState.regsPreserved presSeg4P1Pre t _
  have hmem2p : ∀ a, t1.getMem a = t.getMem a := SymState.memEq_of_nil rfl t _
  have ht1pc : t1.pc = base + BitVec.ofNat 64 (4 * 1604) := by
    simp only [ht1, SymState.toState_pc, symSeg4P1Pre.res, E.eval]
    exact bv_reloc_off base (BitVec.ofNat 64 (4 * 1602)) _ _ (by decide)
  have hst3 := step_jumpAt (cur := 1604) (tgt := IDX_SEG4B) (by decide) (by decide) hcJmp t1 ht1pc
  refine ⟨t1.setPC (base + BitVec.ofNat 64 (4 * IDX_SEG4B)),
    Steps.of_eq (((hst1.trans hst2).trans hst2p).trans hst3)
      (by simp [symSeg4ZeroPre.res, symSeg4P1Pre.res]) (by simp [symSeg4ZeroPre.res, symSeg4P1Pre.res]),
    rfl,
    (((hreg1.trans hreg2 (fun _ h => h) (by decide)).trans hreg2p (by decide) (by decide)).trans
      (setPC_regsPreserved _ t1 _) (fun _ h => h) (fun _ h => h)),
    by rw [MachineState.getReg_setPC]; simp only [ht1, SymState.toState_getReg, symSeg4P1Pre.res, RegFile.get, E.eval, BinOp.eval, ht14]; rfl,
    by rw [MachineState.getReg_setPC]; simp only [ht1, SymState.toState_getReg, symSeg4P1Pre.res, RegFile.get, E.eval, BinOp.eval],
    fun a ha => by rw [MachineState.getMem_setPC, hmem2p]; exact (hmem2 a ha).trans (hmem1 a),
    ⟨by decide, fun x hx => by simp only [List.mem_replicate] at hx; rw [hx.2]; decide, fun i hi => ?_⟩⟩
  rw [MachineState.getMem_setPC, hmem2p]
  have hget : (List.replicate 38 0).getD i 0 = 0 := by
    rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_replicate]
  rw [hget]
  exact hzero (0x1800 + 8 * i) (by omega) (by omega) (by omega)
private def radByte (j : Nat) : BitVec 8 :=
  extractByte (BitVec.ofNat 64 (routeTab.getD (148 + j / 8) 0)) (j % 8)
private def radVal (j : Nat) : Nat :=
  if radByte j = 0#8 then 612 else (radByte j).toNat
private theorem radVal_path : ∀ j < 36, radVal j = smallRad.getD (178 - j) 0 := by decide +kernel
private theorem radVal_hdr : ∀ j < 11, radVal (36 + j) = smallRad.getD (10 - j) 0 := by decide +kernel
private theorem chains_pair_rad : ∀ j < 66, (smallRad.drop (11 + 2 * j)).take 2 = [135, 135] := by decide
private theorem routeTab_getByte {s : MachineState} (hr : RouteTabAt s) (j : Nat) (hj : j < 47) :
    s.getByte (BitVec.ofNat 64 (0xfd64a0 + j)) = radByte j := by
  unfold MachineState.getByte radByte
  have ha : alignToDword (BitVec.ofNat 64 (0xfd64a0 + j)) = BitVec.ofNat 64 (0xfd6000 + 8 * (148 + j / 8)) := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega
  have hb : byteOffset (BitVec.ofNat 64 (0xfd64a0 + j)) = j % 8 := by
    rw [byteOffset_eq, bv_ofNat_toNat_of_lt (by omega)]; omega
  rw [ha, hb, hr (148 + j / 8) (by omega)]
private theorem decode_radLbu : decodeInstruction 0x0006c503#32 = some (.base (.LBU .x10 .x13 0#12)) := rfl
shrincs_block symRadChk := symRun {} radChkCode 0x1000#64 2
private theorem indepRadChk : allPcIndep radChkCode = true := rfl
private theorem presRadChk : regFilePreserved [] symRadChk.res.st.regs = true := rfl
shrincs_block symRad612 := symRun {} rad612Code 0x1000#64 2
private theorem indepRad612 : allPcIndep rad612Code = true := rfl
private theorem presRad612 : regFilePreserved [.x10] symRad612.res.st.regs = true := rfl
shrincs_block symRadLd := symRun {} radLdCode 0x1000#64 2
private theorem indepRadLd : allPcIndep radLdCode = true := rfl
private theorem presRadLd : regFilePreserved [.x11] symRadLd.res.st.regs = true := rfl
shrincs_block symRadTail := symRun {} radTailCode 0x1000#64 6
private theorem indepRadTail : allPcIndep radTailCode = true := rfl
private theorem presRadTail : regFilePreserved [.x12, .x13, .x14] symRadTail.res.st.regs = true := rfl
shrincs_block symSeg4P1Post := symRun {} seg4_p1_post 0x1000#64 4
private theorem indepSeg4P1Post : allPcIndep seg4_p1_post = true := rfl
private theorem presSeg4P1Post : regFilePreserved [.x13, .x14] symSeg4P1Post.res.st.regs = true := rfl
shrincs_block symSeg4CInitA := symRun {} seg4_cinitA 0x1000#64 4
private theorem indepSeg4CInitA : allPcIndep seg4_cinitA = true := rfl
private theorem presSeg4CInitA : regFilePreserved [.x14, .x30] symSeg4CInitA.res.st.regs = true := rfl
shrincs_block symSeg4CInitB := symRun {} seg4_cinitB 0x1000#64 2
private theorem indepSeg4CInitB : allPcIndep seg4_cinitB = true := rfl
private theorem presSeg4CInitB : regFilePreserved [.x10] symSeg4CInitB.res.st.regs = true := rfl
shrincs_block symSeg4CBody := symRun {} seg4_cbody 0x1000#64 8
private theorem indepSeg4CBody : allPcIndep seg4_cbody = true := rfl
private theorem presSeg4CBody : regFilePreserved [.x5, .x11] symSeg4CBody.res.st.regs = true := rfl
shrincs_block symSeg4CTail := symRun {} seg4_ctail 0x1000#64 6
private theorem indepSeg4CTail : allPcIndep seg4_ctail = true := rfl
private theorem presSeg4CTail : regFilePreserved [.x12, .x14] symSeg4CTail.res.st.regs = true := rfl
shrincs_block symSeg4P2 := symRun {} seg4_p2 0x1000#64 2
private theorem indepSeg4P2 : allPcIndep seg4_p2 = true := rfl
private theorem presSeg4P2 : regFilePreserved [.x14] symSeg4P2.res.st.regs = true := rfl
private theorem bv_sub8 (a : Nat) (ha : 8 ≤ a) (ha2 : a < 2 ^ 64) :
    BitVec.ofNat 64 a + 0xfffffffffffffff8#64 = BitVec.ofNat 64 (a - 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt ha2, bv_ofNat_toNat_of_lt (by omega)]
  simp only [BitVec.toNat_ofNat]; omega
private theorem bv_sub16 (a : Nat) (ha : 16 ≤ a) (ha2 : a < 2 ^ 64) :
    BitVec.ofNat 64 a + 0xfffffffffffffff0#64 = BitVec.ofNat 64 (a - 16) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt ha2, bv_ofNat_toNat_of_lt (by omega)]
  simp only [BitVec.toNat_ofNat]; omega
private theorem bv_sub1 (n : Nat) (hn : 1 ≤ n) (hn2 : n < 2 ^ 64) :
    BitVec.ofNat 64 n + 0xffffffffffffffff#64 = BitVec.ofNat 64 (n - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt hn2, bv_ofNat_toNat_of_lt (by omega)]
  simp only [BitVec.toNat_ofNat]; omega
private theorem setPC_setReg_regsPreserved (s : MachineState) (rd : Reg) (v p : Word) :
    RegsPreserved [rd] s ((s.setReg rd v).setPC p) := fun r hne => by
  rw [MachineState.getReg_setPC]
  exact MachineState.getReg_setReg_ne s rd r v (fun h => hne (by simp [h]))
private theorem setPC_setReg_getReg_eq (s : MachineState) (rd : Reg) (v p : Word) (h : rd ≠ .x0) :
    ((s.setReg rd v).setPC p).getReg rd = v := by
  rw [MachineState.getReg_setPC]; exact MachineState.getReg_setReg_eq h
private theorem setPC_setReg_getMem (s : MachineState) (rd : Reg) (v p a : Word) :
    ((s.setReg rd v).setPC p).getMem a = s.getMem a := by
  rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
private theorem setPC_pc (s : MachineState) (p : Word) : (s.setPC p).pc = p := by simp [MachineState.setPC]
private theorem take_one_drop_eq {α : Type} (l : List α) (d : α) (k : Nat) (hk : k < l.length) :
    (l.drop k).take 1 = [l.getD k d] := by
  rw [List.getD_eq_getElem _ _ hk]
  exact List.take_one_drop_eq_of_lt_length hk
private theorem zeroExtend64_eq_ofNat (b : BitVec 8) :
    b.zeroExtend 64 = BitVec.ofNat 64 b.toNat := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_trans b.isLt (by decide : 2 ^ 8 < 2 ^ 64))]
private theorem zeroExtend64_ne_zero {b : BitVec 8} (h : b ≠ 0#8) :
    b.zeroExtend 64 ≠ 0#64 := by
  rw [zeroExtend64_eq_ofNat]; intro heq; apply h
  apply BitVec.eq_of_toNat_eq
  have := congrArg BitVec.toNat heq
  rw [bv_ofNat_toNat_of_lt (lt_trans b.isLt (by decide))] at this
  simpa using this
private theorem radLoop_clob_sub : ∀ r, r ∈ ([.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x28, .x29, .x31] : List Reg) →
    r ∈ ([.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x28, .x29, .x30, .x31] : List Reg) := by decide
theorem radLoop_run {im : Image} {base : Word}
    (hlp : HelpersAt im base) (p : ParsedSig) (henc : Encodable p) :
    ∀ (rem st rOff : Nat) (_hst : st + rem < 179) (_hr : rOff + rem < 47)
      (_hmap : ∀ k ≤ rem, radVal (rOff + k) = smallRad.getD (st + rem - k) 0)
      (ls : List Nat) (s : MachineState),
      s.pc = base + BitVec.ofNat 64 (4 * IDX_RADL) →
      s.getReg .x12 = BitVec.ofNat 64 (0x1a20 + 8 * (st + rem)) →
      s.getReg .x13 = BitVec.ofNat 64 (0xfd64a0 + rOff) →
      s.getReg .x14 = BitVec.ofNat 64 (rem + 1) →
      RouteTabAt s →
      AllSmallDigsAt s p →
      Limbs38At s ls →
      FracCodec.ofLimbs ls = FracCodec.encode (smallRad.drop (st + rem + 1)) ((smallDigits p).drop (st + rem + 1)) →
      ∃ t ls' k cy, Steps im s k cy t ∧
        k ≤ 358 * (rem + 1) + 1 ∧ cy ≤ 472 * (rem + 1) + 1 ∧
        t.pc = s.getReg .x30 &&& ~~~1#64 ∧
        RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x28, .x29, .x31] s t ∧
        t.getReg .x12 = BitVec.ofNat 64 (0x1a20 + 8 * st - 8) ∧
        t.getReg .x13 = BitVec.ofNat 64 (0xfd64a0 + rOff + rem + 1) ∧
        MemEqOutside [(0x1800, 0x1930)] s t ∧
        Limbs38At t ls' ∧
        FracCodec.ofLimbs ls' = FracCodec.encode (smallRad.drop st) ((smallDigits p).drop st) := by
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  have hcAll := hlp.radLoop
  unfold radLoopCode at hcAll
  obtain ⟨hc9, hcRet⟩ := CodeAt.split hcAll (len := 9) rfl
  obtain ⟨hc5, hcTail⟩ := CodeAt.split hc9 (len := 5) rfl
  obtain ⟨hc4, hcCall⟩ := CodeAt.split hc5 (len := 4) rfl
  obtain ⟨hc3, hcLd⟩ := CodeAt.split hc4 (len := 3) rfl
  obtain ⟨hc2, hc612⟩ := CodeAt.split hc3 (len := 2) rfl
  obtain ⟨hcLbu, hcChk⟩ := CodeAt.split hc2 (len := 1) rfl
  intro rem
  induction rem with
  | zero =>
    intro st rOff hst hr hmap ls s hpc hx12 hx13 hx14 hroute hdigs hls hof
    have hfLbu : fetch im s = some (.base (.LBU .x10 .x13 0#12)) := by
      rw [hcLbu.fetch s hpc, decode_radLbu]
    have hvLbu : accessValid (s.getReg .x13 + signExtend12 0#12) 1 = true := by
      rw [hx13, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
      apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
    have hst1 := Steps.of_lbu hfLbu hvLbu
    set u1 := (s.setReg .x10 ((s.getByte (s.getReg .x13 + signExtend12 0#12)).zeroExtend 64)).setPC (s.pc + 4#64) with hu1
    have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 777) := by
      rw [hu1, setPC_pc, hpc]; exact pc_add4 base IDX_RADL
    have hu1_r : RegsPreserved [.x10] s u1 := setPC_setReg_regsPreserved s .x10 _ _
    have hu1_m : ∀ a, u1.getMem a = s.getMem a := fun _ => rfl
    have hu1_10 : u1.getReg .x10 = (radByte rOff).zeroExtend 64 := by
      rw [hu1, setPC_setReg_getReg_eq s .x10 _ _ (by decide), hx13,
          show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, routeTab_getByte hroute rOff (by omega)]
    have hst2 := symRun_reloc symRadChk indepRadChk hcChk u1 hu1pc (by simp [Result.obligs, symRadChk.res, Oblig.all])
    set u2 := symRadChk.res.st.toState u1 (symRadChk.res.pc.eval u1 + ((base + BitVec.ofNat 64 (4 * 777)) - 0x1000#64)) with hu2
    have hu2_r : RegsPreserved [] u1 u2 := SymState.regsPreserved presRadChk u1 _
    have hu2_m : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil rfl u1 _
    have hrad_set : ∃ u3 k2, k2 ≤ 2 ∧ Steps im u1 k2 k2 u3 ∧
        u3.pc = base + BitVec.ofNat 64 (4 * 779) ∧
        RegsPreserved [.x10] u1 u3 ∧ (∀ a, u3.getMem a = u1.getMem a) ∧
        u3.getReg .x10 = BitVec.ofNat 64 (radVal rOff) := by
      by_cases h0 : radByte rOff = 0#8
      · have hu1_10_0 : u1.getReg .x10 = 0#64 := by rw [hu1_10, h0]; rfl
        have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 778) := by
          simp only [hu2, SymState.toState_pc, symRadChk.res, E.eval, CmpOp.eval, hu1_10_0]
          exact bv_reloc_off base (BitVec.ofNat 64 (4 * 777)) _ _ (by decide)
        have hst2b := symRun_reloc symRad612 indepRad612 hc612 u2 hu2pc (by simp [Result.obligs, symRad612.res, Oblig.all])
        set u3 := symRad612.res.st.toState u2 (symRad612.res.pc.eval u2 + ((base + BitVec.ofNat 64 (4 * 778)) - 0x1000#64)) with hu3
        refine ⟨u3, 2, le_rfl, Steps.of_eq (hst2.trans hst2b) (by decide) (by decide), ?_,
          hu2_r.trans (SymState.regsPreserved presRad612 u2 _) (by decide) (fun _ h => h),
          fun a => (SymState.memEq_of_nil rfl u2 _ a).trans (hu2_m a), ?_⟩
        · simp only [hu3, SymState.toState_pc, symRad612.res, E.eval]
          exact bv_reloc_off base (BitVec.ofNat 64 (4 * 778)) _ _ (by decide)
        · simp only [radVal, if_pos h0, hu3, SymState.toState_getReg, symRad612.res, RegFile.get, E.eval, BinOp.eval]
      · have hu1_10_ne : u1.getReg .x10 ≠ 0#64 := hu1_10 ▸ zeroExtend64_ne_zero h0
        have hu1_10_bne : (u1.getReg .x10 != 0#64) = true := bne_iff_ne.mpr hu1_10_ne
        have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 779) := by
          simp only [hu2, SymState.toState_pc, symRadChk.res, E.eval, CmpOp.eval, hu1_10_bne, ↓reduceIte]
          exact bv_reloc_off base (BitVec.ofNat 64 (4 * 777)) _ _ (by decide)
        refine ⟨u2, 1, by decide, Steps.of_eq hst2 (by decide) (by decide), hu2pc,
          hu2_r.mono (by decide), hu2_m, ?_⟩
        rw [hu2_r .x10 (by simp), hu1_10]
        simp only [radVal, if_neg h0]
        exact zeroExtend64_eq_ofNat (radByte rOff)
    obtain ⟨u3, k2, hk2, hst23, hu3pc, hu3_r, hu3_m, hu3_10⟩ := hrad_set
    have hu3_12 : u3.getReg .x12 = BitVec.ofNat 64 (0x1a20 + 8 * st) := by
      rw [hu3_r .x12 (by decide), hu1_r .x12 (by decide), hx12, Nat.add_zero]
    have hoblLd : symRadLd.res.obligs u3 := by
      simp only [Result.obligs, symRadLd.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu3_12, BitVec.add_zero, and_true]
      apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
    have hst3 := symRun_reloc symRadLd indepRadLd hcLd u3 hu3pc hoblLd
    set u4 := symRadLd.res.st.toState u3 (symRadLd.res.pc.eval u3 + ((base + BitVec.ofNat 64 (4 * 779)) - 0x1000#64)) with hu4
    have hu4_r : RegsPreserved [.x11] u3 u4 := SymState.regsPreserved presRadLd u3 _
    have hu4_m : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil rfl u3 _
    have hu4pc : u4.pc = base + BitVec.ofNat 64 (4 * 780) := by
      simp only [hu4, SymState.toState_pc, symRadLd.res, E.eval]
      exact bv_reloc_off base (BitVec.ofNat 64 (4 * 779)) _ _ (by decide)
    have hst4 := step_callAbs (cur := 780) (by decide) hcCall u4 hu4pc
    set u5 := (u4.setReg .x31 (base + BitVec.ofNat 64 (4 * 781))).setPC (base + BitVec.ofNat 64 (4 * IDX_MULADD_ABS)) with hu5
    have hu5_r : RegsPreserved [.x31] u4 u5 := setPC_setReg_regsPreserved u4 .x31 _ _
    have hD_eq : radVal rOff = smallRad.getD st 0 := by simpa using hmap 0 le_rfl
    have hD_lt : smallRad.getD st 0 < 2048 := by
      rw [List.getD_eq_getElem _ _ (by rw [smallRad_length]; omega)]
      exact smallRad_lt2048 _ (List.getElem_mem _)
    have hdig_lt : (smallDigits p).getD st 0 < smallRad.getD st 0 := by
      have hv := valid_take (valid_drop (smallDigits_valid henc) st) 1
      have hr1 : (smallRad.drop st).take 1 = [smallRad.getD st 0] := by
        exact take_one_drop_eq smallRad 0 _ (by rw [smallRad_length]; omega)
      have hd1 : ((smallDigits p).drop st).take 1 = [(smallDigits p).getD st 0] := by
        exact take_one_drop_eq (smallDigits p) 0 _ (by rw [smallDigits_len]; omega)
      rw [hr1, hd1] at hv
      simpa [FracCodec.valid] using hv
    have hsp := encode_drop_split p st 1 (by omega)
    have hr1 : (smallRad.drop st).take 1 = [smallRad.getD st 0] := by
      exact take_one_drop_eq smallRad 0 _ (by rw [smallRad_length]; omega)
    have hd1 : ((smallDigits p).drop st).take 1 = [(smallDigits p).getD st 0] := by
      exact take_one_drop_eq (smallDigits p) 0 _ (by rw [smallDigits_len]; omega)
    have hstep_eq : FracCodec.ofLimbs ls * smallRad.getD st 0 + (smallDigits p).getD st 0 =
        FracCodec.encode (smallRad.drop st) ((smallDigits p).drop st) := by
      rw [hof, hsp, hr1, hd1]; simp [FracCodec.encode]
    have hfit : FracCodec.ofLimbs ls * smallRad.getD st 0 + (smallDigits p).getD st 0 < 2 ^ 1216 := by
      rw [hstep_eq]; exact lt_trans (encode_drop_lt henc st) pow_small_lt_1216
    have hu5_10 : u5.getReg .x10 = BitVec.ofNat 64 (smallRad.getD st 0) := by
      rw [hu5_r .x10 (by decide), hu4_r .x10 (by decide), hu3_10, hD_eq]
    have hu5_11 : u5.getReg .x11 = BitVec.ofNat 64 ((smallDigits p).getD st 0) := by
      rw [hu5_r .x11 (by decide)]
      simp only [hu4, SymState.toState_getReg, symRadLd.res, RegFile.get, E.eval, Addr.eval,
        hu3_12, BitVec.add_zero, hu3_m, hu1_m]
      exact hdigs st (by omega)
    have hu5_ls : Limbs38At u5 ls := ⟨hls.1, hls.2.1, fun i hi => by
      rw [hu5, setPC_setReg_getMem, hu4_m, hu3_m, hu1_m]; exact hls.2.2 i hi⟩
    obtain ⟨u6, ls', hst5, hu6pc, hu6_r, hu6_m, hls', hof'⟩ :=
      muladd_run hlp.mulAddPre hlp.mulAddLoop hlp.mulAddRet u5 rfl ls hu5_ls
        (smallRad.getD st 0) ((smallDigits p).getD st 0) (by omega) (by omega) hfit hu5_10 hu5_11
    have hu6pc' : u6.pc = base + BitVec.ofNat 64 (4 * 781) := by
      rw [hu6pc, show u5.getReg .x31 = base + BitVec.ofNat 64 (4 * 781) from
        setPC_setReg_getReg_eq u4 .x31 _ _ (by decide)]
      exact bv_ret_base_align hcTail (by decide) 781 (by decide)
    have hst6 := symRun_reloc symRadTail indepRadTail hcTail u6 hu6pc' (by simp [Result.obligs, symRadTail.res, Oblig.all])
    set u7 := symRadTail.res.st.toState u6 (symRadTail.res.pc.eval u6 + ((base + BitVec.ofNat 64 (4 * 781)) - 0x1000#64)) with hu7
    have hu7_r : RegsPreserved [.x12, .x13, .x14] u6 u7 := SymState.regsPreserved presRadTail u6 _
    have hu7_m : ∀ a, u7.getMem a = u6.getMem a := SymState.memEq_of_nil rfl u6 _
    have hu6_14 : u6.getReg .x14 = 1#64 := by
      rw [hu6_r .x14 (by decide), hu5_r .x14 (by decide), hu4_r .x14 (by decide), hu3_r .x14 (by decide), hu1_r .x14 (by decide), hx14]
    have hu6_12 : u6.getReg .x12 = BitVec.ofNat 64 (0x1a20 + 8 * st) := by
      rw [hu6_r .x12 (by decide), hu5_r .x12 (by decide), hu4_r .x12 (by decide), hu3_12]
    have hu6_13 : u6.getReg .x13 = BitVec.ofNat 64 (0xfd64a0 + rOff) := by
      rw [hu6_r .x13 (by decide), hu5_r .x13 (by decide), hu4_r .x13 (by decide), hu3_r .x13 (by decide), hu1_r .x13 (by decide), hx13]
    have hu7pc : u7.pc = base + BitVec.ofNat 64 (4 * 785) := by
      simp only [hu7, SymState.toState_pc, symRadTail.res, E.eval, CmpOp.eval, BinOp.eval, hu6_14]
      exact bv_reloc_off base (BitVec.ofNat 64 (4 * 781)) _ _ (by decide)
    have hst7 := step_ret_t5 hcRet u7 hu7pc
    set t := u7.setPC (u7.getReg .x30 &&& ~~~1#64) with ht
    have hreg_all : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x28, .x29, .x31] s t :=
      ((((((hu1_r.trans hu3_r (by decide) (by decide)).trans hu4_r (fun _ h => h) (by decide)).trans
        hu5_r (fun _ h => h) (by decide)).trans hu6_r (fun _ h => h) (by decide)).trans
        hu7_r (fun _ h => h) (by decide)).trans (setPC_regsPreserved _ u7 _) (fun _ h => h) (fun _ h => h))
    have ht_12 : t.getReg .x12 = BitVec.ofNat 64 (0x1a20 + 8 * st - 8) := by
      rw [ht, MachineState.getReg_setPC]
      simp only [hu7, SymState.toState_getReg, symRadTail.res, RegFile.get, E.eval, BinOp.eval, hu6_12]
      exact bv_sub8 (0x1a20 + 8 * st) (by omega) (by omega)
    have ht_13 : t.getReg .x13 = BitVec.ofNat 64 (0xfd64a0 + rOff + 0 + 1) := by
      rw [ht, MachineState.getReg_setPC]
      simp only [hu7, SymState.toState_getReg, symRadTail.res, RegFile.get, E.eval, BinOp.eval, hu6_13]
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
    have hmem_all : MemEqOutside [(0x1800, 0x1930)] s t := fun a ha => by
      rw [ht, MachineState.getMem_setPC, hu7_m, hu6_m a ha]; rw [hu5, setPC_setReg_getMem, hu4_m, hu3_m, hu1_m]
    refine ⟨t, ls', 1 + k2 + 1 + 1 + 348 + 4 + 1, 1 + k2 + 1 + 1 + 462 + 4 + 1,
      Steps.of_eq ((((((hst1.trans hst23).trans hst3).trans hst4).trans hst5).trans hst6).trans hst7)
        (by simp [symRadLd.res, symRadTail.res]) (by simp [symRadLd.res, symRadTail.res]),
      by omega, by omega, ?_, hreg_all, ht_12, ht_13, hmem_all,
      ⟨hls'.1, hls'.2.1, fun i hi => by rw [ht, MachineState.getMem_setPC, hu7_m]; exact hls'.2.2 i hi⟩,
      by rw [hof', hstep_eq]⟩
    rw [ht, setPC_pc]
    have hx30 : u7.getReg .x30 = s.getReg .x30 :=
      (hu7_r .x30 (by decide)).trans ((hu6_r .x30 (by decide)).trans ((hu5_r .x30 (by decide)).trans
        ((hu4_r .x30 (by decide)).trans ((hu3_r .x30 (by decide)).trans (hu1_r .x30 (by decide))))))
    rw [hx30]
  | succ rem ih =>
    intro st rOff hst hr hmap ls s hpc hx12 hx13 hx14 hroute hdigs hls hof
    have hfLbu : fetch im s = some (.base (.LBU .x10 .x13 0#12)) := by
      rw [hcLbu.fetch s hpc, decode_radLbu]
    have hvLbu : accessValid (s.getReg .x13 + signExtend12 0#12) 1 = true := by
      rw [hx13, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
      apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
    have hst1 := Steps.of_lbu hfLbu hvLbu
    set u1 := (s.setReg .x10 ((s.getByte (s.getReg .x13 + signExtend12 0#12)).zeroExtend 64)).setPC (s.pc + 4#64) with hu1
    have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 777) := by
      rw [hu1, setPC_pc, hpc]; exact pc_add4 base IDX_RADL
    have hu1_r : RegsPreserved [.x10] s u1 := setPC_setReg_regsPreserved s .x10 _ _
    have hu1_m : ∀ a, u1.getMem a = s.getMem a := fun _ => rfl
    have hu1_10 : u1.getReg .x10 = (radByte rOff).zeroExtend 64 := by
      rw [hu1, setPC_setReg_getReg_eq s .x10 _ _ (by decide), hx13,
          show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, routeTab_getByte hroute rOff (by omega)]
    have hst2 := symRun_reloc symRadChk indepRadChk hcChk u1 hu1pc (by simp [Result.obligs, symRadChk.res, Oblig.all])
    set u2 := symRadChk.res.st.toState u1 (symRadChk.res.pc.eval u1 + ((base + BitVec.ofNat 64 (4 * 777)) - 0x1000#64)) with hu2
    have hu2_r : RegsPreserved [] u1 u2 := SymState.regsPreserved presRadChk u1 _
    have hu2_m : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil rfl u1 _
    have hrad_set : ∃ u3 k2, k2 ≤ 2 ∧ Steps im u1 k2 k2 u3 ∧
        u3.pc = base + BitVec.ofNat 64 (4 * 779) ∧
        RegsPreserved [.x10] u1 u3 ∧ (∀ a, u3.getMem a = u1.getMem a) ∧
        u3.getReg .x10 = BitVec.ofNat 64 (radVal rOff) := by
      by_cases h0 : radByte rOff = 0#8
      · have hu1_10_0 : u1.getReg .x10 = 0#64 := by rw [hu1_10, h0]; rfl
        have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 778) := by
          simp only [hu2, SymState.toState_pc, symRadChk.res, E.eval, CmpOp.eval, hu1_10_0]
          exact bv_reloc_off base (BitVec.ofNat 64 (4 * 777)) _ _ (by decide)
        have hst2b := symRun_reloc symRad612 indepRad612 hc612 u2 hu2pc (by simp [Result.obligs, symRad612.res, Oblig.all])
        set u3 := symRad612.res.st.toState u2 (symRad612.res.pc.eval u2 + ((base + BitVec.ofNat 64 (4 * 778)) - 0x1000#64)) with hu3
        refine ⟨u3, 2, le_rfl, Steps.of_eq (hst2.trans hst2b) (by decide) (by decide), ?_,
          hu2_r.trans (SymState.regsPreserved presRad612 u2 _) (by decide) (fun _ h => h),
          fun a => (SymState.memEq_of_nil rfl u2 _ a).trans (hu2_m a), ?_⟩
        · simp only [hu3, SymState.toState_pc, symRad612.res, E.eval]
          exact bv_reloc_off base (BitVec.ofNat 64 (4 * 778)) _ _ (by decide)
        · simp only [radVal, if_pos h0, hu3, SymState.toState_getReg, symRad612.res, RegFile.get, E.eval, BinOp.eval]
      · have hu1_10_ne : u1.getReg .x10 ≠ 0#64 := hu1_10 ▸ zeroExtend64_ne_zero h0
        have hu1_10_bne : (u1.getReg .x10 != 0#64) = true := bne_iff_ne.mpr hu1_10_ne
        have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 779) := by
          simp only [hu2, SymState.toState_pc, symRadChk.res, E.eval, CmpOp.eval, hu1_10_bne, ↓reduceIte]
          exact bv_reloc_off base (BitVec.ofNat 64 (4 * 777)) _ _ (by decide)
        refine ⟨u2, 1, by decide, Steps.of_eq hst2 (by decide) (by decide), hu2pc,
          hu2_r.mono (by decide), hu2_m, ?_⟩
        rw [hu2_r .x10 (by simp), hu1_10]
        simp only [radVal, if_neg h0]
        exact zeroExtend64_eq_ofNat (radByte rOff)
    obtain ⟨u3, k2, hk2, hst23, hu3pc, hu3_r, hu3_m, hu3_10⟩ := hrad_set
    have hu3_12 : u3.getReg .x12 = BitVec.ofNat 64 (0x1a20 + 8 * (st + (rem + 1))) := by
      rw [hu3_r .x12 (by decide), hu1_r .x12 (by decide), hx12]
    have hoblLd : symRadLd.res.obligs u3 := by
      simp only [Result.obligs, symRadLd.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu3_12, BitVec.add_zero, and_true]
      apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
    have hst3 := symRun_reloc symRadLd indepRadLd hcLd u3 hu3pc hoblLd
    set u4 := symRadLd.res.st.toState u3 (symRadLd.res.pc.eval u3 + ((base + BitVec.ofNat 64 (4 * 779)) - 0x1000#64)) with hu4
    have hu4_r : RegsPreserved [.x11] u3 u4 := SymState.regsPreserved presRadLd u3 _
    have hu4_m : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil rfl u3 _
    have hu4pc : u4.pc = base + BitVec.ofNat 64 (4 * 780) := by
      simp only [hu4, SymState.toState_pc, symRadLd.res, E.eval]
      exact bv_reloc_off base (BitVec.ofNat 64 (4 * 779)) _ _ (by decide)
    have hst4 := step_callAbs (cur := 780) (by decide) hcCall u4 hu4pc
    set u5 := (u4.setReg .x31 (base + BitVec.ofNat 64 (4 * 781))).setPC (base + BitVec.ofNat 64 (4 * IDX_MULADD_ABS)) with hu5
    have hu5_r : RegsPreserved [.x31] u4 u5 := setPC_setReg_regsPreserved u4 .x31 _ _
    set idx := st + (rem + 1) with hidx
    have hD_eq : radVal rOff = smallRad.getD idx 0 := by simpa [hidx] using hmap 0 (Nat.zero_le _)
    have hD_lt : smallRad.getD idx 0 < 2048 := by
      rw [List.getD_eq_getElem _ _ (by rw [smallRad_length]; omega)]
      exact smallRad_lt2048 _ (List.getElem_mem _)
    have hdig_lt : (smallDigits p).getD idx 0 < smallRad.getD idx 0 := by
      have hv := valid_take (valid_drop (smallDigits_valid henc) idx) 1
      have hr1 : (smallRad.drop idx).take 1 = [smallRad.getD idx 0] := by
        exact take_one_drop_eq smallRad 0 _ (by rw [smallRad_length]; omega)
      have hd1 : ((smallDigits p).drop idx).take 1 = [(smallDigits p).getD idx 0] := by
        exact take_one_drop_eq (smallDigits p) 0 _ (by rw [smallDigits_len]; omega)
      rw [hr1, hd1] at hv
      simpa [FracCodec.valid] using hv
    have hsp := encode_drop_split p idx 1 (by omega)
    have hr1 : (smallRad.drop idx).take 1 = [smallRad.getD idx 0] := by
      exact take_one_drop_eq smallRad 0 _ (by rw [smallRad_length]; omega)
    have hd1 : ((smallDigits p).drop idx).take 1 = [(smallDigits p).getD idx 0] := by
      exact take_one_drop_eq (smallDigits p) 0 _ (by rw [smallDigits_len]; omega)
    have hstep_eq : FracCodec.ofLimbs ls * smallRad.getD idx 0 + (smallDigits p).getD idx 0 =
        FracCodec.encode (smallRad.drop idx) ((smallDigits p).drop idx) := by
      rw [hof, hsp, hr1, hd1]; simp [FracCodec.encode]
    have hfit : FracCodec.ofLimbs ls * smallRad.getD idx 0 + (smallDigits p).getD idx 0 < 2 ^ 1216 := by
      rw [hstep_eq]; exact lt_trans (encode_drop_lt henc idx) pow_small_lt_1216
    have hu5_10 : u5.getReg .x10 = BitVec.ofNat 64 (smallRad.getD idx 0) := by
      rw [hu5_r .x10 (by decide), hu4_r .x10 (by decide), hu3_10, hD_eq]
    have hu5_11 : u5.getReg .x11 = BitVec.ofNat 64 ((smallDigits p).getD idx 0) := by
      rw [hu5_r .x11 (by decide)]
      simp only [hu4, SymState.toState_getReg, symRadLd.res, RegFile.get, E.eval, Addr.eval,
        hu3_12, BitVec.add_zero, hu3_m, hu1_m]
      exact hdigs idx (by omega)
    have hu5_ls : Limbs38At u5 ls := ⟨hls.1, hls.2.1, fun i hi => by
      rw [hu5, setPC_setReg_getMem, hu4_m, hu3_m, hu1_m]; exact hls.2.2 i hi⟩
    obtain ⟨u6, ls1, hst5, hu6pc, hu6_r, hu6_m, hls1, hof1⟩ :=
      muladd_run hlp.mulAddPre hlp.mulAddLoop hlp.mulAddRet u5 rfl ls hu5_ls
        (smallRad.getD idx 0) ((smallDigits p).getD idx 0) (by omega) (by omega) hfit hu5_10 hu5_11
    have hu6pc' : u6.pc = base + BitVec.ofNat 64 (4 * 781) := by
      rw [hu6pc, show u5.getReg .x31 = base + BitVec.ofNat 64 (4 * 781) from
        setPC_setReg_getReg_eq u4 .x31 _ _ (by decide)]
      exact bv_ret_base_align hcTail (by decide) 781 (by decide)
    have hst6 := symRun_reloc symRadTail indepRadTail hcTail u6 hu6pc' (by simp [Result.obligs, symRadTail.res, Oblig.all])
    set u7 := symRadTail.res.st.toState u6 (symRadTail.res.pc.eval u6 + ((base + BitVec.ofNat 64 (4 * 781)) - 0x1000#64)) with hu7
    have hu7_r : RegsPreserved [.x12, .x13, .x14] u6 u7 := SymState.regsPreserved presRadTail u6 _
    have hu7_m : ∀ a, u7.getMem a = u6.getMem a := SymState.memEq_of_nil rfl u6 _
    have hu6_14 : u6.getReg .x14 = BitVec.ofNat 64 (rem + 2) := by
      rw [hu6_r .x14 (by decide), hu5_r .x14 (by decide), hu4_r .x14 (by decide), hu3_r .x14 (by decide), hu1_r .x14 (by decide), hx14]
    have hu6_12 : u6.getReg .x12 = BitVec.ofNat 64 (0x1a20 + 8 * idx) := by
      rw [hu6_r .x12 (by decide), hu5_r .x12 (by decide), hu4_r .x12 (by decide), hu3_12]
    have hu6_13 : u6.getReg .x13 = BitVec.ofNat 64 (0xfd64a0 + rOff) := by
      rw [hu6_r .x13 (by decide), hu5_r .x13 (by decide), hu4_r .x13 (by decide), hu3_r .x13 (by decide), hu1_r .x13 (by decide), hx13]
    have hu7_14 : u7.getReg .x14 = BitVec.ofNat 64 (rem + 1) := by
      simp only [hu7, SymState.toState_getReg, symRadTail.res, RegFile.get, E.eval, BinOp.eval, hu6_14]
      exact bv_sub1 (rem + 2) (by omega) (by omega)
    have h14_ne0 : BitVec.ofNat 64 (rem + 2) + 0xffffffffffffffff#64 ≠ 0#64 := by
      rw [bv_sub1 (rem + 2) (by omega) (by omega)]
      intro heq; have := congrArg BitVec.toNat heq; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this
    have h14_bne : (BitVec.ofNat 64 (rem + 2) + 0xffffffffffffffff#64 != 0#64) = true := bne_iff_ne.mpr h14_ne0
    have hu7pc : u7.pc = base + BitVec.ofNat 64 (4 * IDX_RADL) := by
      simp only [hu7, SymState.toState_pc, symRadTail.res, E.eval, CmpOp.eval, BinOp.eval, hu6_14,
        h14_bne, ↓reduceIte]
      exact bv_reloc_off base (BitVec.ofNat 64 (4 * 781)) _ _ (by decide)
    have hu7_12 : u7.getReg .x12 = BitVec.ofNat 64 (0x1a20 + 8 * (st + rem)) := by
      simp only [hu7, SymState.toState_getReg, symRadTail.res, RegFile.get, E.eval, BinOp.eval, hu6_12]
      rw [bv_sub8 (0x1a20 + 8 * idx) (by omega) (by omega)]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have hu7_13 : u7.getReg .x13 = BitVec.ofNat 64 (0xfd64a0 + (rOff + 1)) := by
      simp only [hu7, SymState.toState_getReg, symRadTail.res, RegFile.get, E.eval, BinOp.eval, hu6_13]
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have hmem_step : MemEqOutside [(0x1800, 0x1930)] s u7 := fun a ha => by
      rw [hu7_m, hu6_m a ha]; rw [hu5, setPC_setReg_getMem, hu4_m, hu3_m, hu1_m]
    have hreg_step : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x28, .x29, .x31] s u7 :=
      (((((hu1_r.trans hu3_r (by decide) (by decide)).trans hu4_r (fun _ h => h) (by decide)).trans
        hu5_r (fun _ h => h) (by decide)).trans hu6_r (fun _ h => h) (by decide)).trans
        hu7_r (fun _ h => h) (by decide))
    have hroute7 : RouteTabAt u7 := hroute.frame hmem_step (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; left; decide)
    have hdigs7 : AllSmallDigsAt u7 p := fun k hk => by
      rw [hmem_step _ (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; right; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
      exact hdigs k hk
    have hls7 : Limbs38At u7 ls1 := ⟨hls1.1, hls1.2.1, fun i hi => by rw [hu7_m]; exact hls1.2.2 i hi⟩
    obtain ⟨t, ls2, kR, cyR, hstR, hkR, hcyR, htpc, hregR, ht12, ht13, hmemR, hls2, hof2⟩ :=
      ih st (rOff + 1) (by omega) (by omega)
        (fun k hk => by
          have := hmap (k + 1) (by omega)
          rw [show rOff + (k + 1) = rOff + 1 + k by omega, show st + (rem + 1) - (k + 1) = st + rem - k by omega] at this
          exact this)
        ls1 u7 hu7pc hu7_12 hu7_13 hu7_14 hroute7 hdigs7 hls7 (by rw [hof1, hstep_eq, show idx = st + rem + 1 by omega])
    refine ⟨t, ls2, 1 + k2 + 1 + 1 + 348 + 4 + kR, 1 + k2 + 1 + 1 + 462 + 4 + cyR,
      Steps.of_eq ((((((hst1.trans hst23).trans hst3).trans hst4).trans hst5).trans hst6).trans hstR)
        (by simp [symRadLd.res, symRadTail.res]) (by simp [symRadLd.res, symRadTail.res]),
      by omega, by omega,
      by rw [htpc, hreg_step .x30 (by decide)],
      hreg_step.trans hregR (fun _ h => h) (fun _ h => h),
      ht12, by rw [ht13]; exact congrArg (BitVec.ofNat 64) (by omega),
      hmem_step.trans hmemR, hls2, hof2⟩
theorem stage4_chains_loop_run {im : Image} {base : Word}
    (hcBody : CodeAt im (base + BitVec.ofNat 64 (4 * 3093)) seg4_cbody)
    (hcCall : CodeAt im (base + BitVec.ofNat 64 (4 * 3097)) [callAtAbs 3097])
    (hcTail : CodeAt im (base + BitVec.ofNat 64 (4 * 3098)) seg4_ctail)
    (hlp : HelpersAt im base) (p : ParsedSig) (henc : Encodable p) :
    ∀ (rem : Nat) (_hrem : rem < 66) (ls : List Nat) (s : MachineState),
      s.pc = base + BitVec.ofNat 64 (4 * 3093) →
      s.getReg .x10 = 18225#64 →
      s.getReg .x12 = BitVec.ofNat 64 (0x1a20 + 8 * (11 + 2 * rem + 1)) →
      s.getReg .x14 = BitVec.ofNat 64 (rem + 1) →
      s.getReg .x30 = 135#64 →
      AllSmallDigsAt s p →
      Limbs38At s ls →
      FracCodec.ofLimbs ls = FracCodec.encode (smallRad.drop (11 + 2 * (rem + 1))) ((smallDigits p).drop (11 + 2 * (rem + 1))) →
      ∃ t ls', Steps im s (356 * (rem + 1)) (473 * (rem + 1)) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 3101) ∧
        RegsPreserved [.x5, .x6, .x7, .x11, .x12, .x14, .x28, .x29, .x31] s t ∧
        t.getReg .x12 = BitVec.ofNat 64 (0x1a20 + 8 * 10) ∧
        MemEqOutside [(0x1800, 0x1930)] s t ∧
        Limbs38At t ls' ∧
        FracCodec.ofLimbs ls' = FracCodec.encode (smallRad.drop 11) ((smallDigits p).drop 11) := by
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  intro rem
  induction rem with
  | zero =>
    intro _ ls s hpc hx10 hx12 hx14 hx30 hdigs hls hof
    have hoblB : symSeg4CBody.res.obligs s := by
      simp only [Result.obligs, symSeg4CBody.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hx12, BitVec.add_zero, and_true]
      exact ⟨by rw [bv_sub8 _ (by omega) (by omega)]; apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega,
             by apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega⟩
    have hst1 := symRun_reloc symSeg4CBody indepSeg4CBody hcBody s hpc hoblB
    set u1 := symSeg4CBody.res.st.toState s (symSeg4CBody.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 3093)) - 0x1000#64)) with hu1
    have hu1_r : RegsPreserved [.x5, .x11] s u1 := SymState.regsPreserved presSeg4CBody s _
    have hu1_m : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
    have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 3097) := by
      simp only [hu1, SymState.toState_pc, symSeg4CBody.res, E.eval]
      exact bv_reloc_off base (BitVec.ofNat 64 (4 * 3093)) _ _ (by decide)
    have hst2 := step_callAbs (cur := 3097) (by decide) hcCall u1 hu1pc
    set u2 := (u1.setReg .x31 (base + BitVec.ofNat 64 (4 * 3098))).setPC (base + BitVec.ofNat 64 (4 * IDX_MULADD_ABS)) with hu2
    have hu2_r : RegsPreserved [.x31] u1 u2 := setPC_setReg_regsPreserved u1 .x31 _ _
    set d0 := (smallDigits p).getD 11 0
    set d1 := (smallDigits p).getD 12 0
    have hval2 := valid_take (valid_drop (smallDigits_valid henc) 11) 2
    have hr2 : (smallRad.drop 11).take 2 = [135, 135] := chains_pair_rad 0 (by decide)
    have hd2 : ((smallDigits p).drop 11).take 2 = [d0, d1] := by
      have h1 : (smallDigits p).length = 179 := smallDigits_len p
      apply List.ext_getElem
      · simp [List.length_take, List.length_drop, h1]
      · intro i hi1 hi2
        have hi : i < 2 := by simpa using hi2
        interval_cases i <;> simp [d0, d1, List.getD_eq_getElem, h1]
    rw [hr2, hd2] at hval2
    have hd01 : d0 < 135 ∧ d1 < 135 := by simpa [FracCodec.valid] using hval2
    have hsp := encode_drop_split p 11 2 (by decide)
    have hstep_eq : FracCodec.ofLimbs ls * 18225 + (d1 * 135 + d0) =
        FracCodec.encode (smallRad.drop 11) ((smallDigits p).drop 11) := by
      rw [hof, hsp, hr2, hd2]; simp [FracCodec.encode]; ring
    have hfit : FracCodec.ofLimbs ls * 18225 + (d1 * 135 + d0) < 2 ^ 1216 := by
      rw [hstep_eq]; exact lt_trans (encode_drop_lt henc 11) pow_small_lt_1216
    have hu2_11 : u2.getReg .x11 = BitVec.ofNat 64 (d1 * 135 + d0) := by
      rw [hu2_r .x11 (by decide)]
      simp only [hu1, SymState.toState_getReg, symSeg4CBody.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
        hx12, hx30, BitVec.add_zero]
      rw [bv_sub8 _ (by omega) (by omega),
          show 0x1a20 + 8 * (11 + 2 * 0 + 1) - 8 = 0x1a20 + 8 * 11 by omega,
          show 0x1a20 + 8 * (11 + 2 * 0 + 1) = 0x1a20 + 8 * 12 by omega,
          hdigs 12 (by decide), hdigs 11 (by decide)]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_mul, bv_ofNat_toNat_of_lt (by omega : d1 < 2 ^ 64),
          bv_ofNat_toNat_of_lt (by omega : d0 < 2 ^ 64), bv_ofNat_toNat_of_lt (by omega : d1 * 135 + d0 < 2 ^ 64)]
      simp only [BitVec.toNat_ofNat]; omega
    obtain ⟨u3, ls', hst3, hu3pc, hu3_r, hu3_m, hls', hof'⟩ :=
      muladd_run hlp.mulAddPre hlp.mulAddLoop hlp.mulAddRet u2 rfl ls
        ⟨hls.1, hls.2.1, fun i hi => by rw [hu2, setPC_setReg_getMem, hu1_m]; exact hls.2.2 i hi⟩
        18225 (d1 * 135 + d0) (by decide) (by omega) hfit
        (by rw [hu2_r .x10 (by decide), hu1_r .x10 (by decide), hx10]) hu2_11
    have hu3pc' : u3.pc = base + BitVec.ofNat 64 (4 * 3098) := by
      rw [hu3pc, show u2.getReg .x31 = base + BitVec.ofNat 64 (4 * 3098) from
        setPC_setReg_getReg_eq u1 .x31 _ _ (by decide)]
      exact bv_ret_base_align hcTail (by decide) 3098 (by decide)
    have hst4 := symRun_reloc symSeg4CTail indepSeg4CTail hcTail u3 hu3pc' (by simp [Result.obligs, symSeg4CTail.res, Oblig.all])
    set t := symSeg4CTail.res.st.toState u3 (symSeg4CTail.res.pc.eval u3 + ((base + BitVec.ofNat 64 (4 * 3098)) - 0x1000#64)) with ht
    have ht_r : RegsPreserved [.x12, .x14] u3 t := SymState.regsPreserved presSeg4CTail u3 _
    have ht_m : ∀ a, t.getMem a = u3.getMem a := SymState.memEq_of_nil rfl u3 _
    have hu3_14 : u3.getReg .x14 = 1#64 := by
      rw [hu3_r .x14 (by decide), hu2_r .x14 (by decide), hu1_r .x14 (by decide), hx14]
    have hu3_12 : u3.getReg .x12 = BitVec.ofNat 64 (0x1a20 + 8 * 12) := by
      rw [hu3_r .x12 (by decide), hu2_r .x12 (by decide), hu1_r .x12 (by decide), hx12]
    refine ⟨t, ls',
      Steps.of_eq (((hst1.trans hst2).trans hst3).trans hst4)
        (by simp [symSeg4CBody.res, symSeg4CTail.res]) (by simp [symSeg4CBody.res, symSeg4CTail.res]),
      by simp only [ht, SymState.toState_pc, symSeg4CTail.res, E.eval, CmpOp.eval, BinOp.eval, hu3_14]
         exact bv_reloc_off base (BitVec.ofNat 64 (4 * 3098)) _ _ (by decide),
      ((hu1_r.trans hu2_r (by decide) (by decide)).trans hu3_r (fun _ h => h) (by decide)).trans ht_r (fun _ h => h) (by decide),
      by simp only [ht, SymState.toState_getReg, symSeg4CTail.res, RegFile.get, E.eval, BinOp.eval, hu3_12]
         rw [bv_sub16 _ (by omega) (by omega)],
      fun a ha => by rw [ht_m, hu3_m a ha]; rw [hu2, setPC_setReg_getMem, hu1_m],
      ⟨hls'.1, hls'.2.1, fun i hi => by rw [ht_m]; exact hls'.2.2 i hi⟩,
      by rw [hof', hstep_eq]⟩
  | succ rem ih =>
    intro hrem ls s hpc hx10 hx12 hx14 hx30 hdigs hls hof
    set st := 11 + 2 * (rem + 1) with hst
    have hoblB : symSeg4CBody.res.obligs s := by
      simp only [Result.obligs, symSeg4CBody.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hx12, BitVec.add_zero, and_true]
      exact ⟨by rw [bv_sub8 _ (by omega) (by omega)]; apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega,
             by apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega⟩
    have hst1 := symRun_reloc symSeg4CBody indepSeg4CBody hcBody s hpc hoblB
    set u1 := symSeg4CBody.res.st.toState s (symSeg4CBody.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 3093)) - 0x1000#64)) with hu1
    have hu1_r : RegsPreserved [.x5, .x11] s u1 := SymState.regsPreserved presSeg4CBody s _
    have hu1_m : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
    have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 3097) := by
      simp only [hu1, SymState.toState_pc, symSeg4CBody.res, E.eval]
      exact bv_reloc_off base (BitVec.ofNat 64 (4 * 3093)) _ _ (by decide)
    have hst2 := step_callAbs (cur := 3097) (by decide) hcCall u1 hu1pc
    set u2 := (u1.setReg .x31 (base + BitVec.ofNat 64 (4 * 3098))).setPC (base + BitVec.ofNat 64 (4 * IDX_MULADD_ABS)) with hu2
    have hu2_r : RegsPreserved [.x31] u1 u2 := setPC_setReg_regsPreserved u1 .x31 _ _
    set d0 := (smallDigits p).getD st 0
    set d1 := (smallDigits p).getD (st + 1) 0
    have hval2 := valid_take (valid_drop (smallDigits_valid henc) st) 2
    have hr2 : (smallRad.drop st).take 2 = [135, 135] := chains_pair_rad (rem + 1) (by omega)
    have hd2 : ((smallDigits p).drop st).take 2 = [d0, d1] := by
      have h1 : (smallDigits p).length = 179 := smallDigits_len p
      apply List.ext_getElem
      · simp [List.length_take, List.length_drop, h1]; omega
      · intro i hi1 hi2
        have hi : i < 2 := by simpa using hi2
        interval_cases i <;> simp [d0, d1, List.getD_eq_getElem, h1, show st + 1 < 179 by omega, show st < 179 by omega]
    rw [hr2, hd2] at hval2
    have hd01 : d0 < 135 ∧ d1 < 135 := by simpa [FracCodec.valid] using hval2
    have hsp := encode_drop_split p st 2 (by omega)
    have hstep_eq : FracCodec.ofLimbs ls * 18225 + (d1 * 135 + d0) =
        FracCodec.encode (smallRad.drop st) ((smallDigits p).drop st) := by
      rw [hof, show 11 + 2 * (rem + 1 + 1) = st + 2 by omega, hsp, hr2, hd2]; simp [FracCodec.encode]; ring
    have hfit : FracCodec.ofLimbs ls * 18225 + (d1 * 135 + d0) < 2 ^ 1216 := by
      rw [hstep_eq]; exact lt_trans (encode_drop_lt henc st) pow_small_lt_1216
    have hu2_11 : u2.getReg .x11 = BitVec.ofNat 64 (d1 * 135 + d0) := by
      rw [hu2_r .x11 (by decide)]
      simp only [hu1, SymState.toState_getReg, symSeg4CBody.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
        hx12, hx30, BitVec.add_zero]
      rw [bv_sub8 _ (by omega) (by omega),
          show 0x1a20 + 8 * (11 + 2 * (rem + 1) + 1) - 8 = 0x1a20 + 8 * st by omega,
          show 0x1a20 + 8 * (11 + 2 * (rem + 1) + 1) = 0x1a20 + 8 * (st + 1) by omega,
          hdigs (st + 1) (by omega), hdigs st (by omega)]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_mul, bv_ofNat_toNat_of_lt (by omega : d1 < 2 ^ 64),
          bv_ofNat_toNat_of_lt (by omega : d0 < 2 ^ 64), bv_ofNat_toNat_of_lt (by omega : d1 * 135 + d0 < 2 ^ 64)]
      simp only [BitVec.toNat_ofNat]; omega
    obtain ⟨u3, ls1, hst3, hu3pc, hu3_r, hu3_m, hls1, hof1⟩ :=
      muladd_run hlp.mulAddPre hlp.mulAddLoop hlp.mulAddRet u2 rfl ls
        ⟨hls.1, hls.2.1, fun i hi => by rw [hu2, setPC_setReg_getMem, hu1_m]; exact hls.2.2 i hi⟩
        18225 (d1 * 135 + d0) (by decide) (by omega) hfit
        (by rw [hu2_r .x10 (by decide), hu1_r .x10 (by decide), hx10]) hu2_11
    have hu3pc' : u3.pc = base + BitVec.ofNat 64 (4 * 3098) := by
      rw [hu3pc, show u2.getReg .x31 = base + BitVec.ofNat 64 (4 * 3098) from
        setPC_setReg_getReg_eq u1 .x31 _ _ (by decide)]
      exact bv_ret_base_align hcTail (by decide) 3098 (by decide)
    have hst4 := symRun_reloc symSeg4CTail indepSeg4CTail hcTail u3 hu3pc' (by simp [Result.obligs, symSeg4CTail.res, Oblig.all])
    set u4 := symSeg4CTail.res.st.toState u3 (symSeg4CTail.res.pc.eval u3 + ((base + BitVec.ofNat 64 (4 * 3098)) - 0x1000#64)) with hu4
    have hu4_r : RegsPreserved [.x12, .x14] u3 u4 := SymState.regsPreserved presSeg4CTail u3 _
    have hu4_m : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil rfl u3 _
    have hu3_14 : u3.getReg .x14 = BitVec.ofNat 64 (rem + 2) := by
      rw [hu3_r .x14 (by decide), hu2_r .x14 (by decide), hu1_r .x14 (by decide), hx14]
    have hu3_12 : u3.getReg .x12 = BitVec.ofNat 64 (0x1a20 + 8 * (st + 1)) := by
      rw [hu3_r .x12 (by decide), hu2_r .x12 (by decide), hu1_r .x12 (by decide), hx12]
    have h14_ne0 : BitVec.ofNat 64 (rem + 2) + 0xffffffffffffffff#64 ≠ 0#64 := by
      rw [bv_sub1 (rem + 2) (by omega) (by omega)]
      intro heq; have := congrArg BitVec.toNat heq; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this
    have h14_bne : (BitVec.ofNat 64 (rem + 2) + 0xffffffffffffffff#64 != 0#64) = true := bne_iff_ne.mpr h14_ne0
    have hu4pc : u4.pc = base + BitVec.ofNat 64 (4 * 3093) := by
      simp only [hu4, SymState.toState_pc, symSeg4CTail.res, E.eval, CmpOp.eval, BinOp.eval, hu3_14,
        h14_bne, ↓reduceIte]
      exact bv_reloc_off base (BitVec.ofNat 64 (4 * 3098)) _ _ (by decide)
    have hreg_step : RegsPreserved [.x5, .x6, .x7, .x11, .x12, .x14, .x28, .x29, .x31] s u4 :=
      ((hu1_r.trans hu2_r (by decide) (by decide)).trans hu3_r (fun _ h => h) (by decide)).trans hu4_r (fun _ h => h) (by decide)
    have hmem_step : MemEqOutside [(0x1800, 0x1930)] s u4 := fun a ha => by
      rw [hu4_m, hu3_m a ha]; rw [hu2, setPC_setReg_getMem, hu1_m]
    have hdigs4 : AllSmallDigsAt u4 p := fun k hk => by
      rw [hmem_step _ (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; right; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
      exact hdigs k hk
    obtain ⟨t, ls2, hstR, htpc, hregR, ht12, hmemR, hls2, hof2⟩ :=
      ih (by omega) ls1 u4 hu4pc
        ((hreg_step .x10 (by decide)).trans hx10)
        (by simp only [hu4, SymState.toState_getReg, symSeg4CTail.res, RegFile.get, E.eval, BinOp.eval, hu3_12]
            rw [bv_sub16 _ (by omega) (by omega)]; exact congrArg (BitVec.ofNat 64) (by omega))
        (by simp only [hu4, SymState.toState_getReg, symSeg4CTail.res, RegFile.get, E.eval, BinOp.eval, hu3_14]
            exact bv_sub1 (rem + 2) (by omega) (by omega))
        ((hreg_step .x30 (by decide)).trans hx30)
        hdigs4 ⟨hls1.1, hls1.2.1, fun i hi => by rw [hu4_m]; exact hls1.2.2 i hi⟩
        (by rw [hof1, hstep_eq])
    refine ⟨t, ls2,
      Steps.of_eq ((((hst1.trans hst2).trans hst3).trans hst4).trans hstR)
        (by simp [symSeg4CBody.res, symSeg4CTail.res]; omega)
        (by simp [symSeg4CBody.res, symSeg4CTail.res]; omega),
      htpc, hreg_step.trans hregR (fun _ h => h) (fun _ h => h), ht12, hmem_step.trans hmemR, hls2, hof2⟩
theorem stage4_run {im : Image} {base : Word}
    (hcZ : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_SEG4)) seg4_zero_blk)
    (hc4H : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_SEG4B)) seg4_head)
    (hc4R : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_SEG4C)) seg4_rest)
    (hc4E : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_SEG4E)) seg4_end3)
    (hlp : HelpersAt im base)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * IDX_SEG4))
    (p : ParsedSig) (henc : Encodable p)
    (hx14 : s.getReg .x14 = 0x1a20#64)
    (hroute : RouteTabAt s)
    (hdigs : AllSmallDigsAt s p) :
    ∃ t ls k cy, Steps im s k cy t ∧ k ≤ 41000 ∧ cy ≤ 55000 ∧
      t.pc = base + BitVec.ofNat 64 (4 * IDX_SEG5) ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x28, .x29, .x30, .x31] s t ∧
      t.getReg .x12 = 0x1a18#64 ∧
      MemEqOutside [(0x1800, 0x1930)] s t ∧
      Limbs38At t ls ∧
      FracCodec.ofLimbs ls = FracCodec.encode smallRad (smallDigits p) := by
  unfold seg4_head at hc4H
  obtain ⟨h5H, hcJmp4C⟩ := CodeAt.split hc4H (len := 5) rfl
  obtain ⟨h3H, hcCInitA⟩ := CodeAt.split h5H (len := 3) rfl
  obtain ⟨hcP1Post, hcCallP⟩ := CodeAt.split h3H (len := 2) rfl
  unfold seg4_rest at hc4R
  obtain ⟨h9R, hcJmp4E⟩ := CodeAt.split hc4R (len := 9) rfl
  obtain ⟨h6R, hcCTail⟩ := CodeAt.split h9R (len := 6) rfl
  obtain ⟨h5R, hcCCall⟩ := CodeAt.split h6R (len := 5) rfl
  obtain ⟨hcCInitB, hcCBody⟩ := CodeAt.split h5R (len := 1) rfl
  unfold seg4_end3 at hc4E
  obtain ⟨hcP2, hc4ERest⟩ := CodeAt.split hc4E (len := 1) rfl
  obtain ⟨hcCallH, hcJmp5⟩ := CodeAt.split (a := [callAtT5 1433 IDX_RADL]) (b := [jumpAt 1434 IDX_SEG5]) hc4ERest (len := 1) rfl
  obtain ⟨u1, hst1, hu1pc, hreg1, hu1_12, hu1_13, hmem1, hls1⟩ := stage4_zero_run hcZ s hpc hx14
  have hroute1 : RouteTabAt u1 := hroute.frame hmem1 (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; left; decide)
  have hdigs1 : AllSmallDigsAt u1 p := fun k hk => by
    rw [hmem1 _ (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; right; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
    exact hdigs k hk
  have hst2a := symRun_reloc symSeg4P1Post indepSeg4P1Post hcP1Post u1 hu1pc (by simp [Result.obligs, symSeg4P1Post.res, Oblig.all])
  set u2 := symSeg4P1Post.res.st.toState u1 (symSeg4P1Post.res.pc.eval u1 + ((base + BitVec.ofNat 64 (4 * IDX_SEG4B)) - 0x1000#64)) with hu2
  have hreg2a : RegsPreserved [.x13, .x14] u1 u2 := SymState.regsPreserved presSeg4P1Post u1 _
  have hmem2a : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil rfl u1 _
  have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 772) := by
    simp only [hu2, SymState.toState_pc, symSeg4P1Post.res, E.eval]
    exact bv_reloc_off base (BitVec.ofNat 64 (4 * IDX_SEG4B)) _ _ (by decide)
  have hst2b := step_callAtT5 (cur := 772) (tgt := IDX_RADL) (by decide) (by decide) hcCallP u2 hu2pc
  set u2c := (u2.setReg .x30 (base + BitVec.ofNat 64 (4 * 773))).setPC (base + BitVec.ofNat 64 (4 * IDX_RADL)) with hu2c
  have hreg2b : RegsPreserved [.x30] u2 u2c := setPC_setReg_regsPreserved u2 .x30 _ _
  obtain ⟨u3, ls3, kP, cyP, hst2c, hkP, hcyP, hu3pc, hreg2c, hu3_12, hu3_13, hmem2c, hls3, hof3⟩ :=
    radLoop_run hlp p henc 35 143 0 (by decide) (by decide)
      (fun k hk => by simpa [Nat.zero_add] using radVal_path k (by omega))
      (List.replicate 38 0) u2c rfl
      ((hreg2b .x12 (by decide)).trans ((hreg2a .x12 (by decide)).trans hu1_12))
      (by rw [hreg2b .x13 (by decide)]; simp only [hu2, SymState.toState_getReg, symSeg4P1Post.res, RegFile.get, E.eval, BinOp.eval, hu1_13]; rfl)
      (by rw [hreg2b .x14 (by decide)]; simp only [hu2, SymState.toState_getReg, symSeg4P1Post.res, RegFile.get, E.eval, BinOp.eval])
      (fun i hi => by rw [hu2c, setPC_setReg_getMem, hmem2a]; exact hroute1 i hi)
      (fun k hk => by rw [hu2c, setPC_setReg_getMem, hmem2a]; exact hdigs1 k hk)
      ⟨hls1.1, hls1.2.1, fun i hi => by rw [hu2c, setPC_setReg_getMem, hmem2a]; exact hls1.2.2 i hi⟩
      (by rw [List.drop_eq_nil_of_le (by rw [smallRad_length]), List.drop_eq_nil_of_le (by rw [smallDigits_len])]; rfl)
  have hu3pc' : u3.pc = base + BitVec.ofNat 64 (4 * 773) := by
    rw [hu3pc, show u2c.getReg .x30 = base + BitVec.ofNat 64 (4 * 773) from
      setPC_setReg_getReg_eq u2 .x30 _ _ (by decide)]
    exact bv_ret_base_align hcCInitA (by decide) 773 (by decide)
  have hst3a1 := symRun_reloc symSeg4CInitA indepSeg4CInitA hcCInitA u3 hu3pc' (by simp [Result.obligs, symSeg4CInitA.res, Oblig.all])
  set u4a := symSeg4CInitA.res.st.toState u3 (symSeg4CInitA.res.pc.eval u3 + ((base + BitVec.ofNat 64 (4 * 773)) - 0x1000#64)) with hu4a
  have hreg3a1 : RegsPreserved [.x14, .x30] u3 u4a := SymState.regsPreserved presSeg4CInitA u3 _
  have hmem3a1 : ∀ a, u4a.getMem a = u3.getMem a := SymState.memEq_of_nil rfl u3 _
  have hu4apc : u4a.pc = base + BitVec.ofNat 64 (4 * 775) := by
    simp only [hu4a, SymState.toState_pc, symSeg4CInitA.res, E.eval]
    exact bv_reloc_off base (BitVec.ofNat 64 (4 * 773)) _ _ (by decide)
  have hst3aj := step_jumpAt (cur := 775) (tgt := IDX_SEG4C) (by decide) (by decide) hcJmp4C u4a hu4apc
  set u4b := u4a.setPC (base + BitVec.ofNat 64 (4 * IDX_SEG4C)) with hu4b
  have hst3a2 := symRun_reloc symSeg4CInitB indepSeg4CInitB hcCInitB u4b rfl (by simp [Result.obligs, symSeg4CInitB.res, Oblig.all])
  set u4 := symSeg4CInitB.res.st.toState u4b (symSeg4CInitB.res.pc.eval u4b + ((base + BitVec.ofNat 64 (4 * IDX_SEG4C)) - 0x1000#64)) with hu4
  have hreg3a2 : RegsPreserved [.x10] u4b u4 := SymState.regsPreserved presSeg4CInitB u4b _
  have hreg3a : RegsPreserved [.x10, .x14, .x30] u3 u4 :=
    (hreg3a1.trans (setPC_regsPreserved _ u4a _) (by decide) (fun _ h => h)).trans hreg3a2 (fun _ h => h) (by decide)
  have hmem3a : ∀ a, u4.getMem a = u3.getMem a := fun a => by
    rw [SymState.memEq_of_nil rfl u4b _ a, hu4b, MachineState.getMem_setPC, hmem3a1 a]
  have hu4b_14 : u4b.getReg .x14 = 66#64 := by
    rw [hu4b, MachineState.getReg_setPC]; simp only [hu4a, SymState.toState_getReg, symSeg4CInitA.res, RegFile.get, E.eval, BinOp.eval]
  have hu4b_30 : u4b.getReg .x30 = 135#64 := by
    rw [hu4b, MachineState.getReg_setPC]; simp only [hu4a, SymState.toState_getReg, symSeg4CInitA.res, RegFile.get, E.eval, BinOp.eval]
  have hu4pc : u4.pc = base + BitVec.ofNat 64 (4 * 3093) := by
    simp only [hu4, SymState.toState_pc, symSeg4CInitB.res, E.eval]
    exact bv_reloc_off base (BitVec.ofNat 64 (4 * IDX_SEG4C)) _ _ (by decide)
  have hst3a := (hst3a1.trans hst3aj).trans hst3a2
  have hmem23 : MemEqOutside [(0x1800, 0x1930)] u1 u3 := fun a ha => by
    rw [hmem2c a ha]; rw [hu2c, setPC_setReg_getMem]; exact hmem2a a
  have hdigs4 : AllSmallDigsAt u4 p := fun k hk => by
    rw [hmem3a, hmem23 _ (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; right; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
    exact hdigs1 k hk
  obtain ⟨u5, ls5, hst3b, hu5pc, hreg3b, hu5_12, hmem3b, hls5, hof5⟩ :=
    stage4_chains_loop_run hcCBody hcCCall hcCTail hlp p henc 65 (by decide) ls3 u4 hu4pc
      (by simp only [hu4, SymState.toState_getReg, symSeg4CInitB.res, RegFile.get, E.eval, BinOp.eval, hu4b_30]; decide)
      ((hreg3a .x12 (by decide)).trans hu3_12)
      ((hreg3a2 .x14 (by decide)).trans hu4b_14)
      ((hreg3a2 .x30 (by decide)).trans hu4b_30)
      hdigs4 ⟨hls3.1, hls3.2.1, fun i hi => by rw [hmem3a]; exact hls3.2.2 i hi⟩
      hof3
  have hst3j := step_jumpAt (cur := 3101) (tgt := IDX_SEG4E) (by decide) (by decide) hcJmp4E u5 hu5pc
  set u5j := u5.setPC (base + BitVec.ofNat 64 (4 * IDX_SEG4E)) with hu5j
  have hst4a := symRun_reloc symSeg4P2 indepSeg4P2 hcP2 u5j rfl (by simp [Result.obligs, symSeg4P2.res, Oblig.all])
  set u6 := symSeg4P2.res.st.toState u5j (symSeg4P2.res.pc.eval u5j + ((base + BitVec.ofNat 64 (4 * IDX_SEG4E)) - 0x1000#64)) with hu6
  have hreg4a : RegsPreserved [.x14] u5 u6 :=
    (setPC_regsPreserved _ u5 _).trans (SymState.regsPreserved presSeg4P2 u5j _) (fun _ h => h) (fun _ h => h)
  have hmem4a : ∀ a, u6.getMem a = u5.getMem a := fun a =>
    (SymState.memEq_of_nil rfl u5j _ a).trans (by rw [hu5j, MachineState.getMem_setPC])
  have hu6pc : u6.pc = base + BitVec.ofNat 64 (4 * 1433) := by
    simp only [hu6, SymState.toState_pc, symSeg4P2.res, E.eval]
    exact bv_reloc_off base (BitVec.ofNat 64 (4 * IDX_SEG4E)) _ _ (by decide)
  have hst4b := step_callAtT5 (cur := 1433) (tgt := IDX_RADL) (by decide) (by decide) hcCallH u6 hu6pc
  set u6c := (u6.setReg .x30 (base + BitVec.ofNat 64 (4 * 1434))).setPC (base + BitVec.ofNat 64 (4 * IDX_RADL)) with hu6c
  have hreg4b : RegsPreserved [.x30] u6 u6c := setPC_setReg_regsPreserved u6 .x30 _ _
  have hmem35 : MemEqOutside [(0x1800, 0x1930)] u1 u6c := fun a ha => by
    rw [hu6c, setPC_setReg_getMem, hmem4a, hmem3b a ha, hmem3a, hmem23 a ha]
  have hroute6c : RouteTabAt u6c := hroute1.frame hmem35 (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; left; decide)
  have hdigs6c : AllSmallDigsAt u6c p := fun k hk => by
    rw [hmem35 _ (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; right; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
    exact hdigs1 k hk
  obtain ⟨t0, lsF, kH, cyH, hst4c, hkH, hcyH, ht0pc, hreg4c, ht012, _, hmem4c, hlsF, hofF⟩ :=
    radLoop_run hlp p henc 10 0 36 (by decide) (by decide)
      (fun k hk => by simpa [Nat.zero_add] using radVal_hdr k (by omega))
      ls5 u6c rfl
      ((hreg4b .x12 (by decide)).trans ((hreg4a .x12 (by decide)).trans hu5_12))
      ((hreg4b .x13 (by decide)).trans ((hreg4a .x13 (by decide)).trans ((hreg3b .x13 (by decide)).trans ((hreg3a .x13 (by decide)).trans hu3_13))))
      (by rw [hreg4b .x14 (by decide)]; simp only [hu6, SymState.toState_getReg, symSeg4P2.res, RegFile.get, E.eval])
      hroute6c hdigs6c ⟨hls5.1, hls5.2.1, fun i hi => by rw [hu6c, setPC_setReg_getMem, hmem4a]; exact hls5.2.2 i hi⟩
      hof5
  have ht0pc' : t0.pc = base + BitVec.ofNat 64 (4 * 1434) := by
    rw [ht0pc, show u6c.getReg .x30 = base + BitVec.ofNat 64 (4 * 1434) from
      setPC_setReg_getReg_eq u6 .x30 _ _ (by decide)]
    exact bv_ret_base_align hcJmp5 (by decide) 1434 (by decide)
  have hst4j := step_jumpAt (cur := 1434) (tgt := IDX_SEG5) (by decide) (by decide) hcJmp5 t0 ht0pc'
  set t := t0.setPC (base + BitVec.ofNat 64 (4 * IDX_SEG5)) with ht
  have hreg_all : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x28, .x29, .x30, .x31] s t :=
    ((((((((hreg1.trans hreg2a (by decide) (by decide)).trans hreg2b (fun _ h => h) (by decide)).trans
      hreg2c (fun _ h => h) radLoop_clob_sub).trans hreg3a (fun _ h => h) (by decide)).trans
      hreg3b (fun _ h => h) (by decide)).trans hreg4a (fun _ h => h) (by decide)).trans
      hreg4b (fun _ h => h) (by decide)).trans hreg4c (fun _ h => h) radLoop_clob_sub).trans
      (setPC_regsPreserved _ t0 _) (fun _ h => h) (fun _ h => h)
  have hmem_all : MemEqOutside [(0x1800, 0x1930)] s t := fun a ha => by
    rw [ht, MachineState.getMem_setPC]; exact ((hmem1.trans hmem35).trans hmem4c) a ha
  have hci_c : symSeg4CInitA.res.cycles + 1 + symSeg4CInitB.res.cycles ≤ 12 := by decide
  refine ⟨t, lsF, 121 + 2 + 1 + kP + 4 + 356 * 66 + 1 + 1 + 1 + kH + 1, 121 + 2 + 1 + cyP + (symSeg4CInitA.res.cycles + 1 + symSeg4CInitB.res.cycles) + 473 * 66 + 1 + 1 + 1 + cyH + 1,
    Steps.of_eq ((((((((((hst1.trans hst2a).trans hst2b).trans hst2c).trans hst3a).trans hst3b).trans hst3j).trans hst4a).trans hst4b).trans hst4c).trans hst4j)
      (by simp [symSeg4P1Post.res, symSeg4CInitA.res, symSeg4CInitB.res, symSeg4P2.res])
      (by simp [symSeg4P1Post.res, symSeg4P2.res]),
    by omega, by omega, rfl, hreg_all,
    by rw [ht, MachineState.getReg_setPC, ht012], hmem_all,
    ⟨hlsF.1, hlsF.2.1, fun i hi => by rw [ht, MachineState.getMem_setPC]; exact hlsF.2.2 i hi⟩,
    by simpa only [List.drop_zero] using hofF⟩
theorem ofLimbs_append (a b : List Nat) :
    FracCodec.ofLimbs (a ++ b) = FracCodec.ofLimbs a + 2 ^ (32 * a.length) * FracCodec.ofLimbs b := by
  induction a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, FracCodec.ofLimbs_cons, List.length_cons, ih, Nat.mul_succ, pow_add]
    ring
shrincs_block symSeg5Init := symRun {} seg5_init 0x1000#64 6
private theorem indepSeg5Init : allPcIndep seg5_init = true := rfl
private theorem presSeg5Init : regFilePreserved [.x12, .x13, .x14] symSeg5Init.res.st.regs = true := rfl
shrincs_block symSeg5Body := symRun {} seg5_body 0x1000#64 8
private theorem indepSeg5Body : allPcIndep seg5_body = true := rfl
private theorem presSeg5Body : regFilePreserved [.x6, .x10, .x11] symSeg5Body.res.st.regs = true := rfl
shrincs_block symSeg5LTail := symRun {} seg5_ltail 0x1000#64 4
private theorem indepSeg5LTail : allPcIndep seg5_ltail = true := rfl
private theorem presSeg5LTail : regFilePreserved [.x13] symSeg5LTail.res.st.regs = true := rfl
shrincs_block symSeg5Mv := symRun {} seg5_mv 0x1000#64 2
private theorem indepSeg5Mv : allPcIndep seg5_mv = true := rfl
private theorem presSeg5Mv : regFilePreserved [.x12] symSeg5Mv.res.st.regs = true := rfl
shrincs_block symSeg5Last := symRun {} seg5_last 0x1000#64 10
private theorem indepSeg5Last : allPcIndep seg5_last = true := rfl
private theorem presSeg5Last : regFilePreserved [.x6, .x11, .x12] symSeg5Last.res.st.regs = true := rfl
shrincs_block symSeg5Flush := symRun {} seg5_flush 0x1000#64 4
private theorem indepSeg5Flush : allPcIndep seg5_flush = true := rfl
private theorem presSeg5Flush : regFilePreserved [] symSeg5Flush.res.st.regs = true := rfl
theorem decode_ret_ra : decodeInstruction W_RET_RA = some (.base (.JALR .x0 .x1 0#12)) := rfl
theorem step_ret_ra {im : Image} {pc : Word}
    (hc : CodeAt im pc [W_RET_RA]) (s : MachineState) (hpc : s.pc = pc) :
    Steps im s 1 1 (s.setPC (s.getReg .x1 &&& ~~~1#64)) := by
  have hf : fetch im s = some (.base (.JALR .x0 .x1 0#12)) := by
    rw [hc.fetch s hpc, decode_ret_ra]
  have hs : ordinaryStep s (.base (.JALR .x0 .x1 0#12)) =
      some (s.setPC (s.getReg .x1 &&& ~~~1#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr,
      MachineState.setReg, signExtend12]
  exact Steps.step hf hs (Steps.refl _)
private theorem limb_pair_toNat (l0 l1 : Nat) (h0 : l0 < 2 ^ 32) (h1 : l1 < 2 ^ 32) :
    (BitVec.ofNat 64 l0 ||| (BitVec.ofNat 64 l1 <<< 32)).toNat = l0 + l1 * 2 ^ 32 := by
  have hsh : BitVec.ofNat 64 l1 <<< 32 = BitVec.ofNat 64 (l1 * 2 ^ 32) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega), Nat.shiftLeft_eq,
        bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hsh, BitVec.toNat_or, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.add_comm, Nat.mul_comm l1 (2 ^ 32), Nat.testBit_two_pow_mul_add (a := l1) h0 i]
  by_cases hi : i < 32
  · have h1' : (2 ^ 32 * l1).testBit i = false := by
      have := Nat.testBit_two_pow_mul_add (a := l1) (b := 0) (i := 32) (by decide : 0 < 2 ^ 32) i
      simpa [hi] using this
    rw [if_pos hi, h1', Bool.or_false]
  · have h0' : l0.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le h0 (Nat.pow_le_pow_right (by decide) (by omega)))
    have h1' : (2 ^ 32 * l1).testBit i = l1.testBit (i - 32) := by
      have := Nat.testBit_two_pow_mul_add (a := l1) (b := 0) (i := 32) (by decide : 0 < 2 ^ 32) i
      simpa [hi] using this
    rw [if_neg hi, h0', h1', Bool.false_or]
private theorem ofLimbs_take_step3 (ls : List Nat) (hlen : ls.length = 38) (idx : Nat) (hidx : idx < 12) :
    FracCodec.ofLimbs (ls.take (3 * (idx + 1))) =
      FracCodec.ofLimbs (ls.take (3 * idx)) +
      2 ^ (96 * idx) * (ls.getD (3 * idx) 0 + ls.getD (3 * idx + 1) 0 * 2 ^ 32 + ls.getD (3 * idx + 2) 0 * 2 ^ 64) := by
  have hsplit : ls.take (3 * (idx + 1)) = ls.take (3 * idx) ++ [ls.getD (3 * idx) 0, ls.getD (3 * idx + 1) 0, ls.getD (3 * idx + 2) 0] := by
    apply List.ext_getElem
    · simp [List.length_take, hlen]; omega
    · intro i hi1 hi2
      have hlen0 : (ls.take (3 * idx)).length = 3 * idx := by simp [List.length_take, hlen]; omega
      by_cases hlt : i < 3 * idx
      · rw [List.getElem_append_left (by omega), List.getElem_take, List.getElem_take]
      · rw [List.getElem_append_right (by omega), List.getElem_take]
        have hi3 : i - 3 * idx < 3 := by simp [List.length_take, hlen] at hi1; omega
        have hgi : i = 3 * idx + (i - 3 * idx) := by omega
        set d := i - 3 * idx
        interval_cases d <;> simp [hlen0, List.getD_eq_getElem, hlen, show 3 * idx + 2 < 38 by omega,
          show 3 * idx + 1 < 38 by omega, show 3 * idx < 38 by omega, hgi]
  rw [hsplit, ofLimbs_append, show (ls.take (3 * idx)).length = 3 * idx by simp [List.length_take, hlen]; omega]
  simp only [FracCodec.ofLimbs, Nat.mul_zero, Nat.add_zero]
  have h96 : 32 * (3 * idx) = 96 * idx := by omega
  rw [h96]; ring
theorem stage5_loop_run {im : Image} {base : Word}
    (hcBody : CodeAt im (base + BitVec.ofNat 64 (4 * 4009)) seg5_body)
    (hcCall : CodeAt im (base + BitVec.ofNat 64 (4 * 4014)) [callAt 4014 IDX_EMIT_PAIR])
    (hcTail : CodeAt im (base + BitVec.ofNat 64 (4 * 4015)) seg5_ltail)
    (hlp : HelpersAt im base)
    (ls : List Nat) (N0 : Nat) :
    ∀ (rem idx : Nat) (_hsum : idx + (rem + 1) = 12) (s : MachineState),
      s.pc = base + BitVec.ofNat 64 (4 * 4009) →
      s.getReg .x12 = 32#64 →
      s.getReg .x13 = BitVec.ofNat 64 (0x1800 + 24 * idx) →
      s.getReg .x14 = 0x1920#64 →
      Limbs38At s ls →
      BitBuf s (OFF_SMALL + 96 * idx) (N0 + FracCodec.ofLimbs (ls.take (3 * idx)) * 2 ^ OFF_SMALL) →
      ∃ t k, k ≤ 27 * (rem + 1) ∧ Steps im s k k t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 4017) ∧
        RegsPreserved leafClob s t ∧
        t.getReg .x13 = 0x1920#64 ∧
        MemEqOutside [(80, 80 + S_BYTES)] s t ∧
        BitBuf t (OFF_SMALL + 1152) (N0 + FracCodec.ofLimbs (ls.take 36) * 2 ^ OFF_SMALL) := by
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  intro rem
  induction rem with
  | zero =>
    intro idx hsum s hpc hx12 hx13 hx14 hls hbuf
    have hidx : idx = 11 := by omega
    subst hidx
    have hwc := wire_consts
    have hoblB : symSeg5Body.res.obligs s := by
      simp only [Result.obligs, symSeg5Body.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hx13, BitVec.add_zero, and_true]
      refine ⟨?_, ?_, ?_⟩
      · rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add]; decide
      · rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]; decide
      · decide
    have hst1 := symRun_reloc symSeg5Body indepSeg5Body hcBody s hpc hoblB
    set u1 := symSeg5Body.res.st.toState s (symSeg5Body.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 4009)) - 0x1000#64)) with hu1
    have hreg1 : RegsPreserved [.x6, .x10, .x11] s u1 := SymState.regsPreserved presSeg5Body s _
    have hmem1 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
    have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 4014) := by
      simp only [hu1, SymState.toState_pc, symSeg5Body.res, E.eval]
      exact bv_reloc_off base (BitVec.ofNat 64 (4 * 4009)) _ _ (by decide)
    have hst2 := step_callAt (cur := 4014) (tgt := IDX_EMIT_PAIR) (by decide) (by decide) hcCall u1 hu1pc
    set u2 := (u1.setReg .x31 (base + BitVec.ofNat 64 (4 * 4015))).setPC (base + BitVec.ofNat 64 (4 * IDX_EMIT_PAIR)) with hu2
    have hreg2 : RegsPreserved [.x31] u1 u2 := setPC_setReg_regsPreserved u1 .x31 _ _
    set l0 := ls.getD 33 0; set l1 := ls.getD 34 0; set l2 := ls.getD 35 0
    have hl0 : l0 < 2 ^ 32 := by rw [show l0 = ls[33]'(by rw [hls.1]; decide) from List.getD_eq_getElem _ _ (by rw [hls.1]; decide)]; exact hls.2.1 _ (List.getElem_mem _)
    have hl1 : l1 < 2 ^ 32 := by rw [show l1 = ls[34]'(by rw [hls.1]; decide) from List.getD_eq_getElem _ _ (by rw [hls.1]; decide)]; exact hls.2.1 _ (List.getElem_mem _)
    have hl2 : l2 < 2 ^ 32 := by rw [show l2 = ls[35]'(by rw [hls.1]; decide) from List.getD_eq_getElem _ _ (by rw [hls.1]; decide)]; exact hls.2.1 _ (List.getElem_mem _)
    have hu2_10 : u2.getReg .x10 = BitVec.ofNat 64 l0 ||| (BitVec.ofNat 64 l1 <<< 32) := by
      rw [hreg2 .x10 (by decide)]
      simp only [hu1, SymState.toState_getReg, symSeg5Body.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hx13, BitVec.add_zero]
      rw [show BitVec.ofNat 64 (0x1800 + 24 * 11) + 8#64 = BitVec.ofNat 64 (0x1800 + 8 * 34) by decide,
          show BitVec.ofNat 64 (0x1800 + 24 * 11) = BitVec.ofNat 64 (0x1800 + 8 * 33) by decide,
          hls.2.2 33 (by decide), hls.2.2 34 (by decide)]; rfl
    have hu2_11 : u2.getReg .x11 = BitVec.ofNat 64 l2 := by
      rw [hreg2 .x11 (by decide)]
      simp only [hu1, SymState.toState_getReg, symSeg5Body.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hx13]
      rw [show BitVec.ofNat 64 (0x1800 + 24 * 11) + 16#64 = BitVec.ofNat 64 (0x1800 + 8 * 35) by decide,
          hls.2.2 35 (by decide)]
    have hu2_12 : u2.getReg .x12 = BitVec.ofNat 64 32 := by
      rw [hreg2 .x12 (by decide), hreg1 .x12 (by decide), hx12]
    have hbuf2 : BitBuf u2 (OFF_SMALL + 96 * 11) (N0 + FracCodec.ofLimbs (ls.take 33) * 2 ^ OFF_SMALL) :=
      hbuf.of_frame (rs := []) ((hreg2 .x15 (by decide)).trans (hreg1 .x15 (by decide)))
        ((hreg2 .x16 (by decide)).trans (hreg1 .x16 (by decide)))
        ((hreg2 .x17 (by decide)).trans (hreg1 .x17 (by decide)))
        (fun a _ => hmem1 a) (fun _ h => by cases h)
    obtain ⟨u3, ke, hke, hst3, hu3pc, hreg3, hmem3, hbuf3⟩ :=
      emit_pair_run hlp.emit64 hlp.emitJump hlp.emitVarHi hlp.emitVarLo hlp.emitRet u2 rfl
        (OFF_SMALL + 96 * 11) (N0 + FracCodec.ofLimbs (ls.take 33) * 2 ^ OFF_SMALL) 32 hbuf2
        (by decide) (by decide) (by omega)
        (BitVec.ofNat 64 l0 ||| (BitVec.ofNat 64 l1 <<< 32)) (BitVec.ofNat 64 l2)
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact hl2) hu2_10 hu2_11 hu2_12
    have hu3pc' : u3.pc = base + BitVec.ofNat 64 (4 * 4015) := by
      rw [hu3pc, show u2.getReg .x31 = base + BitVec.ofNat 64 (4 * 4015) from
        setPC_setReg_getReg_eq u1 .x31 _ _ (by decide)]
      exact bv_ret_base_align hcTail (by decide) 4015 (by decide)
    have hst4 := symRun_reloc symSeg5LTail indepSeg5LTail hcTail u3 hu3pc' (by simp [Result.obligs, symSeg5LTail.res, Oblig.all])
    set t := symSeg5LTail.res.st.toState u3 (symSeg5LTail.res.pc.eval u3 + ((base + BitVec.ofNat 64 (4 * 4015)) - 0x1000#64)) with ht
    have hreg4 : RegsPreserved [.x13] u3 t := SymState.regsPreserved presSeg5LTail u3 _
    have hmem4 : ∀ a, t.getMem a = u3.getMem a := SymState.memEq_of_nil rfl u3 _
    have hu3_13 : u3.getReg .x13 = BitVec.ofNat 64 (0x1800 + 24 * 11) := by
      rw [hreg3 .x13 (by decide), hreg2 .x13 (by decide), hreg1 .x13 (by decide), hx13]
    have hu3_14 : u3.getReg .x14 = 0x1920#64 := by
      rw [hreg3 .x14 (by decide), hreg2 .x14 (by decide), hreg1 .x14 (by decide), hx14]
    have hbuf_eq : N0 + FracCodec.ofLimbs (ls.take 33) * 2 ^ OFF_SMALL +
        ((BitVec.ofNat 64 l0 ||| (BitVec.ofNat 64 l1 <<< 32)).toNat + (BitVec.ofNat 64 l2).toNat * 2 ^ 64) * 2 ^ (OFF_SMALL + 96 * 11) =
        N0 + FracCodec.ofLimbs (ls.take 36) * 2 ^ OFF_SMALL := by
      rw [limb_pair_toNat l0 l1 hl0 hl1, bv_ofNat_toNat_of_lt (by omega : l2 < 2 ^ 64),
          show (36 : Nat) = 3 * (11 + 1) from rfl, ofLimbs_take_step3 ls hls.1 11 (by decide), pow_add]
      simp only [l0, l1, l2]; ring
    have hbufT : BitBuf t (OFF_SMALL + 1152) (N0 + FracCodec.ofLimbs (ls.take 36) * 2 ^ OFF_SMALL) := by
      rw [show OFF_SMALL + 1152 = OFF_SMALL + 96 * 11 + 64 + 32 by omega, ← hbuf_eq]
      exact hbuf3.of_frame (rs := []) (hreg4 .x15 (by decide)) (hreg4 .x16 (by decide)) (hreg4 .x17 (by decide))
        (fun a _ => hmem4 a) (fun _ h => by cases h)
    refine ⟨t, 5 + 1 + ke + 2, by omega,
      Steps.of_eq (((hst1.trans hst2).trans hst3).trans hst4)
        (by simp [symSeg5Body.res, symSeg5LTail.res]) (by simp [symSeg5Body.res, symSeg5LTail.res]),
      by simp only [ht, SymState.toState_pc, symSeg5LTail.res, E.eval, CmpOp.eval, BinOp.eval, hu3_13, hu3_14]
         exact bv_reloc_off base (BitVec.ofNat 64 (4 * 4015)) _ _ (by decide),
      ((hreg1.trans hreg2 (by decide) (by decide)).trans hreg3 (fun _ h => h) (by decide)).trans hreg4 (fun _ h => h) (by decide),
      by simp only [ht, SymState.toState_getReg, symSeg5LTail.res, RegFile.get, E.eval, BinOp.eval, hu3_13]; rfl,
      fun a ha => by rw [hmem4, hmem3 a ha]; rw [hu2, setPC_setReg_getMem]; exact hmem1 a, hbufT⟩
  | succ rem ih =>
    intro idx hsum s hpc hx12 hx13 hx14 hls hbuf
    have hidx : idx < 11 := by omega
    have hwc := wire_consts
    have hoblB : symSeg5Body.res.obligs s := by
      simp only [Result.obligs, symSeg5Body.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hx13, BitVec.add_zero, and_true]
      refine ⟨?_, ?_, ?_⟩
      · rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add]; apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
      · rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]; apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
      · apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
    have hst1 := symRun_reloc symSeg5Body indepSeg5Body hcBody s hpc hoblB
    set u1 := symSeg5Body.res.st.toState s (symSeg5Body.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 4009)) - 0x1000#64)) with hu1
    have hreg1 : RegsPreserved [.x6, .x10, .x11] s u1 := SymState.regsPreserved presSeg5Body s _
    have hmem1 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
    have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 4014) := by
      simp only [hu1, SymState.toState_pc, symSeg5Body.res, E.eval]
      exact bv_reloc_off base (BitVec.ofNat 64 (4 * 4009)) _ _ (by decide)
    have hst2 := step_callAt (cur := 4014) (tgt := IDX_EMIT_PAIR) (by decide) (by decide) hcCall u1 hu1pc
    set u2 := (u1.setReg .x31 (base + BitVec.ofNat 64 (4 * 4015))).setPC (base + BitVec.ofNat 64 (4 * IDX_EMIT_PAIR)) with hu2
    have hreg2 : RegsPreserved [.x31] u1 u2 := setPC_setReg_regsPreserved u1 .x31 _ _
    set l0 := ls.getD (3 * idx) 0; set l1 := ls.getD (3 * idx + 1) 0; set l2 := ls.getD (3 * idx + 2) 0
    have hl0 : l0 < 2 ^ 32 := by rw [show l0 = ls[3 * idx]'(by rw [hls.1]; omega) from List.getD_eq_getElem _ _ (by rw [hls.1]; omega)]; exact hls.2.1 _ (List.getElem_mem _)
    have hl1 : l1 < 2 ^ 32 := by rw [show l1 = ls[3 * idx + 1]'(by rw [hls.1]; omega) from List.getD_eq_getElem _ _ (by rw [hls.1]; omega)]; exact hls.2.1 _ (List.getElem_mem _)
    have hl2 : l2 < 2 ^ 32 := by rw [show l2 = ls[3 * idx + 2]'(by rw [hls.1]; omega) from List.getD_eq_getElem _ _ (by rw [hls.1]; omega)]; exact hls.2.1 _ (List.getElem_mem _)
    have hu2_10 : u2.getReg .x10 = BitVec.ofNat 64 l0 ||| (BitVec.ofNat 64 l1 <<< 32) := by
      rw [hreg2 .x10 (by decide)]
      simp only [hu1, SymState.toState_getReg, symSeg5Body.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hx13, BitVec.add_zero]
      rw [show BitVec.ofNat 64 (0x1800 + 24 * idx) + 8#64 = BitVec.ofNat 64 (0x1800 + 8 * (3 * idx + 1)) by
            rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega),
          show 0x1800 + 24 * idx = 0x1800 + 8 * (3 * idx) by omega,
          hls.2.2 (3 * idx) (by omega), hls.2.2 (3 * idx + 1) (by omega)]; rfl
    have hu2_11 : u2.getReg .x11 = BitVec.ofNat 64 l2 := by
      rw [hreg2 .x11 (by decide)]
      simp only [hu1, SymState.toState_getReg, symSeg5Body.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hx13]
      rw [show BitVec.ofNat 64 (0x1800 + 24 * idx) + 16#64 = BitVec.ofNat 64 (0x1800 + 8 * (3 * idx + 2)) by
            rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega),
          hls.2.2 (3 * idx + 2) (by omega)]
    have hu2_12 : u2.getReg .x12 = BitVec.ofNat 64 32 := by
      rw [hreg2 .x12 (by decide), hreg1 .x12 (by decide), hx12]
    have hbuf2 : BitBuf u2 (OFF_SMALL + 96 * idx) (N0 + FracCodec.ofLimbs (ls.take (3 * idx)) * 2 ^ OFF_SMALL) :=
      hbuf.of_frame (rs := []) ((hreg2 .x15 (by decide)).trans (hreg1 .x15 (by decide)))
        ((hreg2 .x16 (by decide)).trans (hreg1 .x16 (by decide)))
        ((hreg2 .x17 (by decide)).trans (hreg1 .x17 (by decide)))
        (fun a _ => hmem1 a) (fun _ h => by cases h)
    obtain ⟨u3, ke, hke, hst3, hu3pc, hreg3, hmem3, hbuf3⟩ :=
      emit_pair_run hlp.emit64 hlp.emitJump hlp.emitVarHi hlp.emitVarLo hlp.emitRet u2 rfl
        (OFF_SMALL + 96 * idx) (N0 + FracCodec.ofLimbs (ls.take (3 * idx)) * 2 ^ OFF_SMALL) 32 hbuf2
        (by decide) (by decide) (by omega)
        (BitVec.ofNat 64 l0 ||| (BitVec.ofNat 64 l1 <<< 32)) (BitVec.ofNat 64 l2)
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact hl2) hu2_10 hu2_11 hu2_12
    have hu3pc' : u3.pc = base + BitVec.ofNat 64 (4 * 4015) := by
      rw [hu3pc, show u2.getReg .x31 = base + BitVec.ofNat 64 (4 * 4015) from
        setPC_setReg_getReg_eq u1 .x31 _ _ (by decide)]
      exact bv_ret_base_align hcTail (by decide) 4015 (by decide)
    have hst4 := symRun_reloc symSeg5LTail indepSeg5LTail hcTail u3 hu3pc' (by simp [Result.obligs, symSeg5LTail.res, Oblig.all])
    set u4 := symSeg5LTail.res.st.toState u3 (symSeg5LTail.res.pc.eval u3 + ((base + BitVec.ofNat 64 (4 * 4015)) - 0x1000#64)) with hu4
    have hreg4 : RegsPreserved [.x13] u3 u4 := SymState.regsPreserved presSeg5LTail u3 _
    have hmem4 : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil rfl u3 _
    have hu3_13 : u3.getReg .x13 = BitVec.ofNat 64 (0x1800 + 24 * idx) := by
      rw [hreg3 .x13 (by decide), hreg2 .x13 (by decide), hreg1 .x13 (by decide), hx13]
    have hu3_14 : u3.getReg .x14 = 0x1920#64 := by
      rw [hreg3 .x14 (by decide), hreg2 .x14 (by decide), hreg1 .x14 (by decide), hx14]
    have hlt_u : BitVec.ult (BitVec.ofNat 64 (0x1800 + 24 * idx) + 24#64) 0x1920#64 = true := by
      rw [show (24#64 : Word) = BitVec.ofNat 64 24 from rfl, bv_ofNat_add, BitVec.ult,
          bv_ofNat_toNat_of_lt (by omega), show (0x1920#64 : Word).toNat = 0x1920 from rfl]; simp; omega
    have hu4pc : u4.pc = base + BitVec.ofNat 64 (4 * 4009) := by
      simp only [hu4, SymState.toState_pc, symSeg5LTail.res, E.eval, CmpOp.eval, BinOp.eval, hu3_13, hu3_14, hlt_u, ↓reduceIte]
      exact bv_reloc_off base (BitVec.ofNat 64 (4 * 4015)) _ _ (by decide)
    have hreg_step : RegsPreserved [.x5, .x6, .x10, .x11, .x13, .x15, .x16, .x17, .x31] s u4 :=
      ((hreg1.trans hreg2 (by decide) (by decide)).trans hreg3 (fun _ h => h) (by decide)).trans hreg4 (fun _ h => h) (by decide)
    have hmem_step : MemEqOutside [(80, 80 + S_BYTES)] s u4 := fun a ha => by
      rw [hmem4, hmem3 a ha]; rw [hu2, setPC_setReg_getMem]; exact hmem1 a
    have hls4 : Limbs38At u4 ls := ⟨hls.1, hls.2.1, fun i hi => by
      rw [hmem_step _ (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; right; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
      exact hls.2.2 i hi⟩
    have hbuf_eq : N0 + FracCodec.ofLimbs (ls.take (3 * idx)) * 2 ^ OFF_SMALL +
        ((BitVec.ofNat 64 l0 ||| (BitVec.ofNat 64 l1 <<< 32)).toNat + (BitVec.ofNat 64 l2).toNat * 2 ^ 64) * 2 ^ (OFF_SMALL + 96 * idx) =
        N0 + FracCodec.ofLimbs (ls.take (3 * (idx + 1))) * 2 ^ OFF_SMALL := by
      rw [limb_pair_toNat l0 l1 hl0 hl1, bv_ofNat_toNat_of_lt (by omega : l2 < 2 ^ 64),
          ofLimbs_take_step3 ls hls.1 idx (by omega), pow_add]
      simp only [l0, l1, l2]; ring
    have hbuf4 : BitBuf u4 (OFF_SMALL + 96 * (idx + 1)) (N0 + FracCodec.ofLimbs (ls.take (3 * (idx + 1))) * 2 ^ OFF_SMALL) := by
      rw [show OFF_SMALL + 96 * (idx + 1) = OFF_SMALL + 96 * idx + 64 + 32 by omega, ← hbuf_eq]
      exact hbuf3.of_frame (rs := []) (hreg4 .x15 (by decide)) (hreg4 .x16 (by decide)) (hreg4 .x17 (by decide))
        (fun a _ => hmem4 a) (fun _ h => by cases h)
    obtain ⟨t, kR, hkR, hstR, htpc, hregR, ht13, hmemR, hbufR⟩ :=
      ih (idx + 1) (by omega) u4 hu4pc
        ((hreg_step .x12 (by decide)).trans hx12)
        (by simp only [hu4, SymState.toState_getReg, symSeg5LTail.res, RegFile.get, E.eval, BinOp.eval, hu3_13]
            rw [show (24#64 : Word) = BitVec.ofNat 64 24 from rfl, bv_ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega))
        ((hreg_step .x14 (by decide)).trans hx14)
        hls4 hbuf4
    refine ⟨t, 5 + 1 + ke + 2 + kR, by omega,
      Steps.of_eq ((((hst1.trans hst2).trans hst3).trans hst4).trans hstR)
        (by simp [symSeg5Body.res, symSeg5LTail.res]) (by simp [symSeg5Body.res, symSeg5LTail.res]),
      htpc, (hreg_step.mono (by decide)).trans hregR (fun _ h => h) (fun _ h => h), ht13, hmem_step.trans hmemR, hbufR⟩
theorem readBuffer_of_words {t : MachineState} {p : ParsedSig} {N : Nat}
    (hwords : ∀ j < 345, t.getMem (BitVec.ofNat 64 (80 + 8 * j)) = BitVec.ofNat 64 (N / 2 ^ (64 * j)))
    (hbits : ∀ k < 8 * S_BYTES, N.testBit k = (encodeSig p).getLsbD k) :
    readBuffer t 80 S_BYTES = encodeSig p := by
  have hwc := wire_consts
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [readBuffer_getLsbD t 80 S_BYTES i hi]
  set wIdx := i / 64
  set bIdx := (i / 8) % 8
  set bitIdx := i % 8
  have hwIdx : wIdx < 345 := by omega
  have hbIdx : bIdx < 8 := Nat.mod_lt _ (by decide)
  have hbitIdx : bitIdx < 8 := Nat.mod_lt _ (by decide)
  have hgb := getByte_aligned_eq t 80#64 (by decide) wIdx bIdx hbIdx
    (by rw [show (80#64 : Word).toNat = 80 from rfl]; omega)
  have haddr : 80 + i / 8 = (80#64 : Word).toNat + (8 * wIdx + bIdx) := by
    rw [show (80#64 : Word).toNat = 80 from rfl]; omega
  rw [haddr, hgb, show (80#64 : Word) + BitVec.ofNat 64 (8 * wIdx) = BitVec.ofNat 64 (80 + 8 * wIdx) from by
    rw [show (80#64 : Word) = BitVec.ofNat 64 80 from rfl, bv_ofNat_add],
    hwords wIdx hwIdx, extractByte_getLsbD, decide_eq_true hbitIdx, Bool.true_and,
    BitVec.getLsbD_ofNat, decide_eq_true (by omega : bIdx * 8 + bitIdx < 64), Bool.true_and,
    Nat.testBit_div_two_pow, show bIdx * 8 + bitIdx + 64 * wIdx = i by omega]
  exact hbits i hi
theorem stage5_run {im : Image} {base : Word}
    (hc5A : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_SEG5)) seg5_head)
    (hc5B : CodeAt im (base + BitVec.ofNat 64 (4 * IDX_SEG5B)) seg5_tail) (hlp : HelpersAt im base)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * IDX_SEG5))
    (hx12 : s.getReg .x12 = 0x1a18#64)
    (p : ParsedSig) (henc : Encodable p)
    (ls : List Nat) (hls : Limbs38At s ls)
    (hof : FracCodec.ofLimbs ls = FracCodec.encode smallRad (smallDigits p))
    (N0 : Nat) (hbuf : BitBuf s OFF_SMALL N0)
    (hbits : ∀ k < OFF_SMALL, N0.testBit k = (encodeSig p).getLsbD k) :
    ∃ t k, k ≤ 500 ∧ Steps im s k k t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved leafClob s t ∧
      MemEqOutside [(80, 80 + S_BYTES)] s t ∧
      readBuffer t 80 S_BYTES = encodeSig p := by
  have hwc := wire_consts
  unfold seg5_head at hc5A
  obtain ⟨h12, hcJmp⟩ := CodeAt.split hc5A (len := 12) rfl
  obtain ⟨h11, hcMv⟩ := CodeAt.split h12 (len := 11) rfl
  obtain ⟨h9, hcLTail⟩ := CodeAt.split h11 (len := 9) rfl
  obtain ⟨h8, hcCallP⟩ := CodeAt.split h9 (len := 8) rfl
  obtain ⟨hcInit, hcBody⟩ := CodeAt.split h8 (len := 3) rfl
  unfold seg5_tail at hc5B
  obtain ⟨h5, hcRet⟩ := CodeAt.split hc5B (len := 7) rfl
  obtain ⟨h4, hcFlush⟩ := CodeAt.split h5 (len := 6) rfl
  obtain ⟨hcLast, hcCall⟩ := CodeAt.split h4 (len := 5) rfl
  have hst1 := symRun_reloc symSeg5Init indepSeg5Init hcInit s hpc
    (by simp [Result.obligs, symSeg5Init.res, Oblig.all])
  set u1 := symSeg5Init.res.st.toState s
    (symSeg5Init.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * IDX_SEG5)) - 0x1000#64)) with hu1
  have hreg1 : RegsPreserved [.x12, .x13, .x14] s u1 := SymState.regsPreserved presSeg5Init s _
  have hmem1 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 4009) := by
    simp only [hu1, SymState.toState_pc, symSeg5Init.res, E.eval]
    exact bv_reloc_off base (BitVec.ofNat 64 (4 * IDX_SEG5)) _ _ (by decide)
  obtain ⟨u2a, k2, hk2, hst2a, hu2apc, hreg2a, hu2a_13, hmem2a, hbuf2a⟩ :=
    stage5_loop_run hcBody hcCallP hcLTail hlp ls N0 11 0 rfl u1 hu1pc
      (by simp [hu1, symSeg5Init.res, RegFile.get, E.eval, BinOp.eval])
      (by simp [hu1, symSeg5Init.res, RegFile.get, E.eval, BinOp.eval, hx12])
      (by simp [hu1, symSeg5Init.res, RegFile.get, E.eval, BinOp.eval, hx12])
      ⟨hls.1, hls.2.1, fun i hi => by rw [hmem1]; exact hls.2.2 i hi⟩
      (by
        simpa using hbuf.of_frame (rs := []) (hreg1 .x15 (by decide)) (hreg1 .x16 (by decide))
          (hreg1 .x17 (by decide)) (fun a _ => hmem1 a) (fun _ h => by cases h))
  have hst2m := symRun_reloc symSeg5Mv indepSeg5Mv hcMv u2a hu2apc
    (by simp [Result.obligs, symSeg5Mv.res, Oblig.all])
  set u2 := symSeg5Mv.res.st.toState u2a
    (symSeg5Mv.res.pc.eval u2a + ((base + BitVec.ofNat 64 (4 * 4017)) - 0x1000#64)) with hu2
  have hreg2m : RegsPreserved [.x12] u2a u2 := SymState.regsPreserved presSeg5Mv u2a _
  have hmem2m : ∀ a, u2.getMem a = u2a.getMem a := SymState.memEq_of_nil rfl u2a _
  have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 4018) := by
    simp only [hu2, SymState.toState_pc, symSeg5Mv.res, E.eval]
    exact bv_reloc_off base (BitVec.ofNat 64 (4 * 4017)) _ _ (by decide)
  have hu2_12 : u2.getReg .x12 = 0x1920#64 := by
    simp only [hu2, SymState.toState_getReg, symSeg5Mv.res, RegFile.get, E.eval, BinOp.eval, hu2a_13, BitVec.add_zero]
  have hreg2 : RegsPreserved leafClob u1 u2 := hreg2a.trans hreg2m (fun _ h => h) (by decide)
  have hmem2 : MemEqOutside [(80, 80 + S_BYTES)] u1 u2 := fun a ha => (hmem2m a).trans (hmem2a a ha)
  have hbuf2 : BitBuf u2 (OFF_SMALL + 1152) (N0 + FracCodec.ofLimbs (ls.take 36) * 2 ^ OFF_SMALL) :=
    hbuf2a.of_frame (rs := []) (hreg2m .x15 (by decide)) (hreg2m .x16 (by decide)) (hreg2m .x17 (by decide))
      (fun a _ => hmem2m a) (fun _ h => by cases h)
  have hst2 := hst2a.trans hst2m
  have hst2j := step_jumpAt (cur := 4018) (tgt := IDX_SEG5B) (by decide) (by decide) hcJmp u2 hu2pc
  set u2j := u2.setPC (base + BitVec.ofNat 64 (4 * IDX_SEG5B)) with hu2j
  have hobl3 : symSeg5Last.res.obligs u2j := by
    simp only [Result.obligs, symSeg5Last.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      hu2j, MachineState.getReg_setPC, hu2_12, BitVec.add_zero, and_true]
    exact ⟨by decide, by decide⟩
  have hst3 := symRun_reloc symSeg5Last indepSeg5Last hcLast u2j rfl hobl3
  set u3 := symSeg5Last.res.st.toState u2j
    (symSeg5Last.res.pc.eval u2j + ((base + BitVec.ofNat 64 (4 * IDX_SEG5B)) - 0x1000#64)) with hu3
  have hreg3 : RegsPreserved [.x6, .x11, .x12] u2 u3 :=
    (setPC_regsPreserved _ u2 _).trans (SymState.regsPreserved presSeg5Last u2j _) (fun _ h => h) (fun _ h => h)
  have hmem3 : ∀ a, u3.getMem a = u2.getMem a := fun a =>
    (SymState.memEq_of_nil rfl u2j _ a).trans (by rw [hu2j, MachineState.getMem_setPC])
  have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 1215) := by
    simp only [hu3, SymState.toState_pc, symSeg5Last.res, E.eval]
    exact bv_reloc_off base (BitVec.ofNat 64 (4 * IDX_SEG5B)) _ _ (by decide)
  set l36 := ls.getD 36 0
  set l37 := ls.getD 37 0
  have hl36_lt : l36 < 2 ^ 32 := by
    rw [show l36 = ls[36]'(by rw [hls.1]; decide) from List.getD_eq_getElem _ _ (by rw [hls.1]; decide)]
    exact hls.2.1 _ (List.getElem_mem _)
  have hl37_lt : l37 < 2 ^ 32 := by
    rw [show l37 = ls[37]'(by rw [hls.1]; decide) from List.getD_eq_getElem _ _ (by rw [hls.1]; decide)]
    exact hls.2.1 _ (List.getElem_mem _)
  have hls_split : FracCodec.ofLimbs ls = FracCodec.ofLimbs (ls.take 36) + 2 ^ 1152 * (l36 + l37 * 2 ^ 32) := by
    have hfull : ls = ls.take 36 ++ [l36, l37] := by
      apply List.ext_getElem
      · simp [List.length_take, hls.1]
      · intro i hi1 hi2
        have hi38 : i < 38 := by rw [hls.1] at hi1; exact hi1
        by_cases h36 : i < 36
        · rw [List.getElem_append_left (by simp [List.length_take, hls.1]; omega), List.getElem_take]
        · rw [List.getElem_append_right (by simp [List.length_take, hls.1]; omega)]
          have hlen36 : (ls.take 36).length = 36 := by simp [List.length_take, hls.1]
          interval_cases i
          · simp [hlen36, l36, List.getD_eq_getElem, hls.1]
          · simp [hlen36, l37, List.getD_eq_getElem, hls.1]
    conv_lhs => rw [hfull]
    rw [ofLimbs_append, show (ls.take 36).length = 36 by simp [List.length_take, hls.1]]
    simp only [FracCodec.ofLimbs, Nat.mul_zero, Nat.add_zero]
    rw [Nat.mul_comm (2 ^ 32) l37]
  have hsmall_lt : FracCodec.ofLimbs ls < 2 ^ SMALL_BITS := by
    rw [hof]
    simpa only [List.drop_zero] using encode_drop_lt henc 0
  have hhi_lt52 : l36 + l37 * 2 ^ 32 < 2 ^ 52 := by
    have h1 : 2 ^ 1152 * (l36 + l37 * 2 ^ 32) < 2 ^ 1152 * 2 ^ 52 := by
      rw [← pow_add, show 1152 + 52 = SMALL_BITS by decide]
      exact lt_of_le_of_lt (Nat.le_add_left _ _) (hls_split ▸ hsmall_lt)
    exact Nat.lt_of_mul_lt_mul_left h1
  have hu2_36 : u2.getMem 0x1920#64 = BitVec.ofNat 64 l36 := by
    rw [hmem2 _ (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; right; decide), hmem1]
    exact hls.2.2 36 (by decide)
  have hu2_37 : u2.getMem (0x1920#64 + 8#64) = BitVec.ofNat 64 l37 := by
    rw [hmem2 _ (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; right; decide), hmem1]
    exact hls.2.2 37 (by decide)
  have hu3_11 : u3.getReg .x11 = BitVec.ofNat 64 (l36 + l37 * 2 ^ 32) := by
    simp only [hu3, SymState.toState_getReg, symSeg5Last.res, RegFile.get, E.eval, BinOp.eval,
      UnOp.eval, LoadKind.fromWord, hu2j, MachineState.getReg_setPC, MachineState.getMem_setPC, hu2_12, BitVec.add_zero, hu2_36, hu2_37,
      show (32#64 : Word).toNat % 64 = 32 from rfl]
    exact bv_or_shift_eq_add hl36_lt (by decide) (by
      have hmul : l37 * 2 ^ 32 < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_right hl37_lt (by decide)
      have h64 : (2 : Nat) ^ 32 * 2 ^ 32 = 2 ^ 64 := by decide
      omega)
  have hu3_12 : u3.getReg .x12 = BitVec.ofNat 64 52 := by
    simp [hu3, symSeg5Last.res, RegFile.get, E.eval]
  have hst4 := step_callVar (cur := 1215) (by decide) hcCall u3 hu3pc
  set u4 := (u3.setReg .x31 (base + BitVec.ofNat 64 (4 * 1216))).setPC
    (base + BitVec.ofNat 64 (4 * IDX_EMIT_VAR_ABS)) with hu4
  have hreg4 : RegsPreserved [.x31] u3 u4 :=
    (setReg_regsPreserved (by decide) u3 _).trans (setPC_regsPreserved _ _ _) (fun _ h => h) (fun _ h => h)
  have hbuf4 : BitBuf u4 (OFF_SMALL + 1152) (N0 + FracCodec.ofLimbs (ls.take 36) * 2 ^ OFF_SMALL) :=
    (hbuf2.of_frame (rs := []) (hreg3 .x15 (by decide)) (hreg3 .x16 (by decide)) (hreg3 .x17 (by decide))
      (fun a _ => hmem3 a) (fun _ h => by cases h)).of_frame (rs := [])
      (hreg4 .x15 (by decide)) (hreg4 .x16 (by decide)) (hreg4 .x17 (by decide))
      (fun _ _ => rfl) (fun _ h => by cases h)
  obtain ⟨u5, k5, hk5, hst5, hu5pc, hreg5, hmem5, hbuf5⟩ :=
    emit_var_run hlp.emitVarHi hlp.emitVarLo hlp.emitRet u4 rfl
      (OFF_SMALL + 1152) (N0 + FracCodec.ofLimbs (ls.take 36) * 2 ^ OFF_SMALL) 52 hbuf4
      (by decide) (by decide) (by omega)
      (BitVec.ofNat 64 (l36 + l37 * 2 ^ 32))
      (by rw [bv_ofNat_toNat_of_lt (lt_trans hhi_lt52 (by decide))]; exact hhi_lt52)
      (by rw [hreg4 .x11 (by decide), hu3_11])
      (by rw [hreg4 .x12 (by decide), hu3_12])
  have hu5pc' : u5.pc = base + BitVec.ofNat 64 (4 * 1216) := by
    rw [hu5pc, hu4, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
    exact bv_ret_base_align hcFlush (by decide) 1216 (by decide)
  set N_final := N0 + FracCodec.encode smallRad (smallDigits p) * 2 ^ OFF_SMALL
  have hNf_eq : N0 + FracCodec.ofLimbs (ls.take 36) * 2 ^ OFF_SMALL +
      (BitVec.ofNat 64 (l36 + l37 * 2 ^ 32)).toNat * 2 ^ (OFF_SMALL + 1152) = N_final := by
    rw [bv_ofNat_toNat_of_lt (lt_trans hhi_lt52 (by decide)),
      show N_final = N0 + FracCodec.ofLimbs ls * 2 ^ OFF_SMALL by rw [hof], hls_split,
      Nat.mul_comm (2 ^ 1152) (l36 + l37 * 2 ^ 32)]
    exact nat_append_pow_eq N0 (FracCodec.ofLimbs (ls.take 36)) (l36 + l37 * 2 ^ 32) OFF_SMALL 1152
  have hP22024 : OFF_SMALL + 1152 + 52 = 22024 := by omega
  rw [hP22024, hNf_eq] at hbuf5
  have hu5_15 : u5.getReg .x15 = 2832#64 := hbuf5.dst
  have hu5_16 : u5.getReg .x16 = BitVec.ofNat 64 (N_final / 2 ^ (64 * 344)) := by
    rw [hbuf5.acc, show 22024 / 64 = 344 from rfl]
  have hobl6 : symSeg5Flush.res.obligs u5 := by
    simp only [Result.obligs, symSeg5Flush.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      hu5_15, BitVec.add_zero, and_true]
    decide
  have hst6 := symRun_reloc symSeg5Flush indepSeg5Flush hcFlush u5 hu5pc' hobl6
  set u6 := symSeg5Flush.res.st.toState u5
    (symSeg5Flush.res.pc.eval u5 + ((base + BitVec.ofNat 64 (4 * 1216)) - 0x1000#64)) with hu6
  have hreg6 : RegsPreserved [] u5 u6 := SymState.regsPreserved presSeg5Flush u5 _
  have hu6pc : u6.pc = base + BitVec.ofNat 64 (4 * 1217) := by
    simp only [hu6, SymState.toState_pc, symSeg5Flush.res, E.eval]
    exact bv_reloc_off base (BitVec.ofNat 64 (4 * 1216)) _ _ (by decide)
  have hmem6 : MemEqOutside [(80, 80 + S_BYTES)] u5 u6 := by
    apply SymState.memEqOutside u5 _
    intro kv hkv a ha
    have h0 := ha (80, 80 + S_BYTES) (by simp)
    simp only [symSeg5Flush.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl
    intro heq; have := congrArg BitVec.toNat heq
    simp only [Addr.eval, E.eval, hu5_15, BitVec.add_zero, show (2832#64 : Word).toNat = 2832 from rfl] at this
    omega
  have hst7 := step_ret_ra hcRet u6 hu6pc
  set t := u6.setPC (u6.getReg .x1 &&& ~~~1#64) with ht
  have hreg_all : RegsPreserved leafClob s t :=
    (((((hreg1.trans hreg2 (by decide) (by decide)).trans hreg3 (fun _ h => h) (by decide)).trans
      hreg4 (fun _ h => h) (by decide)).trans hreg5 (fun _ h => h) (by decide)).trans
      hreg6 (fun _ h => h) (by decide)).trans (setPC_regsPreserved _ u6 _) (fun _ h => h) (fun _ h => h)
  have hwords : ∀ j < 345, t.getMem (BitVec.ofNat 64 (80 + 8 * j)) = BitVec.ofNat 64 (N_final / 2 ^ (64 * j)) := by
    intro j hj
    rw [ht, MachineState.getMem_setPC]
    by_cases h344 : j = 344
    · subst h344
      simp only [hu6, SymState.toState_getMem, symSeg5Flush.res, memEval, Addr.eval, E.eval,
        hu5_15, hu5_16, BitVec.add_zero]
      rfl
    · have hj344 : j < 344 := by omega
      have hne : BitVec.ofNat 64 (80 + 8 * j) ≠ 2832#64 := by
        intro heq; have := congrArg BitVec.toNat heq
        rw [bv_ofNat_toNat_of_lt (by omega), show (2832#64 : Word).toNat = 2832 from rfl] at this; omega
      simp only [hu6, SymState.toState_getMem, symSeg5Flush.res, memEval, Addr.eval, E.eval,
        hu5_15, BitVec.add_zero, hne, ↓reduceIte]
      exact hbuf5.words j hj344
  have hbits_final : ∀ k < 8 * S_BYTES, N_final.testBit k = (encodeSig p).getLsbD k := by
    intro k hk
    rw [testBit_append hbuf.lt]
    by_cases hk1 : k < OFF_SMALL
    · rw [if_pos hk1]; exact hbits k hk1
    · rw [if_neg hk1]
      unfold encodeSig
      rw [ofBits_getLsbD _ _ _ hk]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg hk1]
  have hmem_all : MemEqOutside [(80, 80 + S_BYTES)] s t := fun a ha => by
    rw [ht, MachineState.getMem_setPC, hmem6 a ha, hmem5 a ha, hu4, MachineState.getMem_setPC,
      MachineState.getMem_setReg, hmem3 a, hmem2 a ha, hmem1 a]
  have hu6_x1 : u6.getReg .x1 = s.getReg .x1 := by
    rw [hreg6 .x1 (by decide), hreg5 .x1 (by decide), hreg4 .x1 (by decide),
      hreg3 .x1 (by decide), hreg2 .x1 (by decide), hreg1 .x1 (by decide)]
  refine ⟨t, 3 + (k2 + 1) + 1 + 5 + 1 + k5 + 1 + 1, by omega,
    Steps.of_eq (((((((hst1.trans hst2).trans hst2j).trans hst3).trans hst4).trans hst5).trans hst6).trans hst7)
      (by simp [symSeg5Init.res, symSeg5Mv.res, symSeg5Last.res, symSeg5Flush.res])
      (by simp [symSeg5Init.res, symSeg5Mv.res, symSeg5Last.res, symSeg5Flush.res]),
    by rw [ht]; change u6.getReg .x1 &&& ~~~1#64 = _; rw [hu6_x1],
    hreg_all, hmem_all, readBuffer_of_words hwords hbits_final⟩
end RvsPackP
def packCode : List (BitVec 32) := RvsPackP.packCodeImpl
structure PackHolesAt (im : Image) : Prop where
  h1 : CodeAt im 0x4078#64 RvsPackP.packH1
  h2 : CodeAt im 0x1a70#64 RvsPackP.seg1
  h3 : CodeAt im 0x4c58#64 RvsPackP.seg0
  h4 : CodeAt im 0x4e38#64 RvsPackP.seg2_A
  h2b : CodeAt im 0x4e68#64 RvsPackP.seg2_B
  h5 : CodeAt im 0x25e0#64 RvsPackP.seg3_disp
  h6 : CodeAt im 0x1b28#64 RvsPackP.seg3_body
  h7 : CodeAt im 0x28ec#64 RvsPackP.seg4_zero_blk
  h4h : CodeAt im 0x1c08#64 RvsPackP.seg4_head
  h4e : CodeAt im 0x2660#64 RvsPackP.seg4_end3
  h8 : CodeAt im 0x44a4#64 RvsPackP.packH8
  h5a : CodeAt im 0x4e98#64 RvsPackP.seg5_head
  h9 : CodeAt im 0x22e8#64 RvsPackP.seg5_tail
  hRad : CodeAt im 0x1c20#64 RvsPackP.radLoopCode
theorem pack_run {im : Image}
    (h : CodeAt im 0x4050#64 packCode)
    (hh : PackHolesAt im)
    (hmul : CodeAt im 0x2de0#64 hlpMuladd)
    (hvar : CodeAt im 0x1e94#64 hlpEmitVar)
    (hdiv : CodeAt im 0x1994#64 CODE_divmod_128_64) : LeafSpec im 0x4c58#64 := by
  intro s p nds gd hpc henc hnds hpf _hro hroute hpm hdig hsp
  have hsp_lo : 0xf9ff10 ≤ (s.getReg .x2).toNat := by have := hsp.2.1; omega
  have hsp_hi : (s.getReg .x2).toNat ≤ 0xfa0000 := hsp.2.2
  have hwc : S_BYTES = 2753 ∧ OFF_CHAIN = 91 ∧ OFF_TOP = 16184 ∧ OFF_CARRY = 16264 ∧
      OFF_STREAM = 16684 ∧ OFF_SMALL = 20820 ∧ AUTH0_LO = 105 ∧ N_MERKLE = 36 ∧
      STREAM_BITS = 4136 := by decide
  have hc4H : CodeAt im (0x1000#64 + BitVec.ofNat 64 (4 * RvsPackP.IDX_SEG4B)) RvsPackP.seg4_head := hh.h4h
  have hc4C : CodeAt im (0x1000#64 + BitVec.ofNat 64 (4 * RvsPackP.IDX_SEG4C)) RvsPackP.seg4_rest := h
  have hc2B : CodeAt im (0x1000#64 + BitVec.ofNat 64 (4 * RvsPackP.IDX_SEG2B)) RvsPackP.seg2_B := hh.h2b
  have hc5A : CodeAt im (0x1000#64 + BitVec.ofNat 64 (4 * RvsPackP.IDX_SEG5)) RvsPackP.seg5_head := hh.h5a
  have hcRL : CodeAt im (0x1000#64 + BitVec.ofNat 64 (4 * RvsPackP.IDX_RADL)) RvsPackP.radLoopCode := hh.hRad
  have hc4E : CodeAt im (0x1000#64 + BitVec.ofNat 64 (4 * RvsPackP.IDX_SEG4E)) RvsPackP.seg4_end3 := hh.h4e
  have hc0 : CodeAt im (0x1000#64 + BitVec.ofNat 64 (4 * RvsPackP.IDX_SEG0)) RvsPackP.seg0 := hh.h3
  have hc1 : CodeAt im (0x1000#64 + BitVec.ofNat 64 (4 * RvsPackP.IDX_SEG1)) RvsPackP.seg1 := hh.h2
  have hc2A : CodeAt im (0x1000#64 + BitVec.ofNat 64 (4 * RvsPackP.IDX_SEG2)) RvsPackP.seg2_A := hh.h4
  have hc3A : CodeAt im (0x1000#64 + BitVec.ofNat 64 (4 * RvsPackP.IDX_SEG3)) RvsPackP.seg3_disp := hh.h5
  have hc3B : CodeAt im (0x1000#64 + BitVec.ofNat 64 (4 * RvsPackP.IDX_SEG3B)) RvsPackP.seg3_body := hh.h6
  have hc4A : CodeAt im (0x1000#64 + BitVec.ofNat 64 (4 * RvsPackP.IDX_SEG4)) RvsPackP.seg4_zero_blk := hh.h7
  have hc5B : CodeAt im (0x1000#64 + BitVec.ofNat 64 (4 * RvsPackP.IDX_SEG5B)) RvsPackP.seg5_tail := hh.h9
  have hlp : RvsPackP.HelpersAt im 0x1000#64 := RvsPackP.helpersAt_of_holes hh.h1 hh.h8 hcRL hmul hvar hdiv
  obtain ⟨s1, k0, hk0, hst0, hs1pc, hreg0, hs1_14, hmem0, hbuf1⟩ :=
    RvsPackP.stage0_run hc0 hlp s hpc p nds hpm
  have hpm1 : PackMem s1 p nds := by
    have hge : ∀ a : Word, 2833 ≤ a.toNat → s1.getMem a = s.getMem a := fun a ha =>
      hmem0 a (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; right; omega)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hge _ (by decide)]; exact hpm.r0
    · rw [hge _ (by decide)]; exact hpm.r1
    · intro l hl
      have ha : (ADDR_CTRS + BitVec.ofNat 64 (8 * l)).toNat = 0x1070 + 8 * l := by
        rw [show (ADDR_CTRS : Word) = BitVec.ofNat 64 0x1070 from rfl, bv_ofNat_add]
        exact bv_ofNat_toNat_of_lt (by omega)
      rw [hge _ (by omega)]; exact hpm.ctr l hl
    · exact ⟨by rw [hge _ (by decide)]; exact hpm.top.1,
        by rw [hge _ (by decide)]; exact hpm.top.2⟩
    · intro l hl
      have ha0 : (ADDR_CARRY + BitVec.ofNat 64 (16 * (l + 1))).toNat = 0x1090 + 16 * (l + 1) := by
        rw [show (ADDR_CARRY : Word) = BitVec.ofNat 64 0x1090 from rfl, bv_ofNat_add]
        exact bv_ofNat_toNat_of_lt (by omega)
      have ha8 : (ADDR_CARRY + BitVec.ofNat 64 (16 * (l + 1)) + 8#64).toNat = 0x1090 + 16 * (l + 1) + 8 := by
        rw [show (ADDR_CARRY : Word) = BitVec.ofNat 64 0x1090 from rfl,
          show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add, bv_ofNat_add]
        exact bv_ofNat_toNat_of_lt (by omega)
      exact ⟨by rw [hge _ (by omega)]; exact (hpm.carried l hl).1,
        by rw [hge _ (by omega)]; exact (hpm.carried l hl).2⟩
    · intro i hi
      have h0 := hpm.chains i hi
      have ha0 : (BitVec.ofNat 64 (slotA i)).toNat = slotA i := bv_ofNat_toNat_of_lt (by unfold slotA; omega)
      have ha8 : (BitVec.ofNat 64 (slotA i) + 8#64).toNat = slotA i + 8 := by
        rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
        exact bv_ofNat_toNat_of_lt (by unfold slotA; omega)
      have ha16 : (BitVec.ofNat 64 (slotA i) + 16#64).toNat = slotA i + 16 := by
        rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add]
        exact bv_ofNat_toNat_of_lt (by unfold slotA; omega)
      exact ⟨by rw [hge _ (by rw [ha0]; unfold slotA; omega)]; exact h0.1,
        by rw [hge _ (by rw [ha8]; unfold slotA; omega)]; exact h0.2.1,
        by rw [hge _ (by rw [ha16]; unfold slotA; omega)]; exact h0.2.2⟩
    · intro t ht
      have ha : (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (4 + t))).toNat = 0x1a20 + 8 * t := by
        rw [show (ADDR_SMALL_DIGS : Word) = BitVec.ofNat 64 0x1a00 from rfl, bv_ofNat_add,
          bv_ofNat_toNat_of_lt (by omega)]
        omega
      unfold NonceAt; rw [hge _ (by omega)]; exact hpm.nonce t ht
    · intro j hj
      have h0 := hpm.nodes j hj
      have ha0 : (BitVec.ofNat 64 (mnodeA j)).toNat = mnodeA j := bv_ofNat_toNat_of_lt (by unfold mnodeA; omega)
      have ha8 : (BitVec.ofNat 64 (mnodeA j) + 8#64).toNat = mnodeA j + 8 := by
        rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
        exact bv_ofNat_toNat_of_lt (by unfold mnodeA; omega)
      have ha16 : (BitVec.ofNat 64 (mnodeA j) + 16#64).toNat = mnodeA j + 16 := by
        rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add]
        exact bv_ofNat_toNat_of_lt (by unfold mnodeA; omega)
      exact ⟨by rw [hge _ (by rw [ha0]; unfold mnodeA; omega)]; exact h0.1,
        by rw [hge _ (by rw [ha8]; unfold mnodeA; omega)]; exact h0.2.1,
        by rw [hge _ (by rw [ha16]; unfold mnodeA; omega)]; exact h0.2.2⟩
  obtain ⟨s2, k1, N2, hk1, hst1, hs2pc, hreg1, hs2_13, hs2_14, hmem1, hbuf2, hbits2, hdigs_ch⟩ :=
    RvsPackP.stage1_run hc1 hlp s1 hs1pc p nds hpm1 hs1_14 hbuf1
  have htop2 : W2At s2 ADDR_CARRY p.authTopRem := by
    have h0 : ∀ a : Word, 2833 ≤ a.toNat → a.toNat < 0x1a70 → s2.getMem a = s1.getMem a := fun a hlo hhi =>
      hmem1 a (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> omega)
    exact ⟨by rw [h0 _ (by decide) (by decide)]; exact hpm1.top.1,
      by rw [h0 _ (by decide) (by decide)]; exact hpm1.top.2⟩
  have hcar2 : ∀ l < 4, W2At s2 (ADDR_CARRY + BitVec.ofNat 64 (16 * (l + 1))) (p.carried l) := by
    intro l hl
    have h0 : ∀ a : Word, 2833 ≤ a.toNat → a.toNat < 0x1a70 → s2.getMem a = s1.getMem a := fun a hlo hhi =>
      hmem1 a (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> omega)
    have ha0 : (ADDR_CARRY + BitVec.ofNat 64 (16 * (l + 1))).toNat = 0x1090 + 16 * (l + 1) := by
      rw [show (ADDR_CARRY : Word) = BitVec.ofNat 64 0x1090 from rfl, bv_ofNat_add]
      exact bv_ofNat_toNat_of_lt (by omega)
    have ha8 : (ADDR_CARRY + BitVec.ofNat 64 (16 * (l + 1)) + 8#64).toNat = 0x1090 + 16 * (l + 1) + 8 := by
      rw [show (ADDR_CARRY : Word) = BitVec.ofNat 64 0x1090 from rfl,
        show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add, bv_ofNat_add]
      exact bv_ofNat_toNat_of_lt (by omega)
    exact ⟨by rw [h0 _ (by omega) (by omega)]; exact (hpm1.carried l hl).1,
      by rw [h0 _ (by omega) (by omega)]; exact (hpm1.carried l hl).2⟩
  obtain ⟨s3, k2, N3, hk2, hst2, hs3pc, hreg2, hs3_13, hs3_14, hmem2, hbuf3, hbits3, hdig_top, hdig_car⟩ :=
    RvsPackP.stage2_run hc2A hc2B hlp s2 hs2pc p henc htop2 hcar2 hs2_13 hs2_14 N2 hbuf2 hbits2
  have hmem03 : MemEqOutside [(80, 80 + S_BYTES), (0x1a48, 0x1e98)] s s3 :=
    ((hmem0.mono (fun a ha r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact ha _ (by simp))).trans
      (hmem1.mono (fun a ha r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact ha _ (by simp)
        · have := ha (0x1a48, 0x1e98) (by simp); omega))).trans
      (hmem2.mono (fun a ha r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact ha _ (by simp)
        · have := ha (0x1a48, 0x1e98) (by simp); omega))
  have hdig3 : PackLeaves s3 gd := by
    have hpos : ∀ a : Word, 2833 ≤ a.toNat → a.toNat < 0x1a48 → s3.getMem a = s.getMem a := fun a hlo hhi =>
      hmem03 a (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> omega)
    constructor
    · intro l hl
      have ha : (ADDR_POS + BitVec.ofNat 64 (8 + 8 * l)).toNat = 0x10e0 + (8 + 8 * l) := by
        rw [show (ADDR_POS : Word) = BitVec.ofNat 64 0x10e0 from rfl, bv_ofNat_add]
        exact bv_ofNat_toNat_of_lt (by omega)
      rw [hpos _ (by omega) (by omega)]; exact hdig.leaf l hl
  have hnodes3 : ∀ j < 36, NodeAt s3 (BitVec.ofNat 64 (mnodeA j)) (nds.getD j 0) := by
    intro j hj
    have hge : ∀ a : Word, 0x1e98 ≤ a.toNat → s3.getMem a = s.getMem a := fun a ha =>
      hmem03 a (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> omega)
    have h0 := hpm.nodes j hj
    have ha0 : (BitVec.ofNat 64 (mnodeA j)).toNat = mnodeA j := bv_ofNat_toNat_of_lt (by unfold mnodeA; omega)
    have ha8 : (BitVec.ofNat 64 (mnodeA j) + 8#64).toNat = mnodeA j + 8 := by
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
      exact bv_ofNat_toNat_of_lt (by unfold mnodeA; omega)
    have ha16 : (BitVec.ofNat 64 (mnodeA j) + 16#64).toNat = mnodeA j + 16 := by
      rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add]
      exact bv_ofNat_toNat_of_lt (by unfold mnodeA; omega)
    exact ⟨by rw [hge _ (by rw [ha0]; unfold mnodeA; omega)]; exact h0.1,
      by rw [hge _ (by rw [ha8]; unfold mnodeA; omega)]; exact h0.2.1,
      by rw [hge _ (by rw [ha16]; unfold mnodeA; omega)]; exact h0.2.2⟩
  have hsp3 : SFit.stack s3 80 := by
    unfold SFit.stack at hsp ⊢
    rw [hreg2 .x2 (by decide), hreg1 .x2 (by decide), hreg0 .x2 (by decide)]; exact hsp
  have hstk3 : stk s3 80 = stk s 80 := by
    unfold stk; rw [hreg2 .x2 (by decide), hreg1 .x2 (by decide), hreg0 .x2 (by decide)]
  obtain ⟨s4, k3, cyc3, N4, hk3, hcyc3, hst3, hs4pc, hreg3, hs4_14, hmem3, hbuf4, hbits4, hdig_hi⟩ :=
    RvsPackP.stage3_run hc3A hc3B hlp s3 hs3pc p nds gd hnds hpf hdig3 (hroute.frame hmem03 (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega)) hnodes3 hs3_13 hs3_14 N3 hbuf3 hbits3 hsp3
  rw [hstk3] at hmem3
  have hdigs4 : RvsPackP.AllSmallDigsAt s4 p := by
    intro k hk
    have ha : (BitVec.ofNat 64 (0x1a20 + 8 * k)).toNat = 0x1a20 + 8 * k := bv_ofNat_toNat_of_lt (by omega)
    by_cases h5 : k < 5
    · rw [hmem3 _ (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> simp only [stk] <;> omega),
        hmem03 _ (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega)]
      have hn := hpm.nonce k h5
      unfold NonceAt at hn
      rw [show ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (4 + k)) = BitVec.ofNat 64 (0x1a20 + 8 * k) from by
        rw [show (ADDR_SMALL_DIGS : Word) = BitVec.ofNat 64 0x1a00 from rfl, bv_ofNat_add]; congr 1; omega] at hn
      rw [hn]
      apply congrArg (BitVec.ofNat 64)
      unfold ParsedSig.non smallDigits
      rw [dif_pos h5]
      interval_cases k <;> rfl
    · by_cases h10 : k < 10
      · rw [hmem3 _ (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> simp only [stk] <;> omega)]
        by_cases hk5 : k = 5
        · subst hk5; rw [hdig_top]; rfl
        · have hk6 : 6 ≤ k := by omega
          have hl : k - 6 < 4 := by omega
          have h := hdig_car (k - 6) hl
          rw [show 6 + (k - 6) = k by omega] at h
          rw [h]; apply congrArg (BitVec.ofNat 64)
          unfold ParsedSig.carried smallDigits
          rw [dif_pos hl]
          interval_cases k <;> rfl
      · by_cases h143 : k < 143
        · rw [hmem3 _ (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> simp only [stk] <;> omega),
            hmem2 _ (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega)]
          have h := hdigs_ch (k - 10) (by omega)
          rw [show 10 + (k - 10) = k by omega] at h
          rw [h]; apply congrArg (BitVec.ofNat 64)
          by_cases hk10 : k = 10
          · subst hk10; rfl
          · unfold smallDigits
            rw [List.getD_eq_getElem _ _ (by simp [N_CHAINS, N_MERKLE]; omega),
              List.getElem_append_left (by simp [N_CHAINS]; omega),
              List.getElem_append_right (by simp; omega)]
            simp [show 1 + (k - 11) = k - 10 by omega]
        · have hj : k - 143 < 36 := by omega
          have h := hdig_hi (k - 143) hj
          rw [show 143 + (k - 143) = k by omega] at h
          rw [h, dif_pos (by change k - 143 < 36; omega)]; apply congrArg (BitVec.ofNat 64)
          unfold smallDigits
          rw [List.getD_eq_getElem _ _ (by simp [N_CHAINS, N_MERKLE]; omega),
            List.getElem_append_right (by simp [N_CHAINS]; omega)]
          simp [N_CHAINS]
  have hroute4 : RouteTabAt s4 :=
    (hroute.frame hmem03 (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> left <;> decide)).frame
      hmem3 (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> left <;> simp only [stk] <;> omega)
  obtain ⟨s5, ls, k4, cy4, hst4, hk4, hcy4, hs5pc, hreg4, hs5_12, hmem4, hls5, hof5⟩ :=
    RvsPackP.stage4_run hc4A hc4H hc4C hc4E hlp s4 hs4pc p henc hs4_14 hroute4 hdigs4
  have hbuf5 : RvsPackP.BitBuf s5 OFF_SMALL N4 :=
    hbuf4.of_frame (hreg4 .x15 (by decide)) (hreg4 .x16 (by decide)) (hreg4 .x17 (by decide)) hmem4
      (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; left; omega)
  obtain ⟨t, k5, hk5, hst5, htpc, hreg5, hmem5, hread⟩ :=
    RvsPackP.stage5_run hc5A hc5B hlp s5 hs5pc hs5_12 p henc ls hls5 hof5 N4 hbuf5 hbits4
  have hreg05 : RegsPreserved leafClob s s5 :=
    (((hreg0.trans hreg1 (fun _ h => h) (fun _ h => h)).trans hreg2 (fun _ h => h) (fun _ h => h)).trans
      hreg3 (fun _ h => h) (fun _ h => h)).trans hreg4 (fun _ h => h) (by decide)
  have hreg_all : RegsPreserved callerClob s t :=
    (hreg05.trans hreg5 (fun _ h => h) (fun _ h => h)).mono (by decide)
  have htpc' : t.pc = s.getReg .x1 &&& ~~~1#64 := by
    rw [htpc, hreg05 .x1 (by decide)]
  have hmem_core : MemEqOutside [(80, 80 + S_BYTES), (0x1800, 0x1fd0), stk s 80] s t :=
    (((hmem03.mono (fun a ha r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact ha _ (by simp)
        · have := ha (0x1800, 0x1fd0) (by simp); omega)).trans
      (hmem3.mono (fun a ha r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact ha _ (by simp)
        · have := ha (0x1800, 0x1fd0) (by simp); omega
        · exact ha _ (by simp)))).trans
      (hmem4.mono (fun a ha r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        have := ha (0x1800, 0x1fd0) (by simp); omega))).trans
      (hmem5.mono (fun a ha r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact ha _ (by simp)))
  have hmem_final : MemEqOutside [(80, 80 + S_BYTES), (0x1800, 0x1fd0), (0x3600, 0x3810), stk s 80] s t :=
    hmem_core.mono (fun a ha r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact ha _ (by simp)
      · exact ha _ (by simp)
      · exact ha _ (by simp))
  exact ⟨t, k0 + k1 + k2 + k3 + k4 + k5, k0 + k1 + k2 + cyc3 + cy4 + k5,
    by omega, by omega,
    ((((hst0.trans hst1).trans hst2).trans hst3).trans hst4).trans hst5,
    ⟨htpc', hreg_all, hmem_final⟩, hread⟩
end ShrincsGolfCandidate.S2769.Machine
