import ShrincsGolfCandidate.Match.Machine.Iface
import ShrincsGolfCandidate.Match.Machine.Rod
import ShrincsGolfCandidate.Match.Machine.CodeWDigB
import ShrincsGolfCandidate.Match.SkelCodec

/-! # Digest routines and `unrank_cw` (sign and verify)

2,760: `check_hmsg` and `decode_hmsg_fields` are those of the weighted decoder (`CodeWDigA`, `CodeWDigB`); the digest in memory holds, for the
middle rounds, the number of the plain word (`CodeW.Dig.plainNo`), which `unrank_cw` unranks among the 2,762 words (`S2795.digitsOf`). -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds

set_option maxRecDepth 8000

/-- The constants of `check_hmsg` are rows 64 to 71 of the data section. -/
theorem constAt_of {s : MachineState} (hro : RodataAt s) : CodeW.Dig.M.ConstAt s := by
  have v : ∀ j < 8, roWords.getD (64 + j) 0 = ([HMSG_Q1 * HMSG_BASE, HMSG_Q2 * HMSG_MID, HMSG_BASE, HMSG_MID, HMSG_Q3, HMSG_K * HMSG_T, HMSG_T,
      HMSG_Q3 * HMSG_MID].map (BitVec.ofNat 64)).getD j 0 := by decide +kernel
  have g : ∀ j < 8, s.getMem (BitVec.ofNat 64 (0xfffc70 + 8 * j)) = roWords.getD (64 + j) 0 := fun j hj => by
    rw [← hro (64 + j) (by omega)]; congr 2; unfold RODATA_LO; omega
  exact ⟨(g 0 (by decide)).trans (v 0 (by decide)), (g 1 (by decide)).trans (v 1 (by decide)), (g 2 (by decide)).trans (v 2 (by decide)),
    (g 3 (by decide)).trans (v 3 (by decide)), (g 4 (by decide)).trans (v 4 (by decide)), (g 5 (by decide)).trans (v 5 (by decide)),
    (g 6 (by decide)).trans (v 6 (by decide)), (g 7 (by decide)).trans (v 7 (by decide))⟩

/-- The table of the decoder is in place at the start of the verifier. -/
theorem mt_words : ∀ i < 32, bytesToWordLE ((mtBytes.drop (8 * i)).take 8) = BitVec.ofNat 64 (CodeW.Dig.M.tabWord i) := by decide +kernel
theorem verify_midTab (msg : Message) (pk : PublicKey) (sig : Sig) : CodeW.Dig.M.MidTabAt (initialState vfSub .verify (msg, pk, sig)) := by
  intro i hi
  rw [verify_fold]
  have hl : (mtBytes ++ roBytes).length = 1680 := by rw [List.length_append, mt_len, ro_len]
  have e : (BitVec.ofNat 64 (0xfff970 + 8 * i)).toNat = 0xfff970 + 8 * i := bv_ofNat_toNat_of_lt (by omega)
  change (((((ShrincsGolfCandidate.S2795.Machine.RodInit.dataSt RO_MT (mtBytes ++ roBytes)).writeBytesAsWords (BitVec.ofNat 64 48) (bytes msg)).writeBytesAsWords (BitVec.ofNat 64 32) (bytes pk)).writeBytesAsWords
      (BitVec.ofNat 64 80) (bytes sig)).getMem (BitVec.ofNat 64 (0xfff970 + 8 * i)) = _)
  rw [ShrincsGolfCandidate.S2795.Machine.RodInit.load_ne _ 80 S_BYTES _ _ (ShrincsGolfCandidate.S2795.Machine.RodInit.len_bytes sig) (by decide) (.inr (by rw [e]; have : S_BYTES = 2760 := rfl; omega)),
    ShrincsGolfCandidate.S2795.Machine.RodInit.load_ne _ 32 16 _ _ (ShrincsGolfCandidate.S2795.Machine.RodInit.len_bytes pk) (by decide) (.inr (by rw [e]; omega)),
    ShrincsGolfCandidate.S2795.Machine.RodInit.load_ne _ 48 32 _ _ (ShrincsGolfCandidate.S2795.Machine.RodInit.len_bytes msg) (by decide) (.inr (by rw [e]; omega))]
  refine (ShrincsGolfCandidate.S2795.Machine.RodInit.load_word _ i RO_MT _ (by rw [hl]; decide) (by rw [hl]; omega)).trans ?_
  rw [List.drop_append_of_le_length (by rw [mt_len]; omega), List.take_append_of_le_length (by rw [List.length_drop, mt_len]; omega)]
  exact mt_words i hi

/-- `check_hmsg` decides `dgOK` and gives the carry and the leaves of layers 3 and 2. -/
theorem checkHmsg_spec {image : Image} {b : Word} (hc : CodeAt image b CODE_check_hmsg) (s : MachineState) (hpc : s.pc = b)
    (ans : BitVec 256) (hro : RodataAt s) (hout : HoutAt s ans) :
    ∃ t k cyc, k ≤ 51 ∧ cyc ≤ 73 ∧ Steps image s k cyc t ∧ Ret s t leafClob [] ∧
      match decodeHMsg ans with
      | none => t.getReg .x10 = 0#64
      | some (gd, carry) => t.getReg .x10 = 1#64 ∧ t.getReg .x11 = BitVec.ofNat 64 carry ∧ t.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val ∧
          t.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val := by
  obtain ⟨t, k, cyc, h1, h2, h3, h4, h5⟩ := CodeW.Dig.M.checkHmsg_run hc s hpc ans (constAt_of hro) hout
  refine ⟨t, k, cyc, h1, h2, h3, h4, ?_⟩
  rw [decodeHMsg_eq]
  rcases hd : CodeW.Dig.dec CodeW.Dig.ok60 ans with _ | ⟨g, c⟩ <;> rw [hd] at h5
  · exact h5
  · exact h5

/-- `decode_hmsg_fields`: the digest in memory, in the form of the weighted decoder. Needs the table of the decoder. -/
theorem decodeHmsgFields_spec {image : Image} {b : Word} (hc : CodeAt image b CODE_decode_hmsg_fields) (s : MachineState) (hpc : s.pc = b)
    (ans : BitVec 256) (gd : GoodDigest) (carry : Nat) (hout : HoutAt s ans) (hmt : CodeW.Dig.M.MidTabAt s) (hgd : decodeHMsg ans = some (gd, carry))
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val) (ha3 : s.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val) :
    ∃ t k cyc, k ≤ 500 ∧ cyc ≤ 600 ∧ Steps image s k cyc t ∧ Ret s t leafClob digestRange ∧ CodeW.Dig.M.DigestInMem t (goodEquiv60 gd) :=
  CodeW.Dig.M.decodeHmsgFields_run hc s hpc ans (goodEquiv60 gd) carry hout hmt (decodeHMsg_some.1 hgd) ha2 ha3

/-- `unrank_cw`: digits of word number `k` of round `r`. -/
theorem unrankCw_spec {image : Image} {b : Word} (hc : CodeAt image b CODE_unrank_cw) (s : MachineState) (hpc : s.pc = b) (r k : Nat)
    (hr : r < 15) (hk : k < S2795.roundN r) (hro : RodataAt s) (ha0 : s.getReg .x10 = BitVec.ofNat 64 r) (ha1 : s.getReg .x11 = BitVec.ofNat 64 k)
    (ha2 : s.getReg .x12 = ADDR_BGS_DIGS) :
    ∃ t n cyc, n ≤ 300 ∧ cyc ≤ 300 ∧ Steps image s n cyc t ∧ Ret s t leafClob [(0x1240, 0x1260)] ∧ FDigs t r (S2795.digitsOf r k) := by
  exact Dig.unrankCw_run hc s hpc r k hr hk hro ha0 ha1 ha2


theorem digMem_of {s : MachineState} {gd : GoodDigest} (h : CodeW.Dig.M.DigestInMem s (goodEquiv60 gd)) : DigMem s gd where
  pos := h.pos
  leaf l hl := by
    rw [show ADDR_POS + BitVec.ofNat 64 (8 + 8 * l) = BitVec.ofNat 64 (0x10e8 + 8 * l) by
      rw [show ADDR_POS = BitVec.ofNat 64 0x10e0 from rfl, BitVec.ofNat_add_ofNat]; congr 1; omega]
    exact h.leaf l hl
  own0 := h.own0
  uLog := h.uLog
  leaves r hr := by
    rw [show ADDR_LEAVES + BitVec.ofNat 64 (8 * r) = BitVec.ofNat 64 (0x1400 + 8 * r) by
      rw [show ADDR_LEAVES = BitVec.ofNat 64 0x1400 from rfl, BitVec.ofNat_add_ofNat]]
    exact h.leaves r hr
  owners r hr := by
    rw [show ADDR_OWNERS + BitVec.ofNat 64 (8 * r) = BitVec.ofNat 64 (0x1480 + 8 * r) by
      rw [show ADDR_OWNERS = BitVec.ofNat 64 0x1480 from rfl, BitVec.ofNat_add_ofNat]]
    exact h.owners r hr
  words r := by
    rw [show ADDR_BGS_RK + BitVec.ofNat 64 (8 * r.val) = BitVec.ofNat 64 (0x1500 + 8 * r.val) by
      rw [show ADDR_BGS_RK = BitVec.ofNat 64 0x1500 from rfl, BitVec.ofNat_add_ofNat]]
    exact h.words r

end ShrincsGolfCandidate.S2769.Machine
