import ShrincsGolfCandidate.Match.Machine.Iface
import ShrincsGolfCandidate.Match.Machine.Rod
import ShrincsGolfCandidate.Match.Machine.CodeWDigB
import ShrincsGolfCandidate.Match.SkelCodec

/-! # Digest routines and `unrank_cw` (sign and verify)

2,760: `check_hmsg` and `decode_hmsg_fields` are those of the weighted decoder (`CodeWDigA`, `CodeWDigB`); the digest in memory holds, for the
middle rounds, the number of the plain word (`CodeW.Dig.plainNo`), which `unrank_cw` unranks among the 2,762 words (`CodeW.plainDigitsOf`). -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolfCandidate.S2769.Machine.HybridSafe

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
theorem r0_words : ∀ i < 32, bytesToWordLE ((r0Bytes.drop (8 * i)).take 8) = BitVec.ofNat 64 (CodeW.Dig.M.r0TabWord i) := by decide +kernel
theorem r1_words : ∀ i < 32, bytesToWordLE ((r1Bytes.drop (8 * i)).take 8) = BitVec.ofNat 64 (CodeW.Dig.M.r1TabWord i) := by decide +kernel
theorem r14_words : ∀ i < 32, bytesToWordLE ((r14Bytes.drop (8 * i)).take 8) = BitVec.ofNat 64 (CodeW.Dig.M.r14TabWord i) := by decide +kernel
theorem mt_words : ∀ i < 32, bytesToWordLE ((mtBytes.drop (8 * i)).take 8) = BitVec.ofNat 64 (CodeW.Dig.M.tabWord i) := by decide +kernel
/-- `check_hmsg` decides `dgOK` and gives the carry and the leaves of layers 3 and 2. -/
theorem checkHmsg_spec {image : Image} {b : Word} (hc : CodeAt image b CODE_check_hmsg) (s : MachineState) (hpc : s.pc = b)
    (hgp : s.getReg .x3 = 0x1000#64) (htp : s.getReg .x4 = 0x1000000#64)
    (ans : BitVec 256) (hro : RodataAt s) (hout : HoutAt s ans) :
    ∃ t k cyc, k ≤ 51 ∧ cyc ≤ 64 ∧ Steps image s k cyc t ∧ Ret s t leafClob [] ∧
      match decodeHMsg ans with
      | none => t.getReg .x10 = 0#64
      | some (gd, carry) => t.getReg .x10 = 1#64 ∧ t.getReg .x11 = BitVec.ofNat 64 carry ∧ t.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val ∧
          t.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val := by
  obtain ⟨t, k, cyc, h1, h2, h3, h4, h5⟩ := CodeW.Dig.M.checkHmsg_run hc s hpc hgp htp ans (constAt_of hro) hout
  refine ⟨t, k, cyc, h1, h2, h3, h4, ?_⟩
  rw [decodeHMsg_eq]
  rcases hd : CodeW.Dig.dec CodeW.Dig.ok60 ans with _ | ⟨g, c⟩ <;> rw [hd] at h5
  · exact h5
  · exact h5

/-- `decode_hmsg_fields`: the digest in memory, in the form of the weighted decoder. Needs the table of the decoder. -/
theorem decodeHmsgFields_spec {image : Image} {b : Word} (hc : CodeAt image b CODE_decode_hmsg_fields) (s : MachineState) (hpc : s.pc = b)
    (hgp : s.getReg .x3 = 0x1000#64) (htp : s.getReg .x4 = 0x1000000#64)
    (ans : BitVec 256) (gd : GoodDigest) (carry : Nat) (hout : HoutAt s ans) (hmt : CodeW.Dig.M.MidTabAt s) (hgd : decodeHMsg ans = some (gd, carry))
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val) (ha3 : s.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val) :
    ∃ t k cyc, k ≤ 500 ∧ cyc ≤ 600 ∧ Steps image s k cyc t ∧ Ret s t leafClob digestRange ∧ CodeW.Dig.M.DigestInMem t (goodEquiv60 gd) :=
  CodeW.Dig.M.decodeHmsgFields_run hc s hpc hgp htp ans (goodEquiv60 gd) carry hout hmt (decodeHMsg_some.1 hgd) ha2 ha3

/-- `unrank_cw`: digits of word number `k` of round `r`. -/
theorem unrankCw_spec {image : Image} {b : Word} (hc : CodeAt image b CODE_unrank_cw) (s : MachineState) (hpc : s.pc = b) (htp : s.getReg .x4 = 0x1000000#64) (r k : Nat)
    (hr : r < 15) (hk : k < CodeW.plainN r) (hro : RodataAt s) (ha0 : s.getReg .x10 = BitVec.ofNat 64 r) (ha1 : s.getReg .x11 = BitVec.ofNat 64 k)
    (ha2 : s.getReg .x12 = ADDR_BGS_DIGS) :
    ∃ t n cyc, n ≤ 300 ∧ cyc ≤ 300 ∧ Steps image s n cyc t ∧ Ret s t leafClob [(0x1240, 0x1260)] ∧ FDigs t r (CodeW.plainDigitsOf r k) := by
  obtain ⟨t, n, cyc, hn, hcyc, st, rt, fd, -⟩ := Dig.unrankCw_run hc s hpc htp r k hr hk hro ha0 ha1 ha2
  exact ⟨t, n, cyc, hn, hcyc, st, rt, fd⟩

/-- `unrank_cw` does not write `a2`: it still holds the address of the digits on return. -/
theorem unrankCw_spec12 {image : Image} {b : Word} (hc : CodeAt image b CODE_unrank_cw) (s : MachineState) (hpc : s.pc = b) (htp : s.getReg .x4 = 0x1000000#64) (r k : Nat)
    (hr : r < 15) (hk : k < CodeW.plainN r) (hro : RodataAt s) (ha0 : s.getReg .x10 = BitVec.ofNat 64 r) (ha1 : s.getReg .x11 = BitVec.ofNat 64 k)
    (ha2 : s.getReg .x12 = ADDR_BGS_DIGS) :
    ∃ t n cyc, n ≤ 300 ∧ cyc ≤ 300 ∧ Steps image s n cyc t ∧ Ret s t leafClob [(0x1240, 0x1260)] ∧ FDigs t r (CodeW.plainDigitsOf r k) ∧
      t.getReg .x12 = ADDR_BGS_DIGS :=
  Dig.unrankCw_run hc s hpc htp r k hr hk hro ha0 ha1 ha2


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

theorem decodeHmsgFields_spec_psteps {image : Image} {P : Word → Prop} {b : Word} (hc : CodeAt image b CODE_decode_hmsg_fields)
    (hP : ∀ i < 100, P (b + BitVec.ofNat 64 (4 * i))) (s : MachineState) (hpc : s.pc = b)
    (hgp : s.getReg .x3 = 0x1000#64) (htp : s.getReg .x4 = 0x1000000#64)
    (ans : BitVec 256) (gd : GoodDigest) (carry : Nat) (hout : HoutAt s ans) (hmt : CodeW.Dig.M.MidTabAt s) (hgd : decodeHMsg ans = some (gd, carry))
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val) (ha3 : s.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val) :
    ∃ t k cyc, k ≤ 500 ∧ cyc ≤ 600 ∧ PSteps image P s k cyc t ∧ Ret s t leafClob digestRange ∧ CodeW.Dig.M.DigestInMem t (goodEquiv60 gd) :=
  CodeW.Dig.M.decodeHmsgFields_run_psteps hc hP s hpc hgp htp ans (goodEquiv60 gd) carry hout hmt (decodeHMsg_some.1 hgd) ha2 ha3

theorem unrankCw_spec_psteps {image : Image} {P : Word → Prop} {b : Word} (hc : CodeAt image b CODE_unrank_cw)
    (hP : ∀ i < 25, P (b + BitVec.ofNat 64 (4 * i))) (s : MachineState) (hpc : s.pc = b) (htp : s.getReg .x4 = 0x1000000#64) (r k : Nat)
    (hr : r < 15) (hk : k < CodeW.plainN r) (hro : RodataAt s) (ha0 : s.getReg .x10 = BitVec.ofNat 64 r) (ha1 : s.getReg .x11 = BitVec.ofNat 64 k)
    (ha2 : s.getReg .x12 = ADDR_BGS_DIGS) :
    ∃ t n cyc, n ≤ 300 ∧ cyc ≤ 300 ∧ PSteps image P s n cyc t ∧ Ret s t leafClob [(0x1240, 0x1260)] ∧ FDigs t r (CodeW.plainDigitsOf r k) := by
  obtain ⟨t, n, cyc, hn, hcyc, st, rt, fd, -⟩ := Dig.unrankCw_run_psteps hc hP s hpc htp r k hr hk hro ha0 ha1 ha2
  exact ⟨t, n, cyc, hn, hcyc, st, rt, fd⟩

theorem unrankCw_spec12_psteps {image : Image} {P : Word → Prop} {b : Word} (hc : CodeAt image b CODE_unrank_cw)
    (hP : ∀ i < 25, P (b + BitVec.ofNat 64 (4 * i))) (s : MachineState) (hpc : s.pc = b) (htp : s.getReg .x4 = 0x1000000#64) (r k : Nat)
    (hr : r < 15) (hk : k < CodeW.plainN r) (hro : RodataAt s) (ha0 : s.getReg .x10 = BitVec.ofNat 64 r) (ha1 : s.getReg .x11 = BitVec.ofNat 64 k)
    (ha2 : s.getReg .x12 = ADDR_BGS_DIGS) :
    ∃ t n cyc, n ≤ 300 ∧ cyc ≤ 300 ∧ PSteps image P s n cyc t ∧ Ret s t leafClob [(0x1240, 0x1260)] ∧ FDigs t r (CodeW.plainDigitsOf r k) ∧
      t.getReg .x12 = ADDR_BGS_DIGS :=
  Dig.unrankCw_run_psteps hc hP s hpc htp r k hr hk hro ha0 ha1 ha2

/-- `check_hmsgV` decides `dgOK`; a failing test goes on at `b + 0xfffffffffffffd6c#64`. -/
theorem checkHmsgV_spec {image : Image} {b : Word} (hc : CodeAt image b CodeW.Dig.M.CODE_check_hmsgV) (s : MachineState) (hpc : s.pc = b)
    (hgp : s.getReg .x3 = 0x1000#64) (htp : s.getReg .x4 = 0x1000000#64)
    (ans : BitVec 256) (hro : RodataAt s) (hout : HoutAt s ans) :
    ∃ t k cyc, k ≤ 50 ∧ cyc ≤ 63 ∧ Steps image s k cyc t ∧ RegsPreserved leafClob s t ∧ MemEqOutside [] s t ∧
      match decodeHMsg ans with
      | none => t.pc = b + 0xfffffffffffffd6c#64
      | some (gd, carry) => t.pc = b + BitVec.ofNat 64 (4 * 40) ∧ t.getReg .x11 = BitVec.ofNat 64 carry ∧ t.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val ∧
          t.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val := by
  obtain ⟨t, k, cyc, h1, h2, h3, h4, h5, h6⟩ := CodeW.Dig.M.checkHmsgV_run hc s hpc hgp htp ans (constAt_of hro) hout
  refine ⟨t, k, cyc, h1, h2, h3, h4, h5, ?_⟩
  rw [decodeHMsg_eq]
  rcases hd : CodeW.Dig.dec CodeW.Dig.ok60 ans with _ | ⟨g, c⟩ <;> rw [hd] at h6
  · exact h6
  · exact h6

/-- `check_hmsgS` decides `dgOK`; a failing test goes on at `b + 0xe8#64`. -/
theorem checkHmsgS_spec {image : Image} {b : Word} (hc : CodeAt image b CodeW.Dig.M.CODE_check_hmsgS) (s : MachineState) (hpc : s.pc = b)
    (hgp : s.getReg .x3 = 0x1000#64) (htp : s.getReg .x4 = 0x1000000#64)
    (ans : BitVec 256) (hro : RodataAt s) (hout : HoutAt s ans) :
    ∃ t k cyc, k ≤ 50 ∧ cyc ≤ 63 ∧ Steps image s k cyc t ∧ RegsPreserved leafClob s t ∧ MemEqOutside [] s t ∧
      match decodeHMsg ans with
      | none => t.pc = b + 0xe8#64
      | some (gd, carry) => t.pc = b + BitVec.ofNat 64 (4 * 41) ∧ t.getReg .x10 = 1#64 ∧ t.getReg .x11 = BitVec.ofNat 64 carry ∧ t.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val ∧
          t.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val := by
  obtain ⟨t, k, cyc, h1, h2, h3, h4, h5, h6⟩ := CodeW.Dig.M.checkHmsgS_run hc s hpc hgp htp ans (constAt_of hro) hout
  refine ⟨t, k, cyc, h1, h2, h3, h4, h5, ?_⟩
  rw [decodeHMsg_eq]
  rcases hd : CodeW.Dig.dec CodeW.Dig.ok60 ans with _ | ⟨g, c⟩ <;> rw [hd] at h6
  · exact h6
  · exact h6

theorem checkHmsg_specI {image : Image} {b : Word} (hc : CodeAt image b CodeW.Dig.M.CODE_check_hmsgI) (s : MachineState) (hpc : s.pc = b)
    (hgp : s.getReg .x3 = 0x1000#64) (htp : s.getReg .x4 = 0x1000000#64) (ans : BitVec 256) (hro : RodataAt s) (hout : HoutAt s ans) :
    ∃ t k cyc, k ≤ 50 ∧ cyc ≤ 63 ∧ Steps image s k cyc t ∧ (t.pc = b + BitVec.ofNat 64 (4 * 42) ∧ RegsPreserved leafClob s t ∧ MemEqOutside [] s t) ∧
      match decodeHMsg ans with
      | none => t.getReg .x10 = 0#64
      | some (gd, carry) => t.getReg .x10 = 1#64 ∧ t.getReg .x11 = BitVec.ofNat 64 carry ∧ t.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val ∧
          t.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val := by
  obtain ⟨t, k, cyc, hk, hcyc, st, rt, hr⟩ := CodeW.Dig.M.checkHmsg_runI hc s hpc hgp htp ans (constAt_of hro) hout
  refine ⟨t, k, cyc, hk, hcyc, st, rt, ?_⟩
  rw [decodeHMsg_eq]
  rcases hd : CodeW.Dig.dec CodeW.Dig.ok60 ans with _ | ⟨g, c⟩ <;> rw [hd] at hr
  · exact hr
  · exact hr

theorem decodeHmsgFields_specI {image : Image} {b : Word} (hc : CodeAt image b CodeW.Dig.M.CODE_decode_hmsg_fieldsI) (s : MachineState) (hpc : s.pc = b)
    (hgp : s.getReg .x3 = 0x1000#64) (htp : s.getReg .x4 = 0x1000000#64)
    (ans : BitVec 256) (gd : GoodDigest) (carry : Nat) (hout : HoutAt s ans) (hmt : CodeW.Dig.M.MidTabAt s) (hgd : decodeHMsg ans = some (gd, carry))
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val) (ha3 : s.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val) :
    ∃ t k cyc, k ≤ 499 ∧ cyc ≤ 599 ∧ Steps image s k cyc t ∧ (t.pc = b + BitVec.ofNat 64 (4 * 99) ∧ RegsPreserved leafClob s t ∧ MemEqOutside digestRange s t) ∧ CodeW.Dig.M.DigestInMem t (goodEquiv60 gd) :=
  CodeW.Dig.M.decodeHmsgFields_runI hc s hpc hgp htp ans (goodEquiv60 gd) carry hout hmt (decodeHMsg_some.1 hgd) ha2 ha3

theorem unrankCw_specI {image : Image} {b : Word} (hc : CodeAt image b Dig.CODE_unrank_cwI) (s : MachineState) (hpc : s.pc = b) (htp : s.getReg .x4 = 0x1000000#64) (r k : Nat)
    (hr : r < 15) (hk : k < CodeW.plainN r) (hro : RodataAt s) (ha0 : s.getReg .x10 = BitVec.ofNat 64 r) (ha1 : s.getReg .x11 = BitVec.ofNat 64 k)
    (ha2 : s.getReg .x12 = ADDR_BGS_DIGS) :
    ∃ t n cyc, n ≤ 299 ∧ cyc ≤ 299 ∧ Steps image s n cyc t ∧ (t.pc = b + BitVec.ofNat 64 (4 * 24) ∧ RegsPreserved leafClob s t ∧ MemEqOutside [(0x1240, 0x1260)] s t) ∧ FDigs t r (CodeW.plainDigitsOf r k) := by
  obtain ⟨t, n, cyc, hn, hcyc, st, rt, fd, -⟩ := Dig.unrankCw_runI hc s hpc htp r k hr hk hro ha0 ha1 ha2
  exact ⟨t, n, cyc, hn, hcyc, st, rt, fd⟩

theorem unrankCw_spec12I {image : Image} {b : Word} (hc : CodeAt image b Dig.CODE_unrank_cwI) (s : MachineState) (hpc : s.pc = b) (htp : s.getReg .x4 = 0x1000000#64) (r k : Nat)
    (hr : r < 15) (hk : k < CodeW.plainN r) (hro : RodataAt s) (ha0 : s.getReg .x10 = BitVec.ofNat 64 r) (ha1 : s.getReg .x11 = BitVec.ofNat 64 k)
    (ha2 : s.getReg .x12 = ADDR_BGS_DIGS) :
    ∃ t n cyc, n ≤ 299 ∧ cyc ≤ 299 ∧ Steps image s n cyc t ∧ (t.pc = b + BitVec.ofNat 64 (4 * 24) ∧ RegsPreserved leafClob s t ∧ MemEqOutside [(0x1240, 0x1260)] s t) ∧ FDigs t r (CodeW.plainDigitsOf r k) ∧
      t.getReg .x12 = ADDR_BGS_DIGS :=
  Dig.unrankCw_runI hc s hpc htp r k hr hk hro ha0 ha1 ha2

end ShrincsGolfCandidate.S2769.Machine


