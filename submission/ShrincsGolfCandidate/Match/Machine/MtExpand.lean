import ShrincsGolfCandidate.Match.Machine.MtEvents

/-! Shared native table expansion and boot handoffs. -/

namespace ShrincsGolfCandidate.S2769.Machine.MtExpand

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2769.Machine
open ShrincsGolfCandidate.S2769.Machine.NibbleTail ShrincsGolfCandidate.S2769.Machine.R14Event

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

def initWords : List (BitVec 32) := [0x01000237#32, 0x00ffe1b7#32, 0x4f018313#32, 0x00400f93#32, 0x00100893#32]
private def eventInitCode : List (BitVec 32) := [0x0bb30e93#32, 0x08010513#32]
def bodyWords : List (BitVec 32) := eventInitCode ++ tableEntryCode ++ tableSetupCode ++ tableCode ++ tableEndCode
def words : List (BitVec 32) := initWords ++ bodyWords

shrincs_block symInit := symRun {} initWords 0x1000#64 6
shrincs_block initEvents := symRun {} eventInitCode 0x1000#64 4

private theorem indInit : allPcIndep initWords = true := rfl
private theorem presInit : regFilePreserved [.x3, .x6, .x4, .x17, .x31] symInit.res.st.regs = true := rfl
private abbrev clobAll : List Reg := [.x2, .x5, .x6, .x7, .x10, .x28, .x29, .x30, .x31]

private abbrev PackedAt (s : MachineState) (src : Nat) : Prop :=
  ∀ i < 142, s.getByte (BitVec.ofNat 64 (src + i)) = mtPacked.getD i 0#8

private abbrev TableAt (s : MachineState) (base : Nat) (bs : List Byte) : Prop :=
  ∀ k < 32, s.getMem (BitVec.ofNat 64 (base + 8 * k)) = bytesToWordLE ((bs.drop (8 * k)).take 8)

private def MatchesTable (base off : Nat) (bs : List Byte) : Prop :=
  ∀ k : Fin 32, ∀ b : Fin 8, tableCell (fun i => mtPacked.getD (off + i) 0#8) base k b =
    extractByte (bytesToWordLE ((bs.drop (8 * k.val)).take 8)) b

private theorem packedEvents :
    ∀ i : Fin 14, mtPacked.getD (128 + i.val) 0#8 = eventData.getD i 0#8 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem tableConstants :
    MatchesTable 0xffe4f0 0 r0Bytes ∧ MatchesTable 0xffe5f0 32 r1Bytes ∧
    MatchesTable 0xffe6f0 64 r14Bytes ∧ MatchesTable 0xfff970 96 mtBytes := by
  unfold MatchesTable
  decide +kernel

private def nextBase (base k : Nat) : Nat := if k = 2 then 0xfff970 else base + 256
private def oneCycles (base k : Nat) : Nat := entryCycles k + 2 + tableCycles base 0 32 + 2

private theorem keepPacked {s t : MachineState} {src base : Nat} (hs : src + 142 ≤ MEMORY_BYTES)
    (hbase : base + 256 ≤ src) (hal : base % 8 = 0)
    (hm : ∀ a : Word, a.toNat < base ∨ base + 256 ≤ a.toNat → t.getMem a = s.getMem a)
    (hd : PackedAt s src) : PackedAt t src := by
  intro i hi
  rw [← hd i hi]
  unfold MachineState.getByte
  rw [hm]
  right
  have ha := bv_ofNat_toNat_of_lt (n := src + i) (by unfold MEMORY_BYTES at hs; omega)
  rw [alignToDword_toNat, ha]
  omega

private theorem keepTable {s t : MachineState} {base fresh : Nat} {bs : List Byte}
    (hb : base + 256 ≤ MEMORY_BYTES)
    (disjoint : base + 256 ≤ fresh ∨ fresh + 256 ≤ base)
    (hm : ∀ a : Word, a.toNat < fresh ∨ fresh + 256 ≤ a.toNat → t.getMem a = s.getMem a)
    (hd : TableAt s base bs) : TableAt t base bs := by
  intro j hj
  rw [hm, hd j hj]
  rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hb; omega)]
  omega

private theorem runOne {img : Image} {R : Word} (hcode : CodeAt img R bodyWords)
    (s : MachineState) (hpc : s.pc = R + 8#64) (src base off k : Nat) (bs : List Byte)
    (hblo : VM_HI ≤ base) (hs : src + 142 ≤ MEMORY_BYTES) (hoff : off + 32 ≤ 142) (hbase : base + 256 ≤ src)
    (hal : base % 8 = 0) (hsent : eventAddr 7 < base ∨ base + 256 ≤ eventAddr 7)
    (hk : 1 ≤ k ∧ k ≤ 4) (hnext : cursor (base + 256) = cursor (nextBase base k))
    (hconstants : MatchesTable base off bs) (hmt : k = 1 → base = 0xfff970)
    (h2 : s.getReg .x2 = BitVec.ofNat 64 (src + off)) (h6 : s.getReg .x6 = BitVec.ofNat 64 (if k = 1 then 0xffe7f0 else base))
    (h17 : s.getReg .x17 = 1#64) (h31 : s.getReg .x31 = BitVec.ofNat 64 k) (h4 : s.getReg .x4 = 0x1000000#64)
    (he : EventState (src + 128) base s) (hd : PackedAt s src) :
    ∃ t, SafeSteps img s (oneCycles base k) (oneCycles base k) t ∧
      t.pc = (if k = 1 then R + 96#64 else R + 8#64) ∧
      t.getReg .x2 = BitVec.ofNat 64 (src + (off + 32)) ∧
      t.getReg .x6 = BitVec.ofNat 64 (base + 256) ∧
      t.getReg .x31 = BitVec.ofNat 64 (k - 1) ∧ EventState (src + 128) (nextBase base k) t ∧
      TableAt t base bs ∧
      (∀ a : Word, a.toNat < base ∨ base + 256 ≤ a.toNat → t.getMem a = s.getMem a) ∧
      RegsPreserved clobAll s t := by
  have entry : CodeAt img (R + 8#64) tableEntryCode := CodeAt.sub hcode 2 2 (by decide)
  have init : CodeAt img (R + 16#64) tableSetupCode := CodeAt.sub hcode 4 2 (by decide)
  have loop : CodeAt img (R + 24#64) tableCode := CodeAt.sub hcode 6 16 (by decide)
  have tail : CodeAt img (R + 88#64) tableEndCode := CodeAt.sub hcode 22 2 (by decide)
  obtain ⟨p, stP, pp, p6, pr, pm⟩ := enterTable entry s hpc k hk h31 h17 h4
  have pPC := pp.trans (pc_add_const R 8#64 8#64 16#64 rfl)
  have pBase : p.getReg .x6 = BitVec.ofNat 64 base := by
    by_cases h : k = 1
    · rw [p6, if_pos h, hmt h]
    · rw [p6, if_neg h, h6, if_neg h]
  obtain ⟨u, stU, up, u28, u30, rU, mU⟩ := setupTable init p pPC
  have ur := pr.trans rU (c := [.x6, .x28, .x30]) (by decide) (by decide)
  have um : ∀ a, u.getMem a = s.getMem a := fun a => (mU a).trans (pm a)
  have uPC := up.trans (pc_add_const R 16#64 8#64 24#64 rfl)
  let masks := fun i : Nat => mtPacked.getD (off + i) 0#8
  have uE : EventState (src + 128) base u := ⟨(ur _ (by decide)).trans he.1, (ur _ (by decide)).trans he.2⟩
  have uEnd : u.getReg .x30 = BitVec.ofNat 64 (base + 256) := by
    rw [u30, pBase, ← BitVec.ofNat_add]
  obtain ⟨v, stV, vp, v2, v6, ve, vr, vCells, vm⟩ :=
    tableLoop loop (src + 128) (src + off) base masks hblo (by omega) (by omega) (by omega) (by omega)
      hal hsent 32 0 u (by decide) (by decide) uPC
      (by simpa using (ur _ (by decide)).trans h2) (by simpa using (rU _ (by decide)).trans pBase)
      ((ur _ (by decide)).trans h17) u28 uEnd (by simpa using uE)
      (fun i hi => by rw [getByte_of_memEq um, Nat.add_assoc, hd _ (by omega)]; exact packedEvents ⟨i, hi⟩)
      (fun i hi => by rw [getByte_of_memEq um, Nat.add_assoc, hd _ (by omega)])
      (by simp)
  have vPC := vp.trans (pc_add_const R 24#64 64#64 88#64 rfl)
  have bR : RegsPreserved clobAll s v := ur.trans vr (by decide) (by decide)
  obtain ⟨t, stT, tp, t31, tr, tm⟩ := finishTable tail v vPC k hk
    ((vr _ (by decide)).trans ((ur _ (by decide)).trans h31))
  have hcycle : entryCycles k + 2 + tableCycles base 0 32 + 2 = oneCycles base k := rfl
  refine ⟨t, SafeSteps.of_eq (((stP.trans stU).trans stV).trans stT) hcycle hcycle, ?_, ?_, ?_, t31, ?_, ?_, ?_,
    bR.trans tr (fun _ h => h) (by decide)⟩
  · rw [tp]
    split_ifs
    · exact pc_add_const R 88#64 8#64 96#64 rfl
    · rw [BitVec.sub_eq_add_neg]
      exact pc_add_const R 88#64 (-80#64) 8#64 rfl
  · rw [tr _ (by decide), v2, Nat.add_assoc]
  · rw [tr _ (by decide), v6]
  · rw [EventState, ← hnext]
    exact ⟨(tr _ (by decide)).trans ve.1, (tr _ (by decide)).trans ve.2⟩
  · intro j hj
    have hh : base + 8 * j + 8 < 2 ^ 64 := by unfold MEMORY_BYTES at hs; omega
    refine wordOfBytes t (base + 8 * j) (by omega) hh _ fun b hb => ?_
    rw [getByte_of_memEq tm, vCells _ hj _ hb]
    exact hconstants ⟨j, hj⟩ ⟨b, hb⟩
  · intro a ha
    exact (tm a).trans ((vm a ha).trans (um a))

theorem run_body_safe {img : Image} {R : Word} (hcode : CodeAt img R bodyWords)
    (srcBase : Nat) (hsb_lo : 0xfffa70 ≤ srcBase) (hsb_hi : srcBase + 142 ≤ 0x1000000)
    (s : MachineState) (hpc : s.pc = R)
    (hx2 : s.getReg .x2 = BitVec.ofNat 64 srcBase)
    (hx6 : s.getReg .x6 = 0xffe4f0#64)
    (hx4 : s.getReg .x4 = 0x1000000#64)
    (hx17 : s.getReg .x17 = 1#64)
    (hx31 : s.getReg .x31 = 4#64)
    (hsrc : PackedAt s srcBase) :
    ∃ t, SafeSteps img s 7738 7738 t ∧ t.pc = R + 96#64 ∧
      t.getReg .x10 = BitVec.ofNat 64 (srcBase + 142) ∧ t.getReg .x6 = 0xfffa70#64 ∧
      t.getReg .x4 = 0x1000000#64 ∧ t.getReg .x29 = 0xffe7f0#64 ∧
      TableAt t 0xffe4f0 r0Bytes ∧ TableAt t 0xffe5f0 r1Bytes ∧
      TableAt t 0xffe6f0 r14Bytes ∧ TableAt t 0xfff970 mtBytes ∧
      (∀ a : Word, (a.toNat < 0xffe4f0 ∨ (0xffe7f0 ≤ a.toNat ∧ a.toNat < 0xfff970) ∨ 0xfffa70 ≤ a.toNat) →
        t.getMem a = s.getMem a) ∧ RegsPreserved clobAll s t := by
  have ic : CodeAt img R eventInitCode := by
    have hc : CodeAt img (R + 0#64) eventInitCode := CodeAt.sub hcode 0 2 (by decide)
    simpa only [BitVec.add_zero] using hc
  have st := symRun_safe_reloc initEvents (by decide) ic s hpc trivial
  let u := initEvents.res.st.toState s (initEvents.res.pc.eval s + (R - 0x1000#64))
  have up : u.pc = R + 8#64 := by
    change 4104#64 + (R - 0x1000#64) = _
    simpa using pc_reloc R 4104#64 0#64 8#64 (by decide)
  have ur : RegsPreserved [.x10, .x29] s u := SymState.regsPreserved (by decide) s _
  have um : ∀ a, u.getMem a = s.getMem a := fun _ => rfl
  have u2 : u.getReg .x2 = BitVec.ofNat 64 (srcBase + 0) := by
    rw [ur _ (by decide), hx2, Nat.add_zero]
  have ue : EventState (srcBase + 128) 0xffe4f0 u := by
    refine ⟨?_, ?_⟩
    · change s.getReg .x2 + 128#64 = BitVec.ofNat 64 (srcBase + 128)
      rw [hx2, ← BitVec.ofNat_add]
    · change s.getReg .x6 + 187#64 = _
      rw [hx6]
      decide
  obtain ⟨q0, st0, p0, q02, q06, q031, e0, h0, m0, r0⟩ :=
    runOne hcode u up srcBase 0xffe4f0 0 4 r0Bytes (by decide) hsb_hi (by decide) (by omega)
      (by decide) (by decide) (by decide) (by decide) tableConstants.1 (by decide)
      u2 ((ur _ (by decide)).trans hx6) ((ur _ (by decide)).trans hx17) ((ur _ (by decide)).trans hx31)
      ((ur _ (by decide)).trans hx4) ue (fun i hi => (getByte_of_memEq um _).trans (hsrc i hi))
  have rq0 : RegsPreserved clobAll s q0 := ur.trans r0 (by decide) (fun _ h => h)
  have dq0 := keepPacked hsb_hi (by omega) (by decide) m0 (fun i hi => (getByte_of_memEq um _).trans (hsrc i hi))
  obtain ⟨q1, st1, p1, q12, q16, q131, e1, h1, m1, r1⟩ :=
    runOne hcode q0 p0 srcBase 0xffe5f0 32 3 r1Bytes (by decide) hsb_hi (by decide) (by omega)
      (by decide) (by decide) (by decide) (by decide) tableConstants.2.1 (by decide)
      q02 q06 ((rq0 _ (by decide)).trans hx17) q031 ((rq0 _ (by decide)).trans hx4) e0 dq0
  have rq1 := rq0.trans r1 (c := clobAll) (fun _ h => h) (fun _ h => h)
  have dq1 := keepPacked hsb_hi (by omega) (by decide) m1 dq0
  obtain ⟨q14, st14, p14, q142, q146, q1431, e14, h14, m14, r14⟩ :=
    runOne hcode q1 p1 srcBase 0xffe6f0 64 2 r14Bytes (by decide) hsb_hi (by decide) (by omega)
      (by decide) (by decide) (by decide) (by decide) tableConstants.2.2.1 (by decide)
      q12 q16 ((rq1 _ (by decide)).trans hx17) q131 ((rq1 _ (by decide)).trans hx4) e1 dq1
  have rq14 := rq1.trans r14 (c := clobAll) (fun _ h => h) (fun _ h => h)
  have dq14 := keepPacked hsb_hi (by omega) (by decide) m14 dq1
  obtain ⟨t, stMt, pMt, _, t6, _, eMt, hMt, mMt, rMt⟩ :=
    runOne hcode q14 p14 srcBase 0xfff970 96 1 mtBytes (by decide) hsb_hi (by decide) (by omega)
      (by decide) (by decide) (by decide) (by decide) tableConstants.2.2.2 (by decide)
      q142 q146 ((rq14 _ (by decide)).trans hx17) q1431 ((rq14 _ (by decide)).trans hx4) e14 dq14
  have tr := rq14.trans rMt (c := clobAll) (fun _ h => h) (fun _ h => h)
  have cost : 2 + oneCycles 0xffe4f0 4 + oneCycles 0xffe5f0 3 + oneCycles 0xffe6f0 2 + oneCycles 0xfff970 1 = 7738 := by decide +kernel
  have hcursor : 128 + 2 * cursor (nextBase 0xfff970 1) = 142 := by decide +kernel
  have tSrc : t.getReg .x10 = BitVec.ofNat 64 (srcBase + 142) := by
    have he := eMt.1
    change t.getReg .x10 = BitVec.ofNat 64 (srcBase + 128 + 2 * cursor (nextBase 0xfff970 1)) at he
    rw [Nat.add_assoc, hcursor] at he
    exact he
  refine ⟨t, SafeSteps.of_eq ((((st.trans st0).trans st1).trans st14).trans stMt) cost cost, pMt, tSrc, t6,
    (tr _ (by decide)).trans hx4, eMt.2, ?_, ?_, ?_, hMt, ?_, tr⟩
  · exact keepTable (by decide) (by decide) mMt (keepTable (by decide) (by decide) m14 (keepTable (by decide) (by decide) m1 h0))
  · exact keepTable (by decide) (by decide) mMt (keepTable (by decide) (by decide) m14 h1)
  · exact keepTable (by decide) (by decide) mMt h14
  · intro a ha
    exact (mMt a (by omega)).trans ((m14 a (by omega)).trans ((m1 a (by omega)).trans ((m0 a (by omega)).trans (um a))))

theorem run_body {img : Image} {R : Word} (hcode : CodeAt img R bodyWords)
    (srcBase : Nat) (hsb_lo : 0xfffa70 ≤ srcBase) (hsb_hi : srcBase + 142 ≤ 0x1000000)
    (s : MachineState) (hpc : s.pc = R)
    (hx2 : s.getReg .x2 = BitVec.ofNat 64 srcBase)
    (hx6 : s.getReg .x6 = 0xffe4f0#64)
    (hx4 : s.getReg .x4 = 0x1000000#64)
    (hx17 : s.getReg .x17 = 1#64)
    (hx31 : s.getReg .x31 = 4#64)
    (hsrc : PackedAt s srcBase) :
    ∃ t, Steps img s 7738 7738 t ∧ t.pc = R + 96#64 ∧
      t.getReg .x10 = BitVec.ofNat 64 (srcBase + 142) ∧ t.getReg .x6 = 0xfffa70#64 ∧
      t.getReg .x4 = 0x1000000#64 ∧ t.getReg .x29 = 0xffe7f0#64 ∧
      TableAt t 0xffe4f0 r0Bytes ∧ TableAt t 0xffe5f0 r1Bytes ∧
      TableAt t 0xffe6f0 r14Bytes ∧ TableAt t 0xfff970 mtBytes ∧
      (∀ a : Word, (a.toNat < 0xffe4f0 ∨ (0xffe7f0 ≤ a.toNat ∧ a.toNat < 0xfff970) ∨ 0xfffa70 ≤ a.toNat) →
        t.getMem a = s.getMem a) ∧ RegsPreserved clobAll s t :=
  let ⟨t, st, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
    run_body_safe hcode srcBase hsb_lo hsb_hi s hpc hx2 hx6 hx4 hx17 hx31 hsrc
  ⟨t, st.toSteps, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

/-- Verifier boot adds five initialization instructions before the shared table expander. -/
theorem run {img : Image} {R : Word} (hcode : CodeAt img R words)
    (s : MachineState) (hpc : s.pc = R) (hsp : s.getReg .x2 = 0xfffde0#64) (hin : BootAt s) :
    ∃ t, Steps img s 7743 7743 t ∧
      t.pc = R + 116#64 ∧
      t.getReg .x10 = 0xfffe6e#64 ∧
      t.getReg .x6 = 0xfffa70#64 ∧
      t.getReg .x4 = 0x1000000#64 ∧
      t.getReg .x3 = 0xffe000#64 ∧
      t.getReg .x29 = 0xffe7f0#64 ∧ LebAt t ∧
      (∀ k < 32, t.getMem (BitVec.ofNat 64 (0xffe4f0 + 8 * k)) = bytesToWordLE ((r0Bytes.drop (8 * k)).take 8)) ∧
      (∀ k < 32, t.getMem (BitVec.ofNat 64 (0xffe5f0 + 8 * k)) = bytesToWordLE ((r1Bytes.drop (8 * k)).take 8)) ∧
      (∀ k < 32, t.getMem (BitVec.ofNat 64 (0xffe6f0 + 8 * k)) = bytesToWordLE ((r14Bytes.drop (8 * k)).take 8)) ∧
      (∀ k < 32, t.getMem (BitVec.ofNat 64 (0xfff970 + 8 * k)) = bytesToWordLE ((mtBytes.drop (8 * k)).take 8)) ∧
      (∀ a : Word, (a.toNat < 0xffe4f0 ∨ (0xffe7f0 ≤ a.toNat ∧ a.toNat < 0xfff970) ∨ 0xfffa70 ≤ a.toNat) → t.getMem a = s.getMem a) ∧
      RegsPreserved (.x3 :: .x4 :: .x17 :: clobAll) s t := by
  have hmt_len : mtPacked.length = 142 := by decide +kernel
  have hmt_boot : ∀ i < 142, bootData.getD i 0#8 = mtPacked.getD i 0#8 := fun i hi => by
    unfold bootData; simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : i < mtPacked.length)]
  have hvf_boot : ∀ i < 396, bootData.getD (142 + i) 0#8 = vfData.getD i 0#8 := fun i hi => by
    unfold bootData; simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : mtPacked.length ≤ 142 + i), hmt_len, show 142 + i - 142 = i by omega]
  have hinitC : CodeAt img R initWords := by
    have h := CodeAt.sub hcode 0 5 (by decide)
    have he : (words.drop 0).take 5 = initWords := by decide +kernel
    rw [he] at h; simpa using h
  have hbodyC : CodeAt img (R + 20#64) bodyWords := by
    have h := CodeAt.sub hcode 5 24 (by decide)
    have he : (words.drop 5).take 24 = bodyWords := by decide +kernel
    rw [he] at h; exact h
  have st0 := symRun_reloc symInit indInit hinitC s hpc trivial
  set s1 := symInit.res.st.toState s (symInit.res.pc.eval s + (R - 0x1000#64))
  have hs1r : RegsPreserved [.x3, .x6, .x4, .x17, .x31] s s1 := SymState.regsPreserved presInit s _
  have hs1m : ∀ a, s1.getMem a = s.getMem a := fun a => by simp [s1, SymState.toState_getMem, symInit.res]
  obtain ⟨t, stB, pt, t2, t6, t15, t29, tr0, tr1, tr14, tmt, tmem, tr⟩ :=
    run_body hbodyC 0xfffde0 (by decide) (by decide) s1
      (by simp only [s1, SymState.toState_pc, symInit.res, E.eval]; have h0 := pc_reloc R 4116#64 0#64 20#64 (by decide); simpa using h0)
      ((hs1r .x2 (by decide)).trans hsp)
      (by simp [s1, SymState.toState_getReg, symInit.res, RegFile.get, E.eval, BinOp.eval])
      (by simp [s1, SymState.toState_getReg, symInit.res, RegFile.get, E.eval, BinOp.eval])
      (by simp [s1, SymState.toState_getReg, symInit.res, RegFile.get, E.eval, BinOp.eval])
      (by simp [s1, SymState.toState_getReg, symInit.res, RegFile.get, E.eval, BinOp.eval])
      (fun i hi => by rw [getByte_of_memEq hs1m, hin i (by omega), hmt_boot i hi])
  refine ⟨t, st0.trans stB, by rw [pt]; exact pc_add_const R 20#64 96#64 116#64 (by decide), t2, t6, t15, ?_, t29, ?_,
    tr0, tr1, tr14, tmt, fun a ha => (tmem a ha).trans (hs1m a), hs1r.trans tr (by decide) (by decide)⟩
  · rw [tr .x3 (by decide)]
    rfl
  intro i hi
  have hkeep : t.getByte (BitVec.ofNat 64 (0xfffe6e + i)) = s.getByte (BitVec.ofNat 64 (0xfffe6e + i)) := by
    unfold MachineState.getByte
    rw [tmem _ (.inr (.inr (by rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega))), hs1m]
  rw [hkeep, show 0xfffe6e + i = 0xfffde0 + (142 + i) by omega, hin (142 + i) (by omega), hvf_boot i hi]

end ShrincsGolfCandidate.S2769.Machine.MtExpand
