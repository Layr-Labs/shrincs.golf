import ShrincsGolfCandidate.Match.Machine.SrLazy
import ShrincsGolfCandidate.Match.Machine.SrCall

/-! # Tree search, part 4: the control blocks `m1_ask`, `m1_look`, `m1_tip` -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr.Z

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.TreeT (call_step)
open ShrincsGolfCandidate.S2795.Machine.Specs (allClob)

set_option maxRecDepth 8000

shrincs_block l1 := symRun {} ((CODE_ms_search.drop 42).take 4) 0x1000#64 9
shrincs_block l2 := symRun {} ((CODE_ms_search.drop 46).take 2) 0x1000#64 9
shrincs_block l3 := symRun {} ((CODE_ms_search.drop 48).take 2) 0x1000#64 9
shrincs_block l4 := symRun {} ((CODE_ms_search.drop 50).take 6) 0x1000#64 9
shrincs_block l5 := symRun {} ((CODE_ms_search.drop 62).take 1) 0x1000#64 9

variable {image : Image} {b : Word} {T : Tab} {c : Ctx} {s : MachineState}

/-- Steps that change only the registers `cl` (none of `Env`) and no memory. -/
theorem Env.keepZ {t : MachineState} (h : Env T s) (hr : RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x9, .x24, .x25] s t) (hm : ∀ a, t.getMem a = s.getMem a) : Env T t :=
  ⟨(hr _ (by decide)).trans h.sp, (hr _ (by decide)).trans h.gp, (hr _ (by decide)).trans h.s2, (hr _ (by decide)).trans h.s3, (hr _ (by decide)).trans h.s4, (hr _ (by decide)).trans h.s5,
    (hr _ (by decide)).trans h.s6, (hr _ (by decide)).trans h.s7, (hm _).trans h.tbSaved, fun d hd k hk => (hm _).trans (h.tab d hd k hk), fun i h1 h2 => by
      have hi := h.inp i h1 h2
      split_ifs at hi ⊢
      · obtain ⟨⟨a, b, c⟩, d, e, f⟩ := hi
        exact ⟨⟨(hm _).trans a, (hm _).trans b, (hm _).trans c⟩, (hm _).trans d, (hm _).trans e, (hm _).trans f⟩
      · exact fun j hj => (hm _).trans (hi j hj)⟩

/-- `m1_ask`, first part: s8, s9, and the branch at a nonce node. -/
theorem ask_blk (hb : SrAt image b) (hT : TabOK T) (hpc : s.pc = ad b 42) (hE : Env T s) {i n : Nat} (hi : i < 2 * T.tip0) (hA : AtN T s i)
    (hn : s.getMem (BitVec.ofNat 64 (Tab.sa i)) = BitVec.ofNat 64 n) :
    ∃ t, Steps image s 4 4 t ∧ t.pc = ad b (if T.tip0 ≤ i then 61 else 46) ∧ Env T t ∧ AtS T t i n ∧ RegsPreserved allClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h0 := hT.tip0
  have e5 : s.getReg .x22 + s.getReg .x8 <<< ((5#64 : Word).toNat % 64) = BitVec.ofNat 64 (Tab.sa i) := by
    rw [hE.s6, hA.1]
    change _ + BitVec.ofNat 64 i <<< (5 : Nat) = _
    rw [bv_shl_ofNat_eq i 5 (by decide) (by omega), bv_ofNat_add]; unfold Tab.sa; congr 1; omega
  have a := symRun_reloc l1 rfl (hb.search.sub 42 4 (by decide)) s hpc (by
    simp only [Result.obligs, l1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, e5, BitVec.add_zero]
    exact ok (by unfold Tab.sa; omega) (by unfold Tab.sa MEMORY_BYTES; omega))
  have r := SymState.regsPreserved (st := l1.res.st) (clob := [.x5, .x24, .x25]) rfl s (l1.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 42) - 0x1000#64))
  have m := SymState.memEq_of_nil (st := l1.res.st) rfl s (l1.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 42) - 0x1000#64))
  refine ⟨_, a, ?_, Env.keepZ hE (r.mono (by decide)) m, ⟨⟨(r _ (by decide)).trans hA.1, (r _ (by decide)).trans hA.2⟩, ?_, ?_⟩, r.mono (by decide), m⟩
  · rw [SymState.toState_pc]
    dsimp only [l1.res, E.eval, CmpOp.eval]
    refine pcT ?_ rfl rfl
    rw [hE.s4, hA.1, cV, tn (by unfold MEMORY_BYTES; omega), tn (by unfold MEMORY_BYTES; omega)]; omega
  · simp only [SymState.toState_getReg, l1.res, RegFile.get, E.eval, BinOp.eval, e5]
  · simp only [SymState.toState_getReg, l1.res, RegFile.get, E.eval, BinOp.eval, e5, hn]

/-- `m1_ask`, the limit of a join. -/
theorem cap_blk (hb : SrAt image b) (hT : TabOK T) (hpc : s.pc = ad b 46) (hE : Env T s) {i n : Nat} (hi : T.Nd i) (hi' : i < T.tip0) (hA : AtS T s i n) (hn : n ≤ T.room i) :
    ∃ t, Steps image s 2 2 t ∧ t.pc = ad b (if T.cap i ≤ n then 113 else 48) ∧ Env T t ∧ AtS T t i n ∧ RegsPreserved allClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have e2 : s.getReg .x9 + 16#64 = BitVec.ofNat 64 (T.row i + 8 * 2) := by rw [hA.1.2]; exact bv_ofNat_add _ _
  obtain ⟨w2, _, w2''⟩ := hT.cap i hi
  have w := (rowW hT hE hi (k := 2) (by omega)).trans w2
  have a := symRun_reloc l2 rfl (hb.search.sub 46 2 (by decide)) s hpc (by
    simp only [Result.obligs, l2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, e2]
    exact rowOk hT hi (by omega))
  have r := SymState.regsPreserved (st := l2.res.st) (clob := [.x6]) rfl s (l2.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 46) - 0x1000#64))
  have m := SymState.memEq_of_nil (st := l2.res.st) rfl s (l2.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 46) - 0x1000#64))
  refine ⟨_, a, ?_, Env.keepZ hE (r.mono (by decide)) m, ⟨⟨(r _ (by decide)).trans hA.1.1, (r _ (by decide)).trans hA.1.2⟩, (r _ (by decide)).trans hA.2.1, (r _ (by decide)).trans hA.2.2⟩, r.mono (by decide), m⟩
  rw [SymState.toState_pc]
  dsimp only [l2.res, E.eval, CmpOp.eval, BinOp.eval]
  refine pcT ?_ rfl rfl
  have : T.room i = 2 * T.cap i := if_pos hi'
  rw [e2, w, hA.2.2, cV, tn (by unfold MEMORY_BYTES; omega), tn (by unfold MEMORY_BYTES; omega)]; omega

/-- `m1_tip`, the limit of a nonce node (`jal ms_tip_lim` + `bgeu x25, x5, m2_start`). -/
theorem tip_blk (hb : SrAt image b) (hT : TabOK T) (hpc : s.pc = ad b 61) (hE : Env T s) {i n : Nat} (hi : i < 2 * T.tip0) (hA : AtS T s i n) (hn : n ≤ T.R i) :
    ∃ t m, m ≤ 8 ∧ Steps image s m m t ∧ t.pc = ad b (if T.R i ≤ n then 113 else 63) ∧ Env T t ∧ AtS T t i n ∧ RegsPreserved allClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hR := hT.R_bounds i
  have ht0 := hT.tip0.2
  obtain ⟨t1, a1, p1, r1, k1, m1⟩ := call_step (callAt (i := 39) hb.search.body 22 603 0x079000ef#32 _ rfl rfl (by decide) (by decide)) s (by rw [hpc])
  have E1 : Env T t1 := Env.keepZ hE (k1.mono (by decide)) m1
  obtain ⟨t2, n2, hn2, a2, p2, x5_2, k2, m2⟩ := tipLim_spec hb hT t1 p1 E1 (by omega) ⟨(k1 _ (by decide)).trans hA.1.1, (k1 _ (by decide)).trans hA.1.2⟩
  have p2' : t2.pc = ad b 62 := by rw [p2, r1]; exact adad b 61 1
  have E2 : Env T t2 := Env.keepZ E1 (k2.mono (by decide)) m2
  have A2 : AtS T t2 i n := ⟨⟨(k2 _ (by decide)).trans ((k1 _ (by decide)).trans hA.1.1), (k2 _ (by decide)).trans ((k1 _ (by decide)).trans hA.1.2)⟩,
    (k2 _ (by decide)).trans ((k1 _ (by decide)).trans hA.2.1), (k2 _ (by decide)).trans ((k1 _ (by decide)).trans hA.2.2)⟩
  have a3 := symRun_reloc l5 rfl (hb.search.sub 62 1 (by decide)) t2 p2' trivial
  have r3 := SymState.regsPreserved (st := l5.res.st) (clob := []) rfl t2 (l5.res.pc.eval t2 + (b + BitVec.ofNat 64 (4 * 62) - 0x1000#64))
  have m3 := SymState.memEq_of_nil (st := l5.res.st) rfl t2 (l5.res.pc.eval t2 + (b + BitVec.ofNat 64 (4 * 62) - 0x1000#64))
  have K : RegsPreserved [.x1, .x5, .x6, .x7] s (l5.res.st.toState t2 (l5.res.pc.eval t2 + (b + BitVec.ofNat 64 (4 * 62) - 0x1000#64))) :=
    (k1.trans k2 (by decide) (by decide)).trans r3 (fun _ h => h) (by decide)
  have M : ∀ a, (l5.res.st.toState t2 (l5.res.pc.eval t2 + (b + BitVec.ofNat 64 (4 * 62) - 0x1000#64))).getMem a = s.getMem a := fun a => (m3 a).trans ((m2 a).trans (m1 a))
  refine ⟨_, 1 + n2 + 1, by omega, (a1.trans a2).trans a3, ?_, Env.keepZ hE (K.mono (by decide)) M,
    ⟨⟨(K _ (by decide)).trans hA.1.1, (K _ (by decide)).trans hA.1.2⟩, (K _ (by decide)).trans hA.2.1, (K _ (by decide)).trans hA.2.2⟩, K.mono (by decide), M⟩
  rw [SymState.toState_pc]
  dsimp only [l5.res, E.eval, CmpOp.eval]
  refine pcT ?_ rfl rfl
  rw [x5_2, A2.2.2, cV, tn (by unfold MEMORY_BYTES; omega), tn (by unfold MEMORY_BYTES; omega)]; omega

/-- `m1_look`: does a pair wait? -/
theorem look_blk (hb : SrAt image b) (hT : TabOK T) (hpc : s.pc = ad b 48) (hE : Env T s) {i n h : Nat} (hi : i < 2 * T.tip0) (hA : AtS T s i n)
    (hw : s.getMem (BitVec.ofNat 64 (Tab.sa i + 24)) = BitVec.ofNat 64 h) (hh : h < 2 ^ 64) :
    ∃ t, Steps image s 2 2 t ∧ t.pc = ad b (if h = 0 then 50 else 56) ∧ Env T t ∧ AtS T t i n ∧ RegsPreserved allClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h0 := hT.tip0
  have e2 : s.getReg .x24 + 24#64 = BitVec.ofNat 64 (Tab.sa i + 24) := by rw [hA.2.1]; exact bv_ofNat_add _ _
  have a := symRun_reloc l3 rfl (hb.search.sub 48 2 (by decide)) s hpc (by
    simp only [Result.obligs, l3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, e2]
    exact ok (by unfold Tab.sa; omega) (by unfold Tab.sa MEMORY_BYTES; omega))
  have r := SymState.regsPreserved (st := l3.res.st) (clob := [.x7]) rfl s (l3.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 48) - 0x1000#64))
  have m := SymState.memEq_of_nil (st := l3.res.st) rfl s (l3.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 48) - 0x1000#64))
  refine ⟨_, a, ?_, Env.keepZ hE (r.mono (by decide)) m, ⟨⟨(r _ (by decide)).trans hA.1.1, (r _ (by decide)).trans hA.1.2⟩, (r _ (by decide)).trans hA.2.1, (r _ (by decide)).trans hA.2.2⟩, r.mono (by decide), m⟩
  rw [SymState.toState_pc]
  dsimp only [l3.res, E.eval, CmpOp.eval, BinOp.eval]
  refine pcF ?_ rfl rfl
  rw [e2, hw, cN, ← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hh]; rfl

/-- `m1_look`, the way down: left and right child in turn. -/
theorem down_blk (hb : SrAt image b) (hT : TabOK T) (hpc : s.pc = ad b 50) (hE : Env T s) {i n st : Nat} (h1 : 1 ≤ i) (hi : i < T.tip0) (hA : AtS T s i n)
    (hw : s.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 st) :
    ∃ t, Steps image s 6 6 t ∧ t.pc = ad b 42 ∧ Env T t ∧ AtN T t (2 * i + st % 2) ∧ RegsPreserved allClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h0 := hT.tip0
  have e2 : s.getReg .x24 + 8#64 = BitVec.ofNat 64 (Tab.sa i + 8) := by rw [hA.2.1]; exact bv_ofNat_add _ _
  have a := symRun_reloc l4 rfl (hb.search.sub 50 6 (by decide)) s hpc (by
    simp only [Result.obligs, l4.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, e2]
    exact ok (by unfold Tab.sa; omega) (by unfold Tab.sa MEMORY_BYTES; omega))
  have r := SymState.regsPreserved (st := l4.res.st) (clob := [.x5, .x8, .x9]) rfl s (l4.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 50) - 0x1000#64))
  have m := SymState.memEq_of_nil (st := l4.res.st) rfl s (l4.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 50) - 0x1000#64))
  refine ⟨_, a, ?_, Env.keepZ hE (r.mono (by decide)) m, ⟨?_, ?_⟩, r.mono (by decide), m⟩
  · rw [SymState.toState_pc]; exact bv_reloc_off b _ 0xfe0#64 _ rfl
  · simp only [SymState.toState_getReg, l4.res, RegFile.get, E.eval, BinOp.eval, e2, hw, hA.1.1]
    change BitVec.ofNat 64 i <<< (1 : Nat) + (BitVec.ofNat 64 st &&& 1#64) = _
    rw [bv_shl_ofNat_eq i 1 (by decide) (by omega), show BitVec.ofNat 64 st &&& 1#64 = BitVec.ofNat 64 (st % 2) from by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, show 1 % 2 ^ 64 = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega, bv_ofNat_add]
    congr 1; omega
  · simp only [SymState.toState_getReg, l4.res, RegFile.get, E.eval, BinOp.eval, hA.1.2]
    rw [show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, bv_ofNat_add]
    unfold Tab.row
    rw [show (2 * i + st % 2).log2 = i.log2 + 1 from by rw [Nat.log2_def, if_pos (by omega)]; congr 2; omega]
    congr 1

end ShrincsGolfCandidate.S2769.Machine.Sr.Z
