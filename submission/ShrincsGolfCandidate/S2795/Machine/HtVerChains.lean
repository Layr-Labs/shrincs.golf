import ShrincsGolfCandidate.S2795.Machine.HtVerBase

/-! # `ht_verify`: chains and leaf hash of one layer -/

namespace ShrincsGolfCandidate.S2795.Machine.HtVer

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

variable {s0 : MachineState} {gd : GoodDigest} {p : ParsedSig} {authTop : Node}

/-! ### Hash calls -/

theorem ecall_fetch (i : Nat) (hi : i < 276) (hw : CODE_ht_verify[i]? = some 0x00000073#32) (s : MachineState) (hpc : s.pc = pcv i) :
    fetch verifyImage s = some (.base .ECALL) := by
  rw [CodeAt.fetch_at codeAt_VF_ht_verify i 0x00000073#32 hw s (by rw [hpc, show VF_PC_ht_verify = BitVec.ofNat 64 0x1f64 from rfl, bv_ofNat_add]), decode_ecall]

/-- A hash call of `ht_verify` with its answer at `ADDR_HOUT`. -/
theorem hash_step {s : MachineState} (i src b : Nat) (q : Query) (hi : i < 276) (hw : CODE_ht_verify[i]? = some 0x00000073#32) (hpc : s.pc = pcv i)
    (h5 : s.getReg .x5 = 0#64) (h10 : s.getReg .x10 = BitVec.ofNat 64 src) (h11 : s.getReg .x11 = BitVec.ofNat 64 (64 * b)) (h12 : s.getReg .x12 = ADDR_HOUT)
    (hb : 1 ≤ b) (h8 : src % 8 = 0) (hr : src + 64 * b ≤ 0x1000000) (hq : hashInput s = q) (hqb : q.blocks = b) :
    SimRun verifyImage s (hQuery q) 1 (fun t a c => t.pc = pcv (i + 1) ∧ HoutAt t a ∧ (∀ r, t.getReg r = s.getReg r) ∧ MemEqOutside [(0x1000, 0x1060)] s t ∧
      Cost c 0 b) := by
  have hv := hashArgumentsValid_of s (BitVec.ofNat 64 src) ADDR_HOUT b h10 h11 h12 hb (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact h8)
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact hr) (by decide) (by decide)
  refine (SimRun.of_hash (ecall_fetch i hi hw s hpc) h5 hv hq).conseq le_rfl ?_
  rintro t a c ⟨rfl, rfl⟩ _
  have hw4 := writeHash_getMem_words s a
  rw [h12] at hw4
  refine ⟨?_, fun j hj => ?_, fun r => writeHash_getReg _ _ _, fun x hx => ?_, ?_⟩
  · rw [writeHash_pc, hpc]
    exact (bv_ofNat_add _ 4).trans (congrArg _ (by omega))
  · interval_cases j
    · simpa using hw4.1
    · exact hw4.2.1
    · exact hw4.2.2.1
    · exact hw4.2.2.2
  · have h0 := hx (0x1000, 0x1060) (by simp)
    apply writeHash_getMem_ne <;> rw [h12] <;> rintro rfl <;> revert h0 <;> decide
  · simp only [Cost, hqb, le_refl, and_true, Nat.add_zero]

/-! ### Chain ends in the buffer -/

/-- Chain ends so far in the leaf buffer; the rest of it is zero. -/
def EndsAt (s : MachineState) (es : List Node) : Prop := ∀ i < 23,
  s.getMem (BitVec.ofNat 64 (0x1610 + 16 * i)) = (if i < es.length then nodeLo0 (es.getD i 0) else 0#64) ∧
  s.getMem (BitVec.ofNat 64 (0x1618 + 16 * i)) = (if i < es.length then nodeLo1 (es.getD i 0) else 0#64)

theorem endsAt_input {s : MachineState} {l tree lf : Nat} {es : List Node} (hlen : es.length ≤ 22) (h10 : s.getReg .x10 = BitVec.ofNat 64 0x1600)
    (h11 : s.getReg .x11 = 384#64) (w0 : s.getMem (BitVec.ofNat 64 0x1600) = packHdr0 0 KIND_WOTS_LEAF l lf 0 0 (hiMaskOf es))
    (w1 : s.getMem (BitVec.ofNat 64 0x1608) = BitVec.ofNat 64 tree) (hE : EndsAt s es) : hashInput s = wireWotsLeaf l tree lf es := by
  unfold wireWotsLeaf wireCircuit
  apply hashInput_eq_mkQuery s (BitVec.ofNat 64 0x1600) 6 (by decide) _ h10 h11 (by decide) (by decide)
  intro j hj
  rw [bv_ofNat_add]
  rcases j with _ | _ | k
  · simpa [TAG_CIRCUIT] using w0
  · simpa using w1
  · simp only [show ¬(k + 2 = 0) by omega, show ¬(k + 2 = 1) by omega, ↓reduceIte, show k + 2 - 2 = k by omega]
    obtain ⟨a, b⟩ := hE (k / 2) (by omega)
    unfold nodesPayloadWord
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · rw [show 0x1600 + 8 * (k + 2) = 0x1610 + 16 * (k / 2) by omega, a]
      by_cases hk : k / 2 < es.length
      · rw [if_pos hk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; simp [h]
      · rw [if_neg hk, List.getElem?_eq_none (by omega)]; rfl
    · rw [show 0x1600 + 8 * (k + 2) = 0x1618 + 16 * (k / 2) by omega, b]
      by_cases hk : k / 2 < es.length
      · rw [if_pos hk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; simp [h]
      · rw [if_neg hk, List.getElem?_eq_none (by omega)]; rfl

/-! ### One chain -/

shrincs_block b102 := symRun { noAlias := true } (sl 101 18) (pcv 101) 60
shrincs_block b120 := symRun { noAlias := true } (sl 119 10) (pcv 119) 60

abbrev chClob : List Reg := [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x23, .x24, .x25, .x28, .x29, .x30, .x31]
abbrev chRng : List (Nat × Nat) := [(0x1000, 0x1060), (0x1600, 0x1780)]

/-- Loop state before chain `c`. -/
structure ChI (s0 : MachineState) (l tree lf : Nat) (ds : List Nat) (c : Nat) (es : List Node) (s : MachineState) : Prop where
  fr : Fr s0 s
  lr : LR s0 l tree lf s
  digs : WDigs s ds (htL l)
  ends : EndsAt s es
  x20 : s.getReg .x20 = BitVec.ofNat 64 (htL l)
  x21 : s.getReg .x21 = BitVec.ofNat 64 (htW l - 1)
  x23 : s.getReg .x23 = BitVec.ofNat 64 (slotA (1 + htChainOff l + c))
  x24 : s.getReg .x24 = BitVec.ofNat 64 (hiMaskOf es)
  x25 : s.getReg .x25 = BitVec.ofNat 64 c

theorem htL_le : ∀ l < 4, htL l ≤ 22 ∧ 1 ≤ htL l ∧ htW l ≤ 55 ∧ 1 ≤ htW l ∧ 1 + htChainOff l + htL l ≤ 133 ∧ htN l ≤ 960 ∧ htV l ≤ 430 := by decide

theorem chain_one (V : Env s0 gd p authTop) {s : MachineState} {l tree lf c : Nat} {ds : List Nat} {es : List Node} (hl : l < 4) (hlf : lf < 1024) (hc : c < htL l)
    (hes : es.length = c) (hd : ds.getD c 0 < htW l) (hI : ChI s0 l tree lf ds c es s) (hpc : s.pc = pcv 101) :
    SimRun verifyImage s (htChainM l tree lf c (htW l - 1 - ds.getD c 0) (ds.getD c 0) (p.chainLike (1 + htChainOff l + c))) (54 + 21 * ds.getD c 0)
      (fun t e k => t.pc = (if c + 1 < htL l then pcv 101 else pcv 129) ∧ ChI s0 l tree lf ds (c + 1) (es ++ [e]) t ∧ RegsPreserved chClob s t ∧
        MemEqOutside chRng s t ∧ Cost k (54 + 21 * ds.getD c 0) (ds.getD c 0)) := by
  obtain ⟨hL, _, hW, _, hO, _, _⟩ := htL_le l hl
  -- arguments
  have e8 : BitVec.ofNat 64 (slotA (1 + htChainOff l + c)) + 8#64 = BitVec.ofNat 64 (slotA (1 + htChainOff l + c) + 8) := bv_ofNat_add _ _
  have e16 : BitVec.ofNat 64 (slotA (1 + htChainOff l + c)) + 16#64 = BitVec.ofNat 64 (slotA (1 + htChainOff l + c) + 16) := bv_ofNat_add _ _
  have e32 : BitVec.ofNat 64 (slotA (1 + htChainOff l + c)) + 32#64 = BitVec.ofNat 64 (slotA (1 + htChainOff l + (c + 1))) :=
    (bv_ofNat_add _ _).trans (congrArg _ (by unfold slotA; omega))
  have v0 := ofNat_valid (a := slotA (1 + htChainOff l + c)) (by unfold slotA; omega) (by unfold slotA; omega)
  have v8 := ofNat_valid (a := slotA (1 + htChainOff l + c) + 8) (by unfold slotA; omega) (by unfold slotA; omega)
  have v16 := ofNat_valid (a := slotA (1 + htChainOff l + c) + 16) (by unfold slotA; omega) (by unfold slotA; omega)
  obtain ⟨g0, g8, g16⟩ := V.node hI.fr (slotA (1 + htChainOff l + c)) _ (V.sig.chains (1 + htChainOff l + c) (by omega)) (by unfold Saf slotA; omega)
    (by unfold Saf slotA; omega) (by unfold Saf slotA; omega)
  have ed : BitVec.ofNat 64 c <<< 3 + 4704#64 = BitVec.ofNat 64 (0x1260 + 8 * c) := by
    rw [bv_shl_ofNat_eq c 3 (by decide) (by omega)]; exact (bv_ofNat_add _ _).trans (congrArg _ (by omega))
  have vd := ofNat_valid (a := 0x1260 + 8 * c) (by omega) (by omega)
  have gd' : s.getMem (BitVec.ofNat 64 (0x1260 + 8 * c)) = BitVec.ofNat 64 (ds.getD c 0) := by
    rw [← bv_ofNat_add]; exact hI.digs c hc
  have s3 : (3#64 : Word).toNat % 64 = 3 := rfl
  have s1 := stp b102 (by decide) s hpc (by
    simp [Result.obligs, b102.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hI.x23, hI.x25, s3, e8, e16, ed, v0, v8, v16, vd])
  have r1 : RegsPreserved chClob s (b102.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : ∀ a, (b102.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have u10 : NodeRegs (b102.res.toState s) .x10 .x11 .x12 (p.chainLike (1 + htChainOff l + c)) := by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [Result.toState, SymState.toState_getReg, b102.res, RegFile.get, E.eval, BinOp.eval, hI.x23, e8, e16, g0, g8, g16]
  have u13 : (b102.res.toState s).getReg .x13 = packHdr0 0 KIND_F_HT l lf c 0 0 := by
    rw [← packHdr0_fHt l lf c (by omega) (by omega) (by omega)]
    simp only [Result.toState, SymState.toState_getReg, b102.res, RegFile.get, E.eval, BinOp.eval, hI.lr.x8, hI.lr.x19, hI.x25]
    rfl
  have u14 : (b102.res.toState s).getReg .x14 = BitVec.ofNat 64 tree := hI.lr.x18
  have u16 : (b102.res.toState s).getReg .x16 = BitVec.ofNat 64 (ds.getD c 0) := by
    simp only [Result.toState, SymState.toState_getReg, b102.res, RegFile.get, E.eval, BinOp.eval, hI.x25, s3, ed, gd']
  have u15 : (b102.res.toState s).getReg .x15 = BitVec.ofNat 64 (htW l - 1 - ds.getD c 0) := by
    simp only [Result.toState, SymState.toState_getReg, b102.res, RegFile.get, E.eval, BinOp.eval, hI.x25, s3, ed, gd', hI.x21]
    exact bv_ofNat_sub (by omega) (by omega)
  have u23 : (b102.res.toState s).getReg .x23 = BitVec.ofNat 64 (slotA (1 + htChainOff l + (c + 1))) := by
    simp only [Result.toState, SymState.toState_getReg, b102.res, RegFile.get, E.eval, BinOp.eval, hI.x23, e32]
  have u17 : (b102.res.toState s).getReg .x17 = 0#64 := rfl
  have u24 : (b102.res.toState s).getReg .x24 = BitVec.ofNat 64 (hiMaskOf es) := hI.x24
  have u25 : (b102.res.toState s).getReg .x25 = BitVec.ofNat 64 c := hI.x25
  have u1 : (b102.res.toState s).getReg .x1 = pcv 119 := rfl
  have up : (b102.res.toState s).pc = VF_PC_run_chain := rfl
  generalize b102.res.toState s = u at *
  have hr := runChain_spec codeAt_VF_run_chain u up KIND_F_HT l lf c tree (htW l - 1 - ds.getD c 0) (ds.getD c 0) false (p.chainLike (1 + htChainOff l + c)) (by omega)
    u10.1 u10.2.1 u10.2.2 u13 u14 u15 u16 u17
  rw [chainIdeal_eq_htChainM] at hr
  refine (SimRun.then_exists_steps (k := 10) (simPre s1 hr (Q := fun t e k => t.pc = u.getReg .x1 &&& ~~~1#64 ∧ NodeRegs t .x10 .x11 .x12 e ∧
      RegsPreserved runChainClob u t ∧ MemEqOutside hashBufRange u t ∧ Cost k (44 + 21 * ds.getD c 0) (ds.getD c 0)) ?_) (Q := _) ?_).conseq
    (by change 18 + (26 + 19 * _) + 10 ≤ _; omega) (fun _ _ _ h _ => h)
  · rintro t e k ⟨h1, h2, h3, h4, h5, h6, _, h7, h8, _⟩
    refine ⟨h1, ⟨h2, h3, h4⟩, h5, h6, ?_⟩
    simp only [Cost, ExecCost.add, ORACLE_QUERY_RISCV_CYCLES, h8] at h7 ⊢
    change 18 + k.cycles ≤ _ ∧ _
    omega
  · rintro t e k ⟨tp, tn, tr, tm, tc⟩ _
    have t25 := (tr .x25 (by decide)).trans u25
    have t24 := (tr .x24 (by decide)).trans u24
    have t20 := ((tr .x20 (by decide)).trans (r1 .x20 (by decide))).trans hI.x20
    have s4 : (4#64 : Word).toNat % 64 = 4 := rfl
    have ew : BitVec.ofNat 64 c <<< 4 + 5648#64 = BitVec.ofNat 64 (0x1610 + 16 * c) := by
      rw [bv_shl_ofNat_eq c 4 (by decide) (by omega)]; exact (bv_ofNat_add _ _).trans (congrArg _ (by omega))
    have ew8 : BitVec.ofNat 64 c <<< 4 + 5656#64 = BitVec.ofNat 64 (0x1618 + 16 * c) := by
      rw [bv_shl_ofNat_eq c 4 (by decide) (by omega)]; exact (bv_ofNat_add _ _).trans (congrArg _ (by omega))
    have w0 := ofNat_valid (a := 0x1610 + 16 * c) (by omega) (by omega)
    have w8 := ofNat_valid (a := 0x1618 + 16 * c) (by omega) (by omega)
    have s2 := stp b120 (by decide) t (by rw [tp, u1]; decide) (by
      simp [Result.obligs, b120.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, t25, s4, ew, ew8, w0, w8])
    have r2 : RegsPreserved chClob t (b120.res.toState t) := SymState.regsPreserved rfl t _
    have m2 : ∀ a, (b120.res.toState t).getMem a = if a = BitVec.ofNat 64 (0x1618 + 16 * c) then nodeLo1 e else
        if a = BitVec.ofNat 64 (0x1610 + 16 * c) then nodeLo0 e else t.getMem a := fun a => by
      simp only [Result.toState, SymState.toState_getMem, b120.res, memEval, Addr.eval, E.eval, BinOp.eval, t25, s4, ew, ew8, tn.1, tn.2.1]
    have rAll : RegsPreserved chClob s (b120.res.toState t) := (r1.trans tr (fun _ h => h) (by decide)).trans r2 (fun _ h => h) (fun _ h => h)
    have mAll : MemEqOutside chRng s (b120.res.toState t) := fun a ha => by
      have h1 := ha (0x1600, 0x1780) (by simp)
      rw [m2, if_neg, if_neg, tm a (fun r hr => ha r (by simp [hashBufRange] at hr; simp [hr])), m1]
      · rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at h1; omega
      · rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at h1; omega
    refine ⟨_, _, _, by decide, s2, ?_, ⟨hI.fr.step mAll (by simp), hI.lr.keep rAll (by decide), ?_, ?_, (rAll .x20 (by decide)).trans hI.x20,
      (rAll .x21 (by decide)).trans hI.x21, ?_, ?_, ?_⟩, rAll, mAll, costMono (costAdd tc (costSteps _ _)) (by change _ + 10 ≤ _; omega) (by omega)⟩
    · simp only [Result.toState, SymState.toState_pc, b120.res, E.eval, BinOp.eval, CmpOp.eval, t25, t20]
      rw [show BitVec.ofNat 64 c + 1#64 = BitVec.ofNat 64 (c + 1) from bv_ofNat_add _ _, bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
      simp only [decide_eq_true_eq]
    · intro i hi
      have := hI.digs i hi
      rw [show ADDR_WOTS_DIGS = BitVec.ofNat 64 0x1260 from rfl, bv_ofNat_add] at this ⊢
      rw [mAll _ (by intro r hr; simp at hr; rw [bv_ofNat_toNat_of_lt (by omega)]; rcases hr with rfl | rfl <;> simp only <;> omega), this]
    · intro i hi
      obtain ⟨a, b⟩ := hI.ends i hi
      have mt : ∀ n, 0x1600 ≤ n → n < 0x1780 → t.getMem (BitVec.ofNat 64 n) = s.getMem (BitVec.ofNat 64 n) := fun n h1 h2 => by
        rw [tm _ (by intro r hr; simp [hashBufRange] at hr; rw [bv_ofNat_toNat_of_lt (by omega), hr]; simp only; omega), m1]
      have mn : ∀ n, 0x1600 ≤ n → n < 0x1780 → (b120.res.toState t).getMem (BitVec.ofNat 64 n) =
          if n = 0x1618 + 16 * c then nodeLo1 e else if n = 0x1610 + 16 * c then nodeLo0 e else s.getMem (BitVec.ofNat 64 n) := fun n h1 h2 => by
        rw [m2, mt n h1 h2]
        by_cases q1 : n = 0x1618 + 16 * c
        · rw [if_pos q1, if_pos (congrArg _ q1)]
        by_cases q2 : n = 0x1610 + 16 * c
        · rw [if_neg q1, if_pos q2, if_neg (ofNat_ne (by omega) (by omega) q1), if_pos (congrArg _ q2)]
        · rw [if_neg q1, if_neg q2, if_neg (ofNat_ne (by omega) (by omega) q1), if_neg (ofNat_ne (by omega) (by omega) q2)]
      rw [mn _ (by omega) (by omega), mn _ (by omega) (by omega), a, b, List.length_append, List.length_singleton, hes]
      rcases Nat.lt_trichotomy i c with h | h | h
      · have : (es ++ [e]).getD i 0 = es.getD i 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), List.getD_eq_getElem?_getD]
        rw [this]
        constructor <;> rw [if_neg (by omega), if_neg (by omega), if_pos h, if_pos (by omega)]
      · subst h
        have : (es ++ [e]).getD i 0 = e := by subst hes; simp
        rw [this]
        constructor
        · rw [if_neg (by omega), if_pos rfl, if_pos (by omega)]
        · rw [if_pos rfl, if_pos (by omega)]
      · constructor <;> rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    · exact (tr .x23 (by decide)).trans u23
    · simp only [Result.toState, SymState.toState_getReg, b120.res, RegFile.get, E.eval, BinOp.eval, t25, t24, tn.2.2]
      rw [bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega), ← hes]
      exact hiMaskOf_or_append es e (by omega)
    · simp only [Result.toState, SymState.toState_getReg, b120.res, RegFile.get, E.eval, BinOp.eval, t25]
      exact bv_ofNat_add _ _

theorem sum_drop (ds : List Nat) (c : Nat) (h : c < ds.length) : (ds.drop c).sum = ds.getD c 0 + (ds.drop (c + 1)).sum := by
  rw [List.drop_eq_getElem_cons h, List.sum_cons, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

theorem chain_loop (V : Env s0 gd p authTop) {l tree lf : Nat} {ds : List Nat} (hl : l < 4) (hlf : lf < 1024) (hd : ∀ c < htL l, ds.getD c 0 < htW l) (hlen : ds.length = htL l) :
    ∀ (n c : Nat) (es : List Node) (s : MachineState), c + n + 1 = htL l → es.length = c → ChI s0 l tree lf ds c es s → s.pc = pcv 101 →
    SimRun verifyImage s (seqM (fun c => htChainM l tree lf c (htW l - 1 - ds.getD c 0) (ds.getD c 0) (p.chainLike (1 + htChainOff l + c))) (n + 1) c)
      (54 * (n + 1) + 21 * (ds.drop c).sum) (fun t r k => t.pc = pcv 129 ∧ (es ++ r).length = htL l ∧ ChI s0 l tree lf ds (htL l) (es ++ r) t ∧ RegsPreserved chClob s t ∧
        MemEqOutside chRng s t ∧ Cost k (54 * (n + 1) + 21 * (ds.drop c).sum) (ds.drop c).sum) := by
  intro n
  induction n with
  | zero =>
    intro c es s hn hes hI hpc
    rw [sum_drop ds c (by omega)]
    simp only [seqM, pure_bind]
    refine (SimRun.bind_flat (chain_one V hl hlf (by omega) hes (hd c (by omega)) hI hpc) (m₂ := 0) (fun t e k ht _ => simPure _ (Steps.refl t) ?_)).conseq (by omega)
      (fun _ _ _ h _ => h)
    obtain ⟨q1, q2, q3, q4, q5⟩ := ht
    rw [if_neg (by omega)] at q1
    rw [show c + 1 = htL l by omega] at q2
    exact ⟨q1, by simp; omega, q2, q3, q4, costMono (costAdd q5 (costSteps 0 0)) (by omega) (by omega)⟩
  | succ n ih =>
    intro c es s hn hes hI hpc
    rw [sum_drop ds c (by omega), seqM]
    refine (SimRun.bind_flat (chain_one V hl hlf (by omega) hes (hd c (by omega)) hI hpc) (m₂ := 54 * (n + 1) + 21 * (ds.drop (c + 1)).sum) (fun t e k ht _ => ?_)).conseq
      (by omega) (fun _ _ _ h _ => h)
    obtain ⟨q1, q2, q3, q4, q5⟩ := ht
    rw [if_pos (by omega)] at q1
    refine (SimRun.bind_flat (ih (c + 1) (es ++ [e]) t (by omega) (by simp [hes]) q2 q1) (m₂ := 0) (fun u r k' hu _ => simPure _ (Steps.refl u) ?_)).conseq (by omega)
      (fun _ _ _ h _ => h)
    obtain ⟨w1, w2, w3, w4, w5, w6⟩ := hu
    rw [List.append_assoc] at w2 w3
    exact ⟨w1, w2, w3, q3.trans w4 (fun _ h => h) (fun _ h => h), q4.trans w5, costMono (costAdd q5 (costAdd w6 (costSteps 0 0))) (by omega) (by omega)⟩

end ShrincsGolfCandidate.S2795.Machine.HtVer
