import ShrincsGolfCandidate.S2795.Machine.KTreeLeafChain
import ShrincsGolfCandidate.S2795.Machine.KTreeLeafFrame

/-! # Lane T1: the chain loop of `ht_leaf` and the leaf hash -/

namespace ShrincsGolfCandidate.S2795.Machine.TreeK

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.RepSpecs

set_option maxRecDepth 8000

theorem getD_snoc {α : Type} (xs : List α) (a d : α) (j : Nat) (hj : j < xs.length + 1) :
    (xs ++ [a]).getD j d = if j < xs.length then xs.getD j d else a := by
  split_ifs with h
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]
  · obtain rfl : j = xs.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl

/-- Where the opened values go. -/
def saveR (sv L : Nat) : Nat × Nat := if sv = 0 then (0, 0) else (sv, sv + 32 * L)

/-- Before chain `i`: `s` is the state at the entry of `ht_leaf`, `xs` the chains that are done. -/
structure LeafInv (T : TreeEnt) (F l tree lf sv : Nat) (cb : Word) (s : MachineState) (i : Nat) (xs : List (Node × Node)) (t : MachineState) : Prop where
  pc : t.pc = if i < htL l then T.ht_leaf + 0x6c#64 else T.ht_leaf2 + 0x3c#64
  regs : LeafRegs t F l tree lf sv cb i
  len : xs.length = i
  hi : t.getReg .x24 = BitVec.ofNat 64 (hiMaskOf (xs.map Prod.fst))
  keep : RegsPreserved leafAll s t
  mem : MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), saveR sv (htL l), (F - 32, F + 128)] s t
  saved : Saved leafSave F s t
  ends : ∀ j < i, t.getMem (BitVec.ofNat 64 (0x1610 + 16 * j)) = nodeLo0 (xs.getD j 0).1 ∧ t.getMem (BitVec.ofNat 64 (0x1618 + 16 * j)) = nodeLo1 (xs.getD j 0).1
  zero : ∀ n, 0x1610 + 16 * i ≤ n → n < 0x1780 → n % 8 = 0 → t.getMem (BitVec.ofNat 64 n) = 0#64
  opened : sv ≠ 0 → ∀ j < i, NodeAt t (BitVec.ofNat 64 (sv + 32 * j)) (xs.getD j 0).2

theorem leafLoop_step {image : Image} {T : TreeEnt} (hT : TreeAtK image T) {F l tree lf sv : Nat} {cb : Word} (cs ds : List Nat) (s : MachineState)
    (hl : l < 4) (hlf : lf < 4096) (hF8 : F % 8 = 0) (hFlo : 0x200020 ≤ F) (hFhi : F + 128 ≤ MEMORY_BYTES) (hsv8 : sv % 8 = 0) (hsv : sv + 704 ≤ 0x4000)
    (hcb : cb = ADDR_COEF_A ∨ cb = ADDR_COEF_B) (hcs : CoefAt s cb cs) (hds : ∀ c, ds.getD c 0 < htW l) (hw : sv ≠ 0 → 0x2000 ≤ sv ∧ WDigs s ds (htL l))
    (hop : sv ≠ 0 → T.ht_leaf2 = T.ht_leaf + 0x104#64) (i : Nat) (xs : List (Node × Node)) (t : MachineState) (hi : i < htL l) (I : LeafInv T F l tree lf sv cb s i xs t) :
    SimRun image t (oneChainM l tree lf cs ds i) (710 + 19 * (htW l - 1)) (fun u a c => LeafInv T F l tree lf sv cb s (i + 1) (xs ++ [a]) u ∧
      Cost c (900 + 21 * (htW l - 1)) (htW l - 1)) := by
  obtain ⟨hL1, hL2, hW1, hW2, _⟩ := htL_bd hl
  have hFhi' := hFhi
  unfold MEMORY_BYTES at hFhi'
  have hb : cb.toNat = 0x4100 ∨ cb.toNat = 0x4300 := by rcases hcb with rfl | rfl <;> decide
  have sR : sv = 0 ∧ saveR sv (htL l) = (0, 0) ∧ slotR sv i = (0, 0) ∨
      0x2000 ≤ sv ∧ saveR sv (htL l) = (sv, sv + 32 * htL l) ∧ slotR sv i = (sv + 32 * i, sv + 32 * i + 32) := by
    by_cases h0 : sv = 0
    · left; simp [saveR, slotR, h0]
    · right; simp [saveR, slotR, h0, (hw h0).1]
  have run := oneChain_spec hT cs ds t (by rw [I.pc, if_pos hi]) I.regs hl hlf hi hF8 hFlo hFhi hsv8 hsv hcb
    (coef_keep I.mem hcs hcb (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
                                 rcases sR with ⟨_, e, _⟩ | ⟨_, e, _⟩ <;> rw [e] <;> omega)) (hds i)
    (fun h0 => ⟨(hw h0).1, wdigs_keep I.mem (hw h0).2 hL2 (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      rcases sR with ⟨_, e, _⟩ | ⟨_, e, _⟩ <;> rw [e] <;> omega)⟩) hop
  refine (SimRun.then_steps_var (M := 10) run ?_).conseq (by omega) (fun _ _ _ h _ => h)
  rintro u a c ⟨p1, n1, r1, m1, o1, c1⟩ _
  obtain ⟨v, st, p2, r2, m2, x27, x24, g0, g1⟩ := lfH_spec hT u p1 (I.regs.keep r1) hi hL2
  refine ⟨10, 10, v, le_rfl, st, ?_, cost_mono (cost_add c1 (cost_steps _ _)) (by omega) (by omega)⟩
  have R := I.regs.keep r1
  have k : ∀ r, r ∉ [Reg.x5, .x6, .x24, .x27] → v.getReg r = u.getReg r := r2
  -- memory seen from `t`
  have M : ∀ a : Word, (a.toNat < 0x1000 ∨ 0x1060 ≤ a.toNat) → (a.toNat < 0x1610 + 16 * i ∨ 0x1620 + 16 * i ≤ a.toNat) → (a.toNat < F - 32 ∨ F ≤ a.toNat) →
      (a.toNat < F + 104 ∨ F + 128 ≤ a.toNat) → (sv = 0 ∨ a.toNat < sv + 32 * i ∨ sv + 32 * i + 32 ≤ a.toNat) → v.getMem a = t.getMem a := by
    intro a h1 h2 h3 h4 h5
    rw [m2 a (by simp only [List.forall_mem_singleton]; exact h2), m1 a]
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    rcases sR with ⟨_, _, e⟩ | ⟨_, _, e⟩ <;> rw [e] <;> omega
  have hlen := I.len
  refine ⟨p2, ⟨(k _ (by decide)).trans R.r2, (k _ (by decide)).trans R.r8, (k _ (by decide)).trans R.r9, (k _ (by decide)).trans R.r18,
    (k _ (by decide)).trans R.r19, (k _ (by decide)).trans R.r20, (k _ (by decide)).trans R.r21, (k _ (by decide)).trans R.r22, x27⟩,
    by simp [hlen], ?_, (I.keep.trans r1 (fun _ h => h) (by decide)).trans r2 (fun _ h => h) (by decide), fun a ha => ?_, fun p hp => ?_, fun j hj => ?_,
    fun n h1 h2 h3 => ?_, fun h0 j hj => ?_⟩
  · rw [x24, r1 .x24 (by decide), I.hi, n1.2.2, List.map_append, List.map_singleton, ← hiMaskOf_or_append _ _ (by rw [List.length_map]; omega),
      List.length_map, hlen]
  · have ha' := ha
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha'
    rw [M a (by omega) (by omega) (by omega) (by omega) (by rcases sR with ⟨_, e, _⟩ | ⟨_, e, _⟩ <;> rw [e] at ha' <;> omega), I.mem a ha]
  · have h104 : p.2 ≤ 96 := by revert p; decide
    rw [M _ (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega), I.saved p hp]
  · rw [getD_snoc _ _ _ _ (by omega), hlen]
    split_ifs with h
    · rw [M _ (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega),
        M _ (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega)]
      exact I.ends j h
    · obtain rfl : j = i := by omega
      exact ⟨g0.trans n1.1, g1.trans n1.2.1⟩
  · rw [M _ (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega)]
    exact I.zero n (by omega) h2 h3
  · have hlo := (hw h0).1
    rw [getD_snoc _ _ _ _ (by omega), hlen]
    split_ifs with h
    · obtain ⟨o0, o8, o16⟩ := I.opened h0 j h
      refine ⟨?_, ?_, ?_⟩ <;> rw [M _ (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega)] <;> assumption
    · obtain rfl : j = i := by omega
      exact (o1 h0).of_memEqOutside m2 (by simp only [List.forall_mem_singleton]; natw; omega) (by simp only [List.forall_mem_singleton]; natw; omega)
        (by simp only [List.forall_mem_singleton]; natw; omega)

shrincs_block wlfBr := symRun {} (CODE_sg_wots_leaf_fin.take 2) SG_PC_wots_leaf_fin 10
shrincs_block wlfRep := symRun {} ((CODE_sg_wots_leaf_fin.drop 2).take 1) (SG_PC_wots_leaf_fin + 8#64) 10
shrincs_block wlfRed := symRun {} ((CODE_sg_wots_leaf_fin.drop 3).take 1) (SG_PC_wots_leaf_fin + 12#64) 10

theorem htLeafExtra_cases (l : Nat) : htLeafExtra l = 0 ∨ htLeafExtra l = 1 := by
  unfold htLeafExtra; split_ifs <;> simp

theorem repHashM_wotsLeaf_second (l tree lf : Nat) (es : List Node) :
    repHashM (htLeafExtra l) (wireWotsLeaf l tree lf es) (wireWotsLeafRep l tree lf) =
      (hQuery (wireWotsLeaf l tree lf es) >>= secondM (htLeafExtra l) (wireWotsLeafRep l tree lf 0)) := by
  rcases htLeafExtra_cases l with h | h
  · rw [h, repHashM_zero]
    have : secondM 0 (wireWotsLeafRep l tree lf 0) = pure := by funext x; rfl
    rw [this, bind_pure]
  · rw [h, repHashM_one]; rfl

/-- Dispatch from `ht_leaf[96]` to `rep_nodem` (even layers in sign) or `hout_nodem` (odd layers). -/
theorem leafFin_steps {image : Image} {T : TreeEnt} (hT : TreeAtK image T) {l : Nat} (hl : l < 4) (hfin : LeafFinOk T l)
    (s : MachineState) (hpc : s.pc = T.ht_leaf2 + 0x78#64) (hx8 : s.getReg .x8 = BitVec.ofNat 64 l) :
    ∃ u k, k ≤ 4 ∧ Steps image s k k u ∧ u.pc = (if htLeafExtra l = 1 then T.core + CORE_rep_nodem else T.core + CORE_hout_nodem) ∧
      u.getReg .x1 &&& ~~~1#64 = T.ht_leaf2 + 0x7c#64 ∧ RegsPreserved [.x1, .x5, .x6, .x13] s u ∧ ∀ a, u.getMem a = s.getMem a := by
  obtain ⟨t3, a3, p3, ra3, r3, m3⟩ := call_step hT.ht_leaf_c4 s hpc
  have ra3' : t3.getReg .x1 &&& ~~~1#64 = T.ht_leaf2 + 0x7c#64 := by rw [ra3, BitVec.add_assoc]; rfl
  rcases hT.leaf_fin_at with hEq | ⟨hCore, hPc, hCode⟩
  · have h0 : htLeafExtra l = 0 := by
      rcases hfin with h | ⟨hc, hp⟩
      · exact h
      · rw [hc, hp] at hEq; exact absurd hEq (by decide)
    refine ⟨t3, 1, by decide, a3, ?_, ra3', r3.mono (by decide), m3⟩
    rw [p3, hEq, h0]; rfl
  · have t3pc : t3.pc = SG_PC_wots_leaf_fin := p3.trans hPc
    have t3x8 : t3.getReg .x8 = BitVec.ofNat 64 l := (r3 .x8 (by decide)).trans hx8
    have hCode' : CodeAt image SG_PC_wots_leaf_fin CODE_sg_wots_leaf_fin := hPc ▸ hCode
    have st1 := symRun_sound wlfBr (CodeAt.sub hCode' 0 2 (by decide)) t3 t3pc (by simp [Result.obligs, wlfBr.res, Oblig.all])
    set t4 := wlfBr.res.toState t3 with ht4
    have r4' : RegsPreserved [.x5] t3 t4 := SymState.regsPreserved rfl t3 _
    have r4 : RegsPreserved [.x1, .x5, .x6, .x13] s t4 :=
      (r3.mono (by decide)).trans r4' (fun _ h => h) (by decide)
    have m4 : ∀ a, t4.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl t3 _ a).trans (m3 a)
    have ra4 : t4.getReg .x1 &&& ~~~1#64 = T.ht_leaf2 + 0x7c#64 := by
      rw [r4' .x1 (by decide)]; exact ra3'
    have hbr : t4.pc = if htLeafExtra l = 1 then SG_PC_wots_leaf_fin + 8#64 else SG_PC_wots_leaf_fin + 12#64 := by
      simp only [ht4, Result.toState, SymState.toState_pc, wlfBr.res, E.eval, BinOp.eval, CmpOp.eval, t3x8]
      interval_cases l <;> decide
    rcases htLeafExtra_cases l with h0 | h1
    · rw [h0] at hbr ⊢
      have st2 := symRun_sound wlfRed (by simpa using CodeAt.sub hCode' 3 1 (by decide)) t4 hbr (by simp [Result.obligs, wlfRed.res, Oblig.all])
      have r5' : RegsPreserved [] t4 (wlfRed.res.toState t4) := SymState.regsPreserved rfl t4 _
      refine ⟨wlfRed.res.toState t4, 4, le_rfl, (a3.trans st1).trans st2, ?_, ?_,
        r4.trans r5' (fun _ h => h) (by decide),
        fun a => (SymState.memEq_of_nil rfl t4 _ a).trans (m4 a)⟩
      · rw [hCore]; simp only [Result.toState, SymState.toState_pc, wlfRed.res, E.eval]; decide
      · rw [r5' .x1 (by decide)]; exact ra4
    · rw [h1] at hbr ⊢
      have st2 := symRun_sound wlfRep (by simpa using CodeAt.sub hCode' 2 1 (by decide)) t4 hbr (by simp [Result.obligs, wlfRep.res, Oblig.all])
      have r5' : RegsPreserved [] t4 (wlfRep.res.toState t4) := SymState.regsPreserved rfl t4 _
      refine ⟨wlfRep.res.toState t4, 4, le_rfl, (a3.trans st1).trans st2, ?_, ?_,
        r4.trans r5' (fun _ h => h) (by decide),
        fun a => (SymState.memEq_of_nil rfl t4 _ a).trans (m4 a)⟩
      · rw [hCore]; simp only [Result.toState, SymState.toState_pc, wlfRep.res, E.eval]; decide
      · rw [r5' .x1 (by decide)]; exact ra4

/-- Leaf hash and exit, after all chains. -/
theorem leafTail_spec {image : Image} {T : TreeEnt} (hT : TreeAtK image T) {F l tree lf sv : Nat} {cb : Word} (s : MachineState)
    (hl : l < 4) (hfin : LeafFinOk T l) (hlf : lf < 4096) (hF8 : F % 8 = 0) (hFlo : 0x200020 ≤ F) (hFhi : F + 128 ≤ MEMORY_BYTES) (hsv : sv + 704 ≤ 0x4000)
    (hw : sv ≠ 0 → 0x2000 ≤ sv) (hsp : s.getReg .x2 = BitVec.ofNat 64 (F + 128)) (xs : List (Node × Node)) (t : MachineState)
    (I : LeafInv T F l tree lf sv cb s (htL l) xs t) :
    SimRun image t (repHashM (htLeafExtra l) (wireWotsLeaf l tree lf (xs.map Prod.fst)) (wireWotsLeafRep l tree lf)) 65 (fun u ans c =>
      u.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved callerClob s u ∧
      MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), saveR sv (htL l), (F - 32, F + 128)] s u ∧ NodeRegs u .x10 .x11 .x12 (merkleNodeOf (htLeafExtra l) ans) ∧
      (sv ≠ 0 → ∀ j < htL l, NodeAt u (BitVec.ofNat 64 (sv + 32 * j)) (xs.getD j 0).2) ∧ Cost c 100 (6 + htLeafExtra l)) := by
  obtain ⟨hL1, hL2, hW1, hW2, _⟩ := htL_bd hl
  have hFhi' := hFhi
  unfold MEMORY_BYTES at hFhi'
  have hlen := I.len
  have hhm : hiMaskOf (xs.map Prod.fst) < 2 ^ 24 :=
    lt_of_lt_of_le (hiMaskOf_lt_pow _) (Nat.pow_le_pow_right (by decide) (by rw [List.length_map]; omega))
  obtain ⟨t1, a1, p1, r1, m1, x5, x10, x11, x12, g0, g8⟩ := lfQ_spec hT t (by rw [I.pc, if_neg (by omega)]) I.regs hl hlf _ hhm I.hi
  have hf : fetch image t1 = some (.base .ECALL) := by
    rw [CodeAt.fetch_at hT.ht_leaf_s4t 14 0x00000073#32 rfl t1 (by rw [p1, BitVec.add_assoc]; rfl), decode_ecall]
  have hv : hashArgumentsValid t1 = true :=
    hashArgumentsValid_of t1 ADDR_WBUF ADDR_HOUT 6 x10 x11 x12 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hq : hashInput t1 = wireWotsLeaf l tree lf (xs.map Prod.fst) := by
    unfold wireWotsLeaf wireCircuit
    apply hashInput_eq_mkQuery t1 ADDR_WBUF 6 (by decide) _ x10 x11 (by decide) (by decide)
    intro j hj
    rw [show ADDR_WBUF + BitVec.ofNat 64 (8 * j) = BitVec.ofNat 64 (0x1600 + 8 * j) from (BitVec.ofNat_add _ _).symm]
    by_cases hj0 : j = 0
    · subst hj0; exact g0
    by_cases hj1 : j = 1
    · subst hj1; exact g8
    simp only [hj0, hj1, if_false]
    rw [m1 _ (by simp only [List.forall_mem_singleton]; natw; omega)]
    unfold nodesPayloadWord
    by_cases hlt : (j - 2) / 2 < htL l
    · have hge : (xs.map Prod.fst)[(j - 2) / 2]? = some (xs.getD ((j - 2) / 2) 0).1 := by
        rw [List.getElem?_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
      rw [hge]
      dsimp only
      have e := I.ends _ hlt
      split_ifs with hp
      · rw [show 0x1600 + 8 * j = 0x1610 + 16 * ((j - 2) / 2) by omega]; exact e.1
      · rw [show 0x1600 + 8 * j = 0x1618 + 16 * ((j - 2) / 2) by omega]; exact e.2
    · rw [List.getElem?_eq_none (by rw [List.length_map]; omega)]
      exact I.zero _ (by omega) (by omega) (by omega)
  rw [repHashM_wotsLeaf_second]
  have h1 := SimRun.steps_then a1 (SimRun.of_hash hf x5 hv hq)
  refine (VfCommonHelpers.SimRun.bind_flat (m₂ := 49) h1 (fun u x c hu _ => ?_)).conseq (by decide) (fun _ _ _ h _ => h)
  obtain ⟨c1, ⟨rfl, rfl⟩, _, rfl⟩ := hu
  have hwo := writeHash_getMem_words t1 x
  rw [x12] at hwo
  have m2 : MemEqOutside [(0x1040, 0x1060)] t1 (writeHash t1 x) := fun a ha => by
    simp only [List.forall_mem_singleton] at ha
    apply writeHash_getMem_ne <;> rw [x12] <;> rintro rfl <;> revert ha <;> decide
  have r2 : RegsPreserved [] t1 (writeHash t1 x) := writeHash_regsPreserved [] t1 x
  have hwx8 : (writeHash t1 x).getReg .x8 = BitVec.ofNat 64 l := (r2 .x8 (by decide)).trans ((r1 .x8 (by decide)).trans I.regs.r8)
  obtain ⟨t3, k3, hk3, st3, p3, ra3, r3, m3⟩ := leafFin_steps hT hl hfin (writeHash t1 x) (by rw [writeHash_pc, p1, BitVec.add_assoc]; rfl) hwx8
  have hbuf0 : (writeHash t1 x).getMem ADDR_WBUF = packHdr0 0 KIND_WOTS_LEAF l lf 0 0 (hiMaskOf (xs.map Prod.fst)) :=
    (m2 ADDR_WBUF (by simp only [List.forall_mem_singleton]; decide)).trans g0
  have hbuf8 : (writeHash t1 x).getMem (ADDR_WBUF + 8#64) = BitVec.ofNat 64 tree :=
    (m2 (ADDR_WBUF + 8#64) (by simp only [List.forall_mem_singleton]; decide)).trans g8
  have htail := bufTail_spec (repAt_of_core hT.core) hT.core.hout_nodem (htLeafExtra l) (htLeafExtra_cases l) (writeHash t1 x) t3 k3 st3 p3
    ADDR_WBUF (Or.inr rfl) r3 m3 KIND_WOTS_LEAF l tree lf 0 (hiMaskOf (xs.map Prod.fst)) (by decide) x
    ((r2 .x10 (by decide)).trans x10) ((r2 .x12 (by decide)).trans x12) hbuf0 hbuf8 hwo.1 hwo.2.1 hwo.2.2.1 hwo.2.2.2
  have he_le : htLeafExtra l ≤ 1 := by rcases htLeafExtra_cases l with h | h <;> omega
  refine (SimRun.then_steps_var (M := 12) htail ?_).conseq (by omega) (fun _ _ _ h _ => h)
  rintro t4 ans c2 ⟨p4, v0, v1, v2, _, r4, m4, rfl⟩ _
  have R4 : RegsPreserved callerClob t t4 :=
    (r1.trans r2 (fun _ h => h) (by decide)).trans r4 (fun _ h => h) (by decide)
  have M4 : MemEqOutside [(0x1040, 0x1060), (0x1600, 0x1640)] t t4 := fun a ha => by
    have ha1 : a.toNat < 0x1040 ∨ 0x1060 ≤ a.toNat := ha (0x1040, 0x1060) (by simp)
    have ha2 : a.toNat < 0x1600 ∨ 0x1640 ≤ a.toNat := ha (0x1600, 0x1640) (by simp)
    rw [m4 a (by intro r hr; simp only [repRange, ADDR_WBUF, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> simp only [BitVec.reduceToNat] <;> omega),
      m2 a (by simp only [List.forall_mem_singleton]; exact ha1),
      m1 a (by simp only [List.forall_mem_singleton]; omega)]
  have sv4 : Saved leafSave F s t4 := I.saved.keep M4 (by decide) (by omega)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega) (by decide)
  obtain ⟨t5, a5, p5, r5, m5, v5, s5⟩ := lfX_spec hT t4 (p4.trans ra3) ((R4 _ (by decide)).trans I.regs.r2) hF8 hFhi
  have S5 : ∀ p ∈ leafSave, t5.getReg p.1 = s.getReg p.1 := fun p hp => (s5 p hp).trans (sv4 p hp)
  refine ⟨12, 12, t5, le_rfl, a5, ?_, ?_, fun a ha => ?_, ⟨?_, ?_, ?_⟩, fun h0 j hj => ?_, ?_⟩
  · rw [p5, S5 (.x1, 0) (by decide)]
  · have sub1 : ∀ r ∈ Reg.x2 :: leafSave.map Prod.fst, r ∈ leafAll := by decide
    have sub2 : ∀ r ∈ leafAll, r ∈ callerClob ∨ r = .x2 ∨ r ∈ leafSave.map Prod.fst := by decide
    have R5 : ∀ r, r ∉ leafAll → t5.getReg r = s.getReg r := fun r hr =>
      ((r5 r (fun h => hr (sub1 r h))).trans (R4 r (fun h => hr (by simp [leafAll, h])))).trans (I.keep r hr)
    intro r hr
    by_cases h2 : r = .x2
    · subst h2; exact v5.trans hsp.symm
    by_cases h3 : r ∈ leafSave.map Prod.fst
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h3
      exact S5 p hp
    · refine R5 r fun h => ?_
      rcases sub2 r h with h | h | h
      exacts [hr h, h2 h, h3 h]
  · have ha' := ha
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha'
    rw [m5, M4 a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega), I.mem a ha]
  · exact (r5 _ (by decide)).trans v0
  · exact (r5 _ (by decide)).trans v1
  · exact (r5 _ (by decide)).trans v2
  · have := hw h0
    refine (I.opened h0 j hj).of_memEqOutside (fun a ha => (m5 a).trans (M4 a ha)) ?_ ?_ ?_ <;>
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] <;> natw <;> omega
  · unfold Cost ExecCost.add
    simp only [blocks_wireWotsLeaf, WOTS_LEAF_BLOCKS, ORACLE_QUERY_RISCV_CYCLES]
    omega

end ShrincsGolfCandidate.S2795.Machine.TreeK
