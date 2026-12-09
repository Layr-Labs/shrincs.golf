import ShrincsGolfCandidate.S2795.Machine.TreeLeafChain
import ShrincsGolfCandidate.S2795.Machine.TreeLeafFrame

/-! # Lane T1: the chain loop of `ht_leaf` and the leaf hash -/

namespace ShrincsGolfCandidate.S2795.Machine.TreeT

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
  pc : t.pc = T.ht_leaf + if i < htL l then 0x6c#64 else 0x140#64
  regs : LeafRegs t F l tree lf sv cb i
  len : xs.length = i
  hi : t.getReg .x24 = BitVec.ofNat 64 (hiMaskOf (xs.map Prod.fst))
  keep : RegsPreserved leafAll s t
  mem : MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), saveR sv (htL l), (F - 32, F + 128)] s t
  saved : Saved leafSave F s t
  ends : ∀ j < i, t.getMem (BitVec.ofNat 64 (0x1610 + 16 * j)) = nodeLo0 (xs.getD j 0).1 ∧ t.getMem (BitVec.ofNat 64 (0x1618 + 16 * j)) = nodeLo1 (xs.getD j 0).1
  zero : ∀ n, 0x1610 + 16 * i ≤ n → n < 0x1780 → n % 8 = 0 → t.getMem (BitVec.ofNat 64 n) = 0#64
  opened : sv ≠ 0 → ∀ j < i, NodeAt t (BitVec.ofNat 64 (sv + 32 * j)) (xs.getD j 0).2

theorem leafLoop_step {image : Image} {T : TreeEnt} (hT : TreeAt image T) {F l tree lf sv : Nat} {cb : Word} (cs ds : List Nat) (s : MachineState)
    (hl : l < 4) (hlf : lf < 4096) (hF8 : F % 8 = 0) (hFlo : 0x200020 ≤ F) (hFhi : F + 128 ≤ MEMORY_BYTES) (hsv8 : sv % 8 = 0) (hsv : sv + 704 ≤ 0x4000)
    (hcb : cb = ADDR_COEF_A ∨ cb = ADDR_COEF_B) (hcs : CoefAt s cb cs) (hds : ∀ c, ds.getD c 0 < htW l) (hw : sv ≠ 0 → 0x2000 ≤ sv ∧ WDigs s ds (htL l))
    (i : Nat) (xs : List (Node × Node)) (t : MachineState) (hi : i < htL l) (I : LeafInv T F l tree lf sv cb s i xs t) :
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
      rcases sR with ⟨_, e, _⟩ | ⟨_, e, _⟩ <;> rw [e] <;> omega)⟩)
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

theorem htLeafExtra_cases : ∀ l : Nat, htLeafExtra l = 0 ∨ htLeafExtra l = 1
  | 3 => Or.inr rfl
  | 0 | 1 | 2 | _ + 4 => Or.inl rfl

theorem repHashM_wotsLeaf_second (l tree lf : Nat) (es : List Node) :
    repHashM (htLeafExtra l) (wireWotsLeaf l tree lf es) (wireWotsLeafRep l tree lf) =
      (hQuery (wireWotsLeaf l tree lf es) >>= secondM (htLeafExtra l) (wireWotsLeafRep l tree lf 0)) := by
  rcases htLeafExtra_cases l with h | h
  · rw [h, repHashM_zero]
    have : secondM 0 (wireWotsLeafRep l tree lf 0) = pure := by funext x; rfl
    rw [this, bind_pure]
  · rw [h, repHashM_one]; rfl

def lfTail : List (BitVec 32) := [0x00300293#32, 0x00540463#32]
shrincs_block lfTailSym := symRun {} lfTail 0x1000#64 10

/-- Dispatch from `ht_leaf + 0x17c` to `rep_nodem` (`l = 3`) or `hout_nodem` (`l < 3`). -/
theorem leafPick_spec {image : Image} {T : TreeEnt} (hT : TreeAt image T) {l : Nat} (hl : l < 4)
    (htail : T.leaf_tail = T.core + CORE_rep_nodem → l = 3)
    (s : MachineState) (hpc : s.pc = T.ht_leaf + 0x17c#64) (h8 : s.getReg .x8 = BitVec.ofNat 64 l) :
    ∃ u k, k ≤ 4 ∧ Steps image s k k u ∧
      u.pc = (if htLeafExtra l = 1 then T.core + CORE_rep_nodem else T.core + CORE_hout_nodem) ∧
      u.getReg .x1 &&& ~~~1#64 = T.ht_leaf + 0x180#64 ∧
      RegsPreserved [.x1, .x5, .x6, .x13] s u ∧ ∀ a, u.getMem a = s.getMem a := by
  obtain ⟨t3, a3, p3, ra3, r3, m3⟩ := call_step hT.ht_leaf_c4 s hpc
  have ra3' : t3.getReg .x1 &&& ~~~1#64 = T.ht_leaf + 0x180#64 := by rw [ra3, BitVec.add_assoc]; rfl
  rcases hT.ht_leaf_tail with hrep | ⟨hcode, hj0, hj1⟩
  · have hl3 : l = 3 := htail hrep
    subst hl3
    exact ⟨t3, 1, by decide, a3, by rw [p3, hrep]; simp [htLeafExtra], ra3', r3.mono (by decide), m3⟩
  · have a3a := symRun_reloc lfTailSym rfl hcode t3 p3 (by simp [Result.obligs, lfTailSym.res, Oblig.all])
    set t3a := lfTailSym.res.st.toState t3 (lfTailSym.res.pc.eval t3 + (T.leaf_tail - 0x1000#64)) with ht3a
    have h8' : t3.getReg .x8 = BitVec.ofNat 64 l := (r3 .x8 (by decide)).trans h8
    have r3a : RegsPreserved [.x5] t3 t3a := SymState.regsPreserved rfl t3 _
    have m3a : ∀ a, t3a.getMem a = t3.getMem a := SymState.memEq_of_nil rfl t3 _
    have p3a : t3a.pc = T.leaf_tail + (if l = 3 then 12#64 else 8#64) := by
      simp only [ht3a, SymState.toState_pc, lfTailSym.res, E.eval, CmpOp.eval, BinOp.eval, h8']
      rcases layer_cases hl with rfl | rfl | rfl | rfl <;>
        exact bv_reloc_eq T.leaf_tail _ _ (by decide)
    have ra3a : t3a.getReg .x1 &&& ~~~1#64 = T.ht_leaf + 0x180#64 := by
      rw [r3a .x1 (by decide), ra3']
    have hsteps : lfTailSym.res.steps = 2 ∧ lfTailSym.res.cycles = 2 := ⟨rfl, rfl⟩
    by_cases hl3 : l = 3
    · subst hl3
      rw [if_pos rfl] at p3a
      obtain ⟨t4, a4, p4, r4, m4⟩ := jump_step hj1 t3a p3a
      exact ⟨t4, 4, le_rfl, Steps.of_eq ((a3.trans a3a).trans a4) (by omega) (by omega),
        by rw [p4]; simp [htLeafExtra], by rw [r4 .x1 (by decide), ra3a],
        (r3.trans r3a (c := [.x1, .x5, .x6, .x13]) (by decide) (by decide)).trans r4 (fun _ h => h) (by decide),
        fun a => (m4 a).trans ((m3a a).trans (m3 a))⟩
    · rw [if_neg hl3] at p3a
      have hex : htLeafExtra l = 0 := by
        rcases layer_cases hl with rfl | rfl | rfl | rfl <;> first | rfl | exact absurd rfl hl3
      obtain ⟨t4, a4, p4, r4, m4⟩ := jump_step hj0 t3a p3a
      exact ⟨t4, 4, le_rfl, Steps.of_eq ((a3.trans a3a).trans a4) (by omega) (by omega),
        by rw [p4, hex]; simp, by rw [r4 .x1 (by decide), ra3a],
        (r3.trans r3a (c := [.x1, .x5, .x6, .x13]) (by decide) (by decide)).trans r4 (fun _ h => h) (by decide),
        fun a => (m4 a).trans ((m3a a).trans (m3 a))⟩

/-- Leaf hash and exit, after all chains. -/
theorem leafTail_spec {image : Image} {T : TreeEnt} (hT : TreeAt image T) {F l tree lf sv : Nat} {cb : Word} (s : MachineState)
    (hl : l < 4) (hlf : lf < 4096) (hF8 : F % 8 = 0) (hFlo : 0x200020 ≤ F) (hFhi : F + 128 ≤ MEMORY_BYTES) (hsv : sv + 704 ≤ 0x4000)
    (hw : sv ≠ 0 → 0x2000 ≤ sv) (hsp : s.getReg .x2 = BitVec.ofNat 64 (F + 128)) (xs : List (Node × Node)) (t : MachineState)
    (I : LeafInv T F l tree lf sv cb s (htL l) xs t)
    (htail : T.leaf_tail = T.core + CORE_rep_nodem → l = 3) :
    SimRun image t (repHashM (htLeafExtra l) (wireWotsLeaf l tree lf (xs.map Prod.fst)) (wireWotsLeafRep l tree lf)) 65 (fun u ans c =>
      u.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved callerClob s u ∧
      MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), saveR sv (htL l), (F - 32, F + 128)] s u ∧
      NodeRegs u .x10 .x11 .x12 (merkleNodeOf (htLeafExtra l) ans) ∧
      (sv ≠ 0 → ∀ j < htL l, NodeAt u (BitVec.ofNat 64 (sv + 32 * j)) (xs.getD j 0).2) ∧ Cost c 100 7) := by
  obtain ⟨hL1, hL2, hW1, hW2, _⟩ := htL_bd hl
  have hFhi' := hFhi
  unfold MEMORY_BYTES at hFhi'
  have hlen := I.len
  have hhm : hiMaskOf (xs.map Prod.fst) < 2 ^ 24 :=
    lt_of_lt_of_le (hiMaskOf_lt_pow _) (Nat.pow_le_pow_right (by decide) (by rw [List.length_map]; omega))
  obtain ⟨t1, a1, p1, r1, m1, x5, x10, x11, x12, g0, g8⟩ := lfQ_spec hT t (by rw [I.pc, if_neg (by omega)]) I.regs hl hlf _ hhm I.hi
  have hf : fetch image t1 = some (.base .ECALL) := by
    rw [CodeAt.fetch_at hT.ht_leaf_s4 24 0x00000073#32 rfl t1 (by rw [p1, BitVec.add_assoc]; rfl), decode_ecall]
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
  refine steps_run (m := 1 + (37 + 12)) a1 ?_ (by decide)
  refine VfCommonHelpers.SimRun.bind_flat (SimRun.of_hash hf x5 hv hq) ?_
  rintro u x c1 ⟨rfl, rfl⟩ _
  have hwo := writeHash_getMem_words t1 x
  rw [x12] at hwo
  have m2 : MemEqOutside [(0x1040, 0x1060)] t1 (writeHash t1 x) := fun a ha => by
    simp only [List.forall_mem_singleton] at ha
    apply writeHash_getMem_ne <;> rw [x12] <;> rintro rfl <;> revert ha <;> decide
  have h8 : (writeHash t1 x).getReg .x8 = BitVec.ofNat 64 l := by
    rw [writeHash_getReg, r1 .x8 (by decide), I.regs.r8]
  obtain ⟨t4, k, hk, a4, p4, ra4, r4, m4⟩ := leafPick_spec hT hl htail (writeHash t1 x) (by rw [writeHash_pc, p1, BitVec.add_assoc]; rfl) h8
  have hb0 : (writeHash t1 x).getMem ADDR_WBUF = packHdr0 0 KIND_WOTS_LEAF l lf 0 0 (hiMaskOf (xs.map Prod.fst)) :=
    (m2 ADDR_WBUF (by simp only [List.forall_mem_singleton]; decide)).trans g0
  have hb8 : (writeHash t1 x).getMem (ADDR_WBUF + 8#64) = BitVec.ofNat 64 tree :=
    (m2 (ADDR_WBUF + 8#64) (by simp only [List.forall_mem_singleton]; decide)).trans
      (by rw [show ADDR_WBUF + 8#64 = BitVec.ofNat 64 0x1608 from rfl]; exact g8)
  have he := htLeafExtra_cases l
  have tail := bufTail_spec (repAt_of_core hT.core) hT.core.hout_nodem (htLeafExtra l) he (writeHash t1 x) t4 k a4 p4
    ADDR_WBUF (Or.inr rfl) r4 m4 KIND_WOTS_LEAF l tree lf 0 (hiMaskOf (xs.map Prod.fst)) (by decide) x
    (by rw [writeHash_getReg]; exact x10) (by rw [writeHash_getReg]; exact x12) hb0 hb8 hwo.1 hwo.2.1 hwo.2.2.1 hwo.2.2.2
  refine (SimRun.then_steps_var (M := 12) (tail.conseq (m₂ := 37) (by rcases he with h | h <;> rw [h] <;> omega) (fun _ _ _ h _ => h)) ?_).conseq le_rfl (fun _ _ _ h _ => h)
  rintro t4' ans c2 ⟨p4', v0, v1, v2, _, r4', m4', rfl⟩ _
  have R4 : RegsPreserved callerClob t t4' :=
    (r1.trans (writeHash_regsPreserved [] t1 x) (fun _ h => h) (by decide)).trans r4' (fun _ h => h) (by decide)
  have M4 : MemEqOutside [(0x1040, 0x1060), (0x1600, 0x1640)] t t4' := fun a ha => by
    have ha' := ha
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha'
    rw [m4' a (by simp only [repRange, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
          show ADDR_WBUF.toNat = 0x1600 from rfl]; omega),
      m2 a (by simp only [List.forall_mem_singleton]; omega),
      m1 a (by simp only [List.forall_mem_singleton]; omega)]
  have sv4 : Saved leafSave F s t4' := I.saved.keep M4 (by decide) (by omega)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega) (by decide)
  obtain ⟨t5, a5, p5, r5, m5, v5, s5⟩ := lfX_spec hT t4' (p4'.trans ra4) ((R4 _ (by decide)).trans I.regs.r2) hF8 hFhi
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
    rcases he with e | e <;> rw [e] <;> omega

end ShrincsGolfCandidate.S2795.Machine.TreeT
