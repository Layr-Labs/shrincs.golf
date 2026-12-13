import ShrincsGolfCandidate.Match.Machine.Hash
import ShrincsGolfCandidate.Match.Machine.TreeLeafLay
import ShrincsGolfCandidate.S2795.Machine.TreeLeafFrame

section E1TreeLeafBase

/-! # Lanes T1 and T2: tools (calls, loops over `seqM`, framing, hidden results) -/

namespace ShrincsGolfCandidate.S2769.Machine.TreeT

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.S2769.Fold (foldA foldM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine

open ShrincsGolfCandidate.S2795.Machine.TreeT

set_option maxRecDepth 8000

theorem coef_keep {rs : List (Nat × Nat)} {s t : MachineState} {b : Word} {cs : List Nat} (hm : MemEqOutside rs s t) (h : CoefAt s b cs)
    (hb : CBuf b) (ho : ∀ rng ∈ rs, b.toNat + 808 ≤ rng.1 ∨ rng.2 ≤ b.toNat) : CoefAt t b cs := by
  have hb' : b.toNat = 0x5c00 ∨ b.toNat = 0x6000 ∨ b.toNat = 0x6400 := by rcases hb with rfl | rfl | rfl <;> decide
  have hl := h.len
  refine ⟨h.pos, h.len, h.lt, fun i hi => ?_, (hm _ fun rng hr => ?_).trans h.last⟩
  · refine (h.mem i hi).of_memEqOutside hm ?_ ?_ ?_ <;> intro rng hr <;> have := ho rng hr <;>
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega
  · have := ho rng hr; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-! ### Shape of the layers -/

theorem htL_bd {l : Nat} (hl : l < 4) : 21 ≤ htL l ∧ htL l ≤ 22 ∧ 43 ≤ htW l ∧ htW l ≤ 55 ∧ foldA l + 3 = htL l ∧ 2 * foldM l = foldA l + htL l % 21 := by
  rcases layer_cases hl with rfl | rfl | rfl | rfl <;> decide

theorem htN_bd {l : Nat} (hl : l < 4) : htN l ≤ 992 := by
  rcases layer_cases hl with rfl | rfl | rfl | rfl <;> decide

theorem merkle_lt (ans : BitVec 256) : (merkleNodeOf ans).toNat < MERKLE_RADIX := inMerkle_merkleNodeOf ans

theorem htChainM_add (l tree lf ch : Nat) : ∀ a b st nd, htChainM l tree lf ch st (a + b) nd =
    htChainM l tree lf ch st a nd >>= fun mid => htChainM l tree lf ch (st + a) b mid := by
  intro a
  induction a with
  | zero => intro b st nd; simp [htChainM]
  | succ a ih =>
    intro b st nd
    rw [Nat.succ_add]
    simp only [htChainM, bind_assoc]
    refine bind_congr fun ans => ?_
    rw [ih, show st + 1 + a = st + (a + 1) by omega]

theorem foldChainM_add (l tree lf ch : Nat) (es : List Node) : ∀ a b st nd, Scheme.Fold.foldChainM l tree lf ch es st (a + b) nd =
    Scheme.Fold.foldChainM l tree lf ch es st a nd >>= fun mid => Scheme.Fold.foldChainM l tree lf ch es (st + a) b mid := by
  intro a
  induction a with
  | zero => intro b st nd; simp [Scheme.Fold.foldChainM]
  | succ a ih =>
    intro b st nd
    rw [Nat.succ_add]
    simp only [Scheme.Fold.foldChainM, bind_assoc]
    refine bind_congr fun ans => ?_
    rw [ih, show st + 1 + a = st + (a + 1) by omega]

/-- `seqM_run` with other costs for the first round. -/
theorem seqM_run_first {image : Image} {α : Type} {f : Nat → OracleComp HashSpec α} {I : Nat → List α → MachineState → Prop} {n m K B m0 K0 : Nat}
    (hstep : ∀ i xs s, i < n → I i xs s → SimRun image s (f i) m (fun t a c => I (i + 1) (xs ++ [a]) t ∧ Cost c K B)) (k i : Nat) (xs : List α) (s : MachineState) (hi : i + (k + 1) = n)
    (h0 : SimRun image s (f i) m0 (fun t a c => I (i + 1) (xs ++ [a]) t ∧ Cost c K0 B)) :
    SimRun image s (seqM f (k + 1) i) (m0 + k * m) (fun t as c => I n (xs ++ as) t ∧ Cost c (K0 + k * K) ((k + 1) * B)) := by
  rw [seqM]
  refine VfCommonHelpers.SimRun.bind_flat (m₂ := k * m) h0 (fun t a c ⟨h1, h2⟩ _ => ?_)
  have h3 := (seqM_run hstep k (i + 1) (xs ++ [a]) t (by omega) h1).map (fun as => a :: as)
  rw [map_eq_bind_pure_comp] at h3
  refine h3.conseq le_rfl ?_
  rintro u as c' ⟨as', ⟨h4, h5⟩, rfl⟩ _
  exact ⟨by simpa using h4, cost_mono (cost_add h2 h5) le_rfl (by rw [Nat.succ_mul]; omega)⟩

theorem hiMaskOf_append (a b : List Node) : hiMaskOf (a ++ b) = hiMaskOf a + 2 ^ a.length * hiMaskOf b := by
  induction b using List.reverseRecOn with
  | nil => simp [hiMaskOf]
  | append_singleton b x ih => rw [← List.append_assoc, hiMaskOf_append_singleton, ih, hiMaskOf_append_singleton, List.length_append, pow_add]; ring

end ShrincsGolfCandidate.S2769.Machine.TreeT

end E1TreeLeafBase

section E1TreeLeafBlocks

/-! # Lane T1: straight-line blocks of `ht_leaf` -/

namespace ShrincsGolfCandidate.S2769.Machine.TreeT

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine

open ShrincsGolfCandidate.S2795.Machine.TreeT

set_option maxRecDepth 8000

/-- Registers that `ht_leaf` keeps during its loop. `F` is its stack frame. -/
structure LeafRegs (t : MachineState) (F l tree lf sv : Nat) (cb : Word) (c : Nat) : Prop where
  r2 : t.getReg .x2 = BitVec.ofNat 64 F
  r8 : t.getReg .x8 = BitVec.ofNat 64 l
  r9 : t.getReg .x9 = BitVec.ofNat 64 tree
  r18 : t.getReg .x18 = BitVec.ofNat 64 lf
  r19 : t.getReg .x19 = BitVec.ofNat 64 sv
  r20 : t.getReg .x20 = BitVec.ofNat 64 (htL l)
  r21 : t.getReg .x21 = BitVec.ofNat 64 (htW l - 1)
  r22 : t.getReg .x22 = cb
  r27 : t.getReg .x27 = BitVec.ofNat 64 c

theorem LeafRegs.keep {s t : MachineState} {F l tree lf sv : Nat} {cb : Word} {c : Nat} (h : LeafRegs s F l tree lf sv cb c)
    (hr : RegsPreserved callerClob s t) : LeafRegs t F l tree lf sv cb c :=
  ⟨(hr _ (by decide)).trans h.r2, (hr _ (by decide)).trans h.r8, (hr _ (by decide)).trans h.r9, (hr _ (by decide)).trans h.r18,
    (hr _ (by decide)).trans h.r19, (hr _ (by decide)).trans h.r20, (hr _ (by decide)).trans h.r21, (hr _ (by decide)).trans h.r22,
    (hr _ (by decide)).trans h.r27⟩

def lfArg : List (BitVec 32) := (CODE_ht_leaf.drop 26).take 7
shrincs_block lfArgSym := symRun {} lfArg 0x1000#64 30
shrincs_block lfNextSym := symRun {} (leafC4.take 10) 0x1000#64 30

section
variable {image : Image} {T : TreeEnt} {pad : Word} (hT : TreeLayout image T pad) {F l tree lf sv : Nat} {cb : Word} {c : Nat}
include hT

/-- Argument of `poly_at`. -/
theorem lfA_spec (s : MachineState) (hpc : s.pc = T.ht_leaf + 0x68#64) (h : LeafRegs s F l tree lf sv cb c) (hlf : lf < 4096) (hc : c < 22) :
    ∃ t, Steps image s 7 13 t ∧ t.pc = T.ht_leaf + 0x84#64 ∧ RegsPreserved callerClob s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x10 = BitVec.ofNat 64 (L_MAX * (lf % 12) + c + 1) ∧ t.getReg .x11 = cb := by
  refine ⟨_, symRun_reloc lfArgSym rfl (piece (off' := 0x68#64) hT.ht_leaf_s0 26 7 (by decide) rfl) s hpc (by simp [Result.obligs, lfArgSym.res, Oblig.all]),
    bv_reloc_off _ _ _ _ (by simp [lfArgSym.res, E.eval]), SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, ?_, h.r22⟩
  simp only [SymState.toState_getReg, lfArgSym.res, RegFile.get, E.eval, BinOp.eval, h.r18, h.r27]
  have e : rv64_remu (BitVec.ofNat 64 lf) 12#64 = BitVec.ofNat 64 (lf % 12) :=
    VfCommonHelpers.rv64_remu_ofNat lf 12 (by omega) (by decide) (by decide)
  rw [e]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, L_MAX]
  omega

/-- Chain address, and the branch on `sv`. -/
theorem lfB_spec (s : MachineState) (hpc : s.pc = T.ht_leaf + 0x88#64) (h : LeafRegs s F l tree lf sv cb c) (hl : l < 4) (hlf : lf < 4096) (hc : c < 22)
    (hsv : sv < 2 ^ 64) :
    ∃ t, Steps image s 6 6 t ∧ t.pc = T.ht_leaf + (if sv = 0 then 0x104#64 else 0xa0#64) ∧ RegsPreserved [.x5, .x13] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x13 = packHdr0 0 KIND_F_HT l lf c 0 0 := by
  refine ⟨_, symRun_reloc lfBSym rfl (piece (off' := 0x88#64) hT.ht_leaf_s1 0 6 (by decide) rfl) s hpc (by simp [Result.obligs, lfBSym.res, Oblig.all]),
    ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, ?_⟩
  · simp only [SymState.toState_pc, lfBSym.res, E.eval, CmpOp.eval, h.r19]
    by_cases h0 : sv = 0
    · subst h0; exact bv_reloc_off _ _ _ _ rfl
    · have : (BitVec.ofNat 64 sv == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; intro e; have := congrArg BitVec.toNat e; rw [BitVec.toNat_ofNat] at this; simp at this; omega
      simp only [this, h0, if_false, Bool.false_eq_true]
      exact bv_reloc_off _ _ _ _ rfl
  · simp only [SymState.toState_getReg, lfBSym.res, RegFile.get, E.eval, BinOp.eval, h.r8, h.r18, h.r27]
    exact packHdr0_fHt l lf c (by omega) hlf (by omega)

/-- Arguments of the first part of an opened chain. -/
theorem lfC_spec (s : MachineState) (hpc : s.pc = T.ht_leaf + 0xa0#64) (h : LeafRegs s F l tree lf sv cb c) (hc : c < 22)
    (hF8 : F % 8 = 0) (hFlo : 0x200000 ≤ F) (hFhi : F + 128 ≤ MEMORY_BYTES) (d : Nat) (hd : d ≤ htW l - 1) (hw : htW l ≤ 55)
    (hdig : s.getMem (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * c)) = BitVec.ofNat 64 d) :
    ∃ t, Steps image s 12 12 t ∧ t.pc = T.ht_leaf + 0xd0#64 ∧ RegsPreserved [.x5, .x6, .x7, .x14, .x15, .x16, .x17] s t ∧
      MemEqOutside [(F + 104, F + 128)] s t ∧ t.getReg .x14 = BitVec.ofNat 64 tree ∧ t.getReg .x15 = BitVec.ofNat 64 0 ∧
      t.getReg .x16 = BitVec.ofNat 64 (htW l - 1 - d) ∧ t.getReg .x17 = 0#64 ∧ t.getMem (BitVec.ofNat 64 (F + 104)) = s.getReg .x13 ∧
      t.getMem (BitVec.ofNat 64 (F + 112)) = BitVec.ofNat 64 d ∧ t.getMem (BitVec.ofNat 64 (F + 120)) = BitVec.ofNat 64 (htW l - 1 - d) := by
  have e1 : (BitVec.ofNat 64 c <<< 3 + 4704#64 : Word) = ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * c) := by
    rw [shl_ofNat, BitVec.add_comm, Nat.mul_comm c]; rfl
  have e2 : (BitVec.ofNat 64 (htW l - 1) - BitVec.ofNat 64 d : Word) = BitVec.ofNat 64 (htW l - 1 - d) := (bv_ofNat_sub hd (by omega))
  have hs : (3#64 : Word).toNat % 64 = 3 := rfl
  refine ⟨_, symRun_reloc lfCSym rfl (piece (off' := 0xa0#64) hT.ht_leaf_s1 6 12 (by decide) rfl) s hpc ?_,
    bv_reloc_off _ _ _ _ (by simp [lfCSym.res, E.eval]), SymState.regsPreserved rfl s _, ?_, h.r9, rfl, ?_, rfl, ?_, ?_, ?_⟩
  · simp only [Result.obligs, lfCSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h.r2, h.r27]
    unfold MEMORY_BYTES at hFhi
    oblw
  · apply SymState.memEqOutside s _
    intro kv hkv a ha
    simp only [lfCSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    unfold MEMORY_BYTES at hFhi
    have ha' := ha _ List.mem_cons_self
    rcases hkv with rfl | rfl | rfl <;> simp only [Addr.eval, E.eval, h.r2] <;> rintro rfl <;> natw at ha' <;> omega
  · simp only [SymState.toState_getReg, lfCSym.res, RegFile.get, E.eval, BinOp.eval, h.r21, h.r27, hs, e1, hdig, e2]
  all_goals
    simp only [SymState.toState_getMem, lfCSym.res, memEval, Addr.eval, E.eval, BinOp.eval, h.r2, h.r21, h.r27, hs, e1, hdig, e2]
    memw

/-- Save the opened value, then the arguments of the rest of the chain. -/
theorem lfD_spec (s : MachineState) (hpc : s.pc = T.ht_leaf + 0xd4#64) (h : LeafRegs s F l tree lf sv cb c) (hc : c < 22)
    (hF8 : F % 8 = 0) (hFlo : 0x200000 ≤ F) (hFhi : F + 128 ≤ MEMORY_BYTES) (hsv8 : sv % 8 = 0) (hsv : sv + 704 ≤ 0x4000) :
    ∃ t, Steps image s 10 10 t ∧ t.pc = T.ht_leaf + 0xfc#64 ∧ RegsPreserved [.x5, .x6, .x13, .x14, .x15, .x16, .x17] s t ∧
      MemEqOutside [(sv + 32 * c, sv + 32 * c + 32)] s t ∧ t.getReg .x13 = s.getMem (BitVec.ofNat 64 (F + 104)) ∧ t.getReg .x14 = BitVec.ofNat 64 tree ∧
      t.getReg .x15 = s.getMem (BitVec.ofNat 64 (F + 120)) ∧ t.getReg .x16 = s.getMem (BitVec.ofNat 64 (F + 112)) ∧ t.getReg .x17 = 0#64 ∧
      t.getMem (BitVec.ofNat 64 (sv + 32 * c)) = s.getReg .x10 ∧ t.getMem (BitVec.ofNat 64 (sv + 32 * c) + 8#64) = s.getReg .x11 ∧
      t.getMem (BitVec.ofNat 64 (sv + 32 * c) + 16#64) = s.getReg .x12 := by
  have e1 : (BitVec.ofNat 64 sv + BitVec.ofNat 64 c <<< 5 : Word) = BitVec.ofNat 64 (sv + 32 * c) := by
    rw [shl_ofNat, ← BitVec.ofNat_add, Nat.mul_comm c]; rfl
  have hs : (5#64 : Word).toNat % 64 = 5 := rfl
  refine ⟨_, symRun_reloc lfDSym rfl hT.ht_leaf_s2 s hpc ?_,
    bv_reloc_off _ _ _ _ (by simp [lfDSym.res, E.eval]), SymState.regsPreserved rfl s _, ?_, ?_, h.r9, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · simp only [Result.obligs, lfDSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h.r2, h.r27, h.r19, hs, e1]
    unfold MEMORY_BYTES at hFhi
    oblw
  · apply SymState.memEqOutside s _
    intro kv hkv a ha
    simp only [lfDSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    have ha' := ha _ List.mem_cons_self
    rcases hkv with rfl | rfl | rfl <;> simp only [Addr.eval, E.eval, BinOp.eval, h.r19, h.r27, hs, e1] <;> rintro rfl <;> natw at ha' <;> omega
  all_goals simp only [SymState.toState_getReg, SymState.toState_getMem, lfDSym.res, RegFile.get, memEval, Addr.eval, E.eval, BinOp.eval, h.r2,
    h.r19, h.r27, hs, e1, BitVec.ofNat_add, BitVec.add_zero]
  all_goals memw

theorem lfE_spec (s : MachineState) (hpc : s.pc = T.ht_leaf + 0x100#64) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = T.ht_leaf + 0x118#64 ∧ RegsPreserved [] s t ∧ ∀ a, t.getMem a = s.getMem a :=
  ⟨_, symRun_reloc lfESym rfl (piece (off' := 0x100#64) hT.ht_leaf_s3 0 1 (by decide) rfl) s hpc (by simp [Result.obligs, lfESym.res, Oblig.all]),
    bv_reloc_off _ _ _ _ (by simp [lfESym.res, E.eval]), SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

/-- Arguments of a whole chain. -/
theorem lfG_spec (s : MachineState) (hpc : s.pc = T.ht_leaf + 0x104#64) (h : LeafRegs s F l tree lf sv cb c) :
    ∃ t, Steps image s 4 4 t ∧ t.pc = T.ht_leaf + 0x114#64 ∧ RegsPreserved [.x14, .x15, .x16, .x17] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x14 = BitVec.ofNat 64 tree ∧ t.getReg .x15 = BitVec.ofNat 64 0 ∧ t.getReg .x16 = BitVec.ofNat 64 (htW l - 1) ∧ t.getReg .x17 = 0#64 :=
  ⟨_, symRun_reloc lfGSym rfl (piece (off' := 0x104#64) hT.ht_leaf_s3 1 4 (by decide) rfl) s hpc (by simp [Result.obligs, lfGSym.res, Oblig.all]),
    bv_reloc_off _ _ _ _ (by simp [lfGSym.res, E.eval]), SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, h.r9, rfl, h.r21, rfl⟩

/-- Store the end of a chain, next round. -/
theorem lfH_spec (s : MachineState) (hpc : s.pc = T.ht_leaf + 0x118#64) (h : LeafRegs s F l tree lf sv cb c) (hc : c < htL l) (hL : htL l ≤ 22) :
    ∃ t, Steps image s 10 10 t ∧ t.pc = T.ht_leaf + (if c + 1 < htL l then 0x68#64 else 0x140#64) ∧ RegsPreserved [.x5, .x6, .x24, .x27] s t ∧
      MemEqOutside [(0x1610 + 16 * c, 0x1620 + 16 * c)] s t ∧ t.getReg .x27 = BitVec.ofNat 64 (c + 1) ∧
      t.getReg .x24 = s.getReg .x24 ||| (s.getReg .x12 <<< c) ∧
      t.getMem (BitVec.ofNat 64 (0x1610 + 16 * c)) = s.getReg .x10 ∧ t.getMem (BitVec.ofNat 64 (0x1618 + 16 * c)) = s.getReg .x11 := by
  have e1 : (BitVec.ofNat 64 c <<< 4 + 5648#64 : Word) = BitVec.ofNat 64 (0x1610 + 16 * c) := by
    rw [shl_ofNat, BitVec.add_comm, Nat.mul_comm c, BitVec.ofNat_add]; rfl
  have e2 : (BitVec.ofNat 64 c <<< 4 + 5656#64 : Word) = BitVec.ofNat 64 (0x1618 + 16 * c) := by
    rw [shl_ofNat, BitVec.add_comm, Nat.mul_comm c, BitVec.ofNat_add]; rfl
  have e3 : (BitVec.ofNat 64 c).toNat % 64 = c := by rw [BitVec.toNat_ofNat]; omega
  have e4 : (BitVec.ofNat 64 c + 1#64 : Word) = BitVec.ofNat 64 (c + 1) := (BitVec.ofNat_add _ _).symm
  have hs : (4#64 : Word).toNat % 64 = 4 := rfl
  refine ⟨_, symRun_reloc lfNextSym rfl (piece (off' := 0x118#64) hT.ht_leaf_s4 0 10 (by decide) rfl) s hpc ?_,
    ?_, SymState.regsPreserved rfl s _, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Result.obligs, lfNextSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h.r27, hs, e1, e2]
    oblw
  · simp only [SymState.toState_pc, lfNextSym.res, E.eval, CmpOp.eval, BinOp.eval, h.r27, h.r20, e4]
    have : (BitVec.ofNat 64 (c + 1)).ult (BitVec.ofNat 64 (htL l)) = decide (c + 1 < htL l) := by
      rw [VfCommonHelpers.bv_ult_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [this]
    by_cases h0 : c + 1 < htL l <;> simp only [h0, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;> exact bv_reloc_off _ _ _ _ rfl
  · apply SymState.memEqOutside s _
    intro kv hkv a ha
    simp only [lfNextSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    have ha' := ha _ List.mem_cons_self
    rcases hkv with rfl | rfl <;> simp only [Addr.eval, E.eval, BinOp.eval, h.r27, hs, e1, e2] <;> rintro rfl <;> natw at ha' <;> omega
  · exact (congrArg (· + 1#64) h.r27).trans e4
  · simp only [SymState.toState_getReg, lfNextSym.res, RegFile.get, E.eval, BinOp.eval, h.r27, e3]
  all_goals
    simp only [SymState.toState_getMem, lfNextSym.res, memEval, Addr.eval, E.eval, BinOp.eval, h.r27, hs, e1, e2]
    memw

end

end ShrincsGolfCandidate.S2769.Machine.TreeT

end E1TreeLeafBlocks

section E1TreeLeafFrame

/-! # Lane T1: entry, leaf hash and exit of `ht_leaf` -/

namespace ShrincsGolfCandidate.S2769.Machine.TreeT

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine

open ShrincsGolfCandidate.S2795.Machine.TreeT

set_option maxRecDepth 8000

shrincs_block lfCall := symRun {} ((leafExitCode.drop 4).take 1) 0x230c#64 40
shrincs_block lfArgs := symRun {} ((leafExitCode.drop 5).take 7) 0x2310#64 40
shrincs_block lfPop := symRun {} (leafExitCode.take 1) 0x22fc#64 40
shrincs_block lfRestore := symRun {} ((leafStartCode.drop 3).take 10) 0x2184#64 40
shrincs_block lfLeave := symRun {} ((leafExitCode.drop 1).take 3) 0x2300#64 40
shrincs_block lfPush := symRun {} (leafStartCode.take 2) 0x2178#64 40
shrincs_block lfSaveTen := symRun {} treeSaveCode 0x2a50#64 40
shrincs_block lfBack := symRun {} ((leafStartCode.drop 2).take 1) 0x2180#64 40
shrincs_block lfSetup := symRun {} ((leafStartCode.drop 16).take 6) 0x21b8#64 40
def lfN : List (BitVec 32) := (leafC4.drop 10).take 1
def lfR : List (BitVec 32) := (leafC5.drop 0).take 13
shrincs_block lfNSym := symRun {} lfN 0x1000#64 30
shrincs_block lfRSym := symRun {} lfR 0x1000#64 30

section
variable {image : Image} {T : TreeEnt} {pad : Word} (hT : TreeLayout image T pad) {F l tree lf sv : Nat} {cb : Word}
include hT

def tenSaved : List (Reg × Nat) :=
  [(.x1, 0), (.x8, 8), (.x9, 16), (.x18, 24), (.x19, 32), (.x20, 40), (.x21, 48), (.x22, 56), (.x23, 64), (.x24, 72)]

def tenChanges : List Reg := [.x5, .x8, .x9, .x18, .x19, .x20, .x21]

theorem tenEnter (u : MachineState) (hpc : u.pc = 0x230c#64) (usp : u.getReg .x2 = BitVec.ofNat 64 F)
    (hF8 : F % 8 = 0) (hFlo : 0x200000 ≤ F) (hFhi : F + 80 ≤ MEMORY_BYTES) :
    ∃ q, Steps image u 19 19 q ∧ q.pc = u.getReg .x6 &&& ~~~1#64 ∧
      RegsPreserved tenChanges u q ∧ MemEqOutside [(F, F + 80)] u q ∧
      Saved tenSaved F u q ∧ q.getReg .x8 = u.getReg .x10 ∧ q.getReg .x9 = u.getReg .x11 ∧
      q.getReg .x18 = u.getReg .x12 ∧ q.getReg .x19 = u.getReg .x13 ∧
      q.getReg .x20 = u.getReg .x14 ∧ q.getReg .x21 = u.getReg .x15 := by
  unfold MEMORY_BYTES at hFhi
  have exitCode : CodeAt image 0x22fc#64 leafExitCode := by
    have hx := hT.ht_leaf_s5; rw [hT.leaf_addr] at hx; exact hx
  have stCall := symRun_sound lfCall (exitCode.piece 4 1 (by decide)) u hpc trivial
  let z := lfCall.res.toState u
  have zsp : z.getReg .x2 = BitVec.ofNat 64 F := usp
  have st2 := symRun_sound lfSaveTen hT.ht_save z rfl (by
    simp only [Result.obligs, lfSaveTen.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, zsp, bv_ofNat_add]
    oblw)
  let v := lfSaveTen.res.toState z
  have pz : v.pc = 0x2310#64 := by change (0x2310#64 &&& ~~~1#64 : Word) = _; decide
  have stA := symRun_sound lfArgs (exitCode.piece 5 7 (by decide)) v pz trivial
  let q := lfArgs.res.toState v
  have storeV : MemEqOutside [(F, F + 80)] z v := by
    apply SymState.memEqOutside z _
    intro kv hkv a ha
    simp only [lfSaveTen.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    have ha' := ha _ List.mem_cons_self
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Addr.eval, E.eval, zsp, bv_ofNat_add] <;> rintro rfl <;> natw at ha' <;> omega
  refine ⟨q, (stCall.trans st2).trans stA, rfl, ?_, fun a ha => storeV a ha, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro r hr; cases r <;> first | exact absurd (by decide) hr | rfl
  · simp only [Saved, tenSaved, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [q, v, Result.toState_getMem, lfArgs.res, lfSaveTen.res,
        memEval, Addr.eval, E.eval, Result.toState_getReg, RegFile.get, zsp, bv_ofNat_add] <;> memw

theorem lfEnter (s : MachineState) (hpc : s.pc = T.ht_leaf) (hsp : s.getReg .x2 = BitVec.ofNat 64 (F + 128))
    (hF8 : F % 8 = 0) (hFlo : 0x200000 ≤ F) (hFhi : F + 128 ≤ MEMORY_BYTES)
    : ∃ t1, Steps image s 28 28 t1 ∧ t1.pc = T.ht_leaf + 0x58#64 ∧
      RegsPreserved leafAll s t1 ∧ MemEqOutside [(F, F + 104)] s t1 ∧
      t1.getReg .x2 = BitVec.ofNat 64 F ∧ Saved leafSave F s t1 ∧
      t1.getReg .x8 = s.getReg .x10 ∧ t1.getReg .x9 = s.getReg .x11 ∧
      t1.getReg .x18 = s.getReg .x12 ∧ t1.getReg .x19 = s.getReg .x13 ∧
      t1.getReg .x20 = s.getReg .x14 ∧ t1.getReg .x21 = s.getReg .x15 ∧
      t1.getReg .x22 = s.getReg .x16 ∧ t1.getReg .x24 = 0#64 ∧
      t1.getReg .x5 = BitVec.ofNat 64 0x1600 ∧ t1.getReg .x6 = BitVec.ofNat 64 0x1780 := by
  have hFhi' := hFhi
  unfold MEMORY_BYTES at hFhi'
  have h0 : CodeAt image 0x2178#64 leafStartCode := by
    simpa only [hT.leaf_addr, BitVec.add_zero] using hT.ht_leaf_s0
  have st1 := symRun_sound lfPush (h0.piece 0 2 (by decide)) s (hpc.trans hT.leaf_addr) trivial
  let u := lfPush.res.toState s
  have usp : u.getReg .x2 = BitVec.ofNat 64 F := by
    change s.getReg .x2 + 18446744073709551488#64 = _
    rw [hsp, (leafFrame F).1, Nat.add_zero]
  obtain ⟨q, stQ, qpc, qr, qm, qs, q8, q9, q18, q19, q20, q21⟩ :=
    tenEnter hT u rfl usp hF8 hFlo (by unfold MEMORY_BYTES; omega)
  have qsp : q.getReg .x2 = BitVec.ofNat 64 F := (qr _ (by decide)).trans usp
  have st3 := symRun_sound lfBack (h0.piece 2 1 (by decide)) q (qpc.trans (by change (0x2180#64 &&& ~~~1#64 : Word) = _; decide)) trivial
  let w := lfBack.res.toState q
  have wsp : w.getReg .x2 = BitVec.ofNat 64 F := qsp
  have st4 := symRun_sound lfSetup (h0.piece 16 6 (by decide)) w rfl (by
    simp only [Result.obligs, lfSetup.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, wsp, bv_ofNat_add]
    oblw)
  let t1 := lfSetup.res.toState w
  have storeV : MemEqOutside [(F, F + 104)] s w := by
    intro a ha
    apply qm
    intro r hr
    have := ha _ List.mem_cons_self
    simp only [List.mem_singleton] at hr; subst r; dsimp at *; omega
  have savedQ : Saved tenSaved F s q := by
    intro p hp
    refine (qs p hp).trans ?_
    simp only [tenSaved, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have q16 : q.getReg .x16 = s.getReg .x16 := qr _ (by decide)
  have storeT : MemEqOutside [(F, F + 104)] w t1 := by
    apply SymState.memEqOutside w _
    intro kv hkv a ha
    simp only [lfSetup.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    have ha' := ha _ List.mem_cons_self
    rcases hkv with rfl <;>
      simp only [Addr.eval, E.eval, wsp, bv_ofNat_add] <;> rintro rfl <;> natw at ha' <;> omega
  have st1' : Steps image s 28 28 t1 := ((st1.trans stQ).trans st3).trans st4
  have pc1 : t1.pc = T.ht_leaf + 0x58#64 := by rw [hT.leaf_addr]; rfl
  have r1 : RegsPreserved leafAll s t1 := by
    intro r hr; cases r <;> first | exact absurd (by decide) hr | exact qr .x3 (by decide) | exact qr .x4 (by decide) | exact qr .x23 (by decide) | exact qr .x25 (by decide) | exact qr .x26 (by decide) | exact qr .x27 (by decide) | rfl
  have m1 : MemEqOutside [(F, F + 104)] s t1 := fun a ha => (storeT a ha).trans (storeV a ha)
  have v1 : t1.getReg .x2 = BitVec.ofNat 64 F := wsp
  have sv1 : Saved leafSave F s t1 := by
    simp only [Saved, leafSave, tenSaved, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at savedQ ⊢
    obtain ⟨sv1, sv8, sv9, sv18, sv19, sv20, sv21, sv22, sv23, sv24⟩ := savedQ
    have qz : q.getReg .x27 = s.getReg .x27 := qr _ (by decide)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [t1, w, Result.toState_getMem, lfSetup.res, lfBack.res,
        memEval, Addr.eval, E.eval, Result.toState_getReg, RegFile.get, qsp, bv_ofNat_add] <;> memw <;> assumption
  have w1 : t1.getReg .x8 = s.getReg .x10 ∧ t1.getReg .x9 = s.getReg .x11 ∧
      t1.getReg .x18 = s.getReg .x12 ∧ t1.getReg .x19 = s.getReg .x13 ∧
      t1.getReg .x20 = s.getReg .x14 ∧ t1.getReg .x21 = s.getReg .x15 ∧
      t1.getReg .x22 = s.getReg .x16 ∧ t1.getReg .x24 = 0#64 ∧
      t1.getReg .x5 = BitVec.ofNat 64 0x1600 ∧ t1.getReg .x6 = BitVec.ofNat 64 0x1780 :=
    ⟨q8, q9, q18, q19, q20, q21, q16, rfl, rfl, rfl⟩
  exact ⟨_, st1', pc1, r1, m1, v1, sv1, w1⟩

theorem lfP_spec (s : MachineState) (hpc : s.pc = T.ht_leaf) (hsp : s.getReg .x2 = BitVec.ofNat 64 (F + 128))
    (hF8 : F % 8 = 0) (hFlo : 0x200000 ≤ F) (hFhi : F + 128 ≤ MEMORY_BYTES)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 l) (ha1 : s.getReg .x11 = BitVec.ofNat 64 tree) (ha2 : s.getReg .x12 = BitVec.ofNat 64 lf)
    (ha3 : s.getReg .x13 = BitVec.ofNat 64 sv) (ha4 : s.getReg .x14 = BitVec.ofNat 64 (htL l)) (ha5 : s.getReg .x15 = BitVec.ofNat 64 (htW l - 1))
    (ha6 : s.getReg .x16 = cb) :
    ∃ t, Steps image s 173 173 t ∧ t.pc = T.ht_leaf + 0x68#64 ∧ RegsPreserved leafAll s t ∧ MemEqOutside [(0x1600, 0x1780), (F, F + 104)] s t ∧
      LeafRegs t F l tree lf sv cb 0 ∧ t.getReg .x24 = 0#64 ∧ Saved leafSave F s t ∧
      ∀ n, 0x1600 ≤ n → n < 0x1780 → n % 8 = 0 → t.getMem (BitVec.ofNat 64 n) = 0#64 := by
  obtain ⟨t1, st1', pc1, r1, m1, v1, sv1, w1⟩ := lfEnter hT s hpc hsp hF8 hFlo hFhi
  have hFhi' := hFhi
  unfold MEMORY_BYTES at hFhi'
  obtain ⟨w8, w9, w18, w19, w20, w21, w22, w24, w5, w6⟩ := w1
  -- zero loop
  have hz : CodeAt image (T.ht_leaf + 0x58#64) CODE_zeroLoop := piece (off' := 0x58#64) hT.ht_leaf_s0 22 3 (by decide) rfl
  obtain ⟨t2, st2, pc2, r2, z2, m2⟩ := zeroLoop_spec hz 0x1600 0x1780 (by decide) (by decide) (by decide) (by decide)
    47 0x1600 (by decide) le_rfl (by decide) t1 pc1 w5 w6
  have st3 := symRun_reloc lfZSym rfl (piece (off' := 0x64#64) hT.ht_leaf_s0 25 1 (by decide) rfl) t2 (by rw [pc2, BitVec.add_assoc]; rfl)
    (by simp [Result.obligs, lfZSym.res, Oblig.all])
  generalize hq : lfZSym.res.pc.eval t2 + (T.ht_leaf + 0x64#64 - 0x1000#64) = q3 at st3
  have r3 : RegsPreserved [.x27] t2 (lfZSym.res.st.toState t2 q3) := SymState.regsPreserved rfl t2 _
  have m3 := SymState.memEq_of_nil (st := lfZSym.res.st) rfl t2 q3
  have k : ∀ r, r ∉ [Reg.x27, .x5] → (lfZSym.res.st.toState t2 q3).getReg r = t1.getReg r := fun r hr =>
    (r3 r (fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto))).trans (r2 r (fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)))
  refine ⟨_, Steps.of_eq ((st1'.trans st2).trans st3) (by simp [lfZSym.res]) (by simp [lfZSym.res]), hq.symm.trans (bv_reloc_off _ _ _ _ (by simp [lfZSym.res, E.eval])),
    (r1.trans r2 (fun _ h => h) (by decide)).trans r3 (fun _ h => h) (by decide), fun a ha => ?_,
    ⟨(k _ (by decide)).trans v1, (k _ (by decide)).trans (w8.trans ha0), (k _ (by decide)).trans (w9.trans ha1), (k _ (by decide)).trans (w18.trans ha2),
      (k _ (by decide)).trans (w19.trans ha3), (k _ (by decide)).trans (w20.trans ha4), (k _ (by decide)).trans (w21.trans ha5),
      (k _ (by decide)).trans (w22.trans ha6), rfl⟩, (k _ (by decide)).trans w24,
    (sv1.keep m2 (by decide) (by omega) (by simp only [List.forall_mem_singleton]; omega) (by decide)).keep (rs := []) (fun a _ => m3 a) (by decide) (by omega)
      (by simp) (by decide), fun n h1 h2 h3 => (m3 _).trans (z2 n h1 h2 h3)⟩
  rw [m3, m2 a (by intro r hr; exact ha r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto)), m1 a (by intro r hr; exact ha r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto))]

/-- Exit. -/
theorem lfX_spec (s : MachineState) (hpc : s.pc = T.ht_leaf + 0x184#64) (hsp : s.getReg .x2 = BitVec.ofNat 64 F)
    (hF8 : F % 8 = 0) (hFhi : F + 128 ≤ MEMORY_BYTES) :
    ∃ t, Steps image s 14 14 t ∧ t.pc = t.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved (.x5 :: .x2 :: leafSave.map Prod.fst) s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x2 = BitVec.ofNat 64 (F + 128) ∧ ∀ p ∈ leafSave, t.getReg p.1 = s.getMem (BitVec.ofNat 64 (F + p.2)) := by
  unfold MEMORY_BYTES at hFhi
  have hx : CodeAt image 0x22fc#64 leafExitCode := by
    have hh := hT.ht_leaf_s5; rw [hT.leaf_addr] at hh; exact hh
  have hl : CodeAt image 0x2178#64 leafStartCode := by
    simpa only [hT.leaf_addr, BitVec.add_zero] using hT.ht_leaf_s0
  have st1 := symRun_sound lfPop (hx.piece 0 1 (by decide)) s (by rw [hpc,hT.leaf_addr]; rfl) trivial
  let u := lfPop.res.toState s
  have hu : u.getReg .x2 = BitVec.ofNat 64 F := hsp
  have st2 := symRun_sound lfRestore (hl.piece 3 10 (by decide)) u rfl (by
    simp only [Result.obligs, lfRestore.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu]
    oblw)
  let v := lfRestore.res.toState u
  have hv : v.getReg .x2 = BitVec.ofNat 64 F := hsp
  have st3 := symRun_sound lfLeave (hx.piece 1 3 (by decide)) v (by
    simp only [v,u,Result.toState_pc,lfRestore.res,lfPop.res,Result.toState_getReg,RegFile.get,E.eval,BinOp.eval,hpc,hT.leaf_addr]; try decide) (by
    simp only [Result.obligs, lfLeave.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hv]
    oblw)
  refine ⟨_, (st1.trans st2).trans st3, rfl, fun r hr => ?_, fun _ => rfl, ?_, ?_⟩
  · cases r <;> first | exact absurd (by decide) hr | rfl
  · simp only [Result.toState_getReg, lfLeave.res, RegFile.get, E.eval, BinOp.eval, hv, BitVec.ofNat_add]
  · simp only [leafSave, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
      v, u, Result.toState_getReg, Result.toState_getMem, lfLeave.res, lfRestore.res, lfPop.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hsp, BitVec.ofNat_add, BitVec.add_zero, memEval]

/-- `fold_buf`, then the header of the leaf hash. -/
theorem lfQ_spec (s : MachineState) (hpc : s.pc = T.ht_leaf + 0x140#64) (h : LeafRegs s F l tree lf sv cb (htL l)) (hl : l < 4) (hlf : lf < 4096)
    (hm : Nat) (hhm : hm < 2 ^ 24) (h24 : s.getReg .x24 >>> (htL l - 3) = BitVec.ofNat 64 hm) :
    ∃ t, Steps image s 22 22 t ∧ t.pc = T.ht_leaf + 0x17c#64 ∧ RegsPreserved (.x24 :: callerClob) s t ∧ MemEqOutside [(0x15d0 + 16 * htL l, 0x15e0 + 16 * htL l)] s t ∧
      t.getReg .x5 = 0#64 ∧ t.getReg .x10 = BitVec.ofNat 64 (0x15d0 + 16 * htL l) ∧ t.getReg .x11 = BitVec.ofNat 64 (64 * 1) ∧ t.getReg .x12 = ADDR_HOUT ∧
      t.getMem (BitVec.ofNat 64 (0x15d0 + 16 * htL l)) = packHdr0 0 KIND_WOTS_LEAF l lf 0 0 hm ∧ t.getMem (BitVec.ofNat 64 (0x15d8 + 16 * htL l)) = BitVec.ofNat 64 tree ∧
      t.getReg .x6 = (256#64 ||| (BitVec.ofNat 64 l <<< 12)) ||| (BitVec.ofNat 64 lf <<< 16) := by
  obtain ⟨hL1, hL2, -⟩ := htL_bd hl
  have a1 := symRun_reloc lfNSym rfl (piece (off' := 0x140#64) hT.ht_leaf_s4 10 1 (by decide) rfl) s hpc (by simp [Result.obligs, lfNSym.res, Oblig.all])
  have p1 : lfNSym.res.pc.eval s + (T.ht_leaf + 0x140#64 - 0x1000#64) = T.ht_leaf + 0x144#64 := bv_reloc_off _ _ _ _ (by simp [lfNSym.res, E.eval])
  rw [p1] at a1
  have r1 : RegsPreserved [.x10] s (lfNSym.res.st.toState s (T.ht_leaf + 0x144#64)) := SymState.regsPreserved rfl s _
  have m1 : ∀ a, (lfNSym.res.st.toState s (T.ht_leaf + 0x144#64)).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have x1 : (lfNSym.res.st.toState s (T.ht_leaf + 0x144#64)).getReg .x10 = BitVec.ofNat 64 (htL l) := by
    simp only [SymState.toState_getReg, lfNSym.res, RegFile.get, E.eval, BinOp.eval, h.r20, BitVec.add_zero]
  have q1 : (lfNSym.res.st.toState s (T.ht_leaf + 0x144#64)).pc = T.ht_leaf + 0x144#64 := rfl
  generalize lfNSym.res.st.toState s (T.ht_leaf + 0x144#64) = s1 at *
  obtain ⟨s2, a2, p2, ra2, r2, m2⟩ := call_step hT.ht_leaf_c5 s1 q1
  obtain ⟨s3, a3, x10, x24, p3, r3, m3⟩ := hT.fold.buf s2 (htL l) p2 (by omega) hL2 ((r2 _ (by decide)).trans x1)
  rw [ra2, BitVec.add_assoc] at p3
  have R3 : RegsPreserved (.x24 :: callerClob) s s3 := ((r1.trans r2 (by decide) (by decide) : RegsPreserved (.x24 :: callerClob) s s2)).trans r3 (fun _ h => h) (by decide)
  have M3 : ∀ a, s3.getMem a = s.getMem a := fun a => (m3 a).trans ((m2 a).trans (m1 a))
  have y24 : s3.getReg .x24 = BitVec.ofNat 64 hm := by rw [x24, r2 _ (by decide), r1 _ (by decide), h24]
  have y8 : s3.getReg .x8 = BitVec.ofNat 64 l := (R3 _ (by decide)).trans h.r8
  have y9 : s3.getReg .x9 = BitVec.ofNat 64 tree := (R3 _ (by decide)).trans h.r9
  have y18 : s3.getReg .x18 = BitVec.ofNat 64 lf := (R3 _ (by decide)).trans h.r18
  have e8 : (BitVec.ofNat 64 (0x15d0 + 16 * htL l) + 8#64 : Word) = BitVec.ofNat 64 (0x15d8 + 16 * htL l) := by rw [← BitVec.ofNat_add]; congr 1; omega
  have a4 := symRun_reloc lfRSym rfl (piece (off' := 0x148#64) hT.ht_leaf_s6 0 13 (by decide) rfl) s3 p3 (by
    simp only [Result.obligs, lfRSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, x10, e8, BitVec.add_zero]
    oblw)
  refine ⟨_, ((a1.trans a2).trans a3).trans a4, bv_reloc_off _ _ _ _ (by simp [lfRSym.res, E.eval]), R3.trans (SymState.regsPreserved (clob := callerClob) rfl s3 _) (fun _ h => h) (by decide), fun a ha => ?_,
    rfl, ?_, rfl, rfl, ?_, ?_, ?_⟩
  · rw [← M3]
    refine SymState.memEqOutside (ranges := [(0x15d0 + 16 * htL l, 0x15e0 + 16 * htL l)]) s3 _ ?_ a ha
    intro kv hkv a ha
    simp only [lfRSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    have ha' := ha _ List.mem_cons_self
    rcases hkv with rfl | rfl <;> simp only [Addr.eval, E.eval, x10, e8, BitVec.add_zero] <;> rintro rfl <;> natw at ha' <;> omega
  · simp only [SymState.toState_getReg, lfRSym.res, RegFile.get, E.eval, x10]
  · rw [← packHdr0_wotsLeaf l lf hm (by omega) hlf hhm, ← y8, ← y18, ← y24]
    simp only [SymState.toState_getMem, lfRSym.res, memEval, Addr.eval, E.eval, BinOp.eval, x10, e8, BitVec.add_zero]
    memw
  · simp only [SymState.toState_getMem, lfRSym.res, memEval, Addr.eval, E.eval, BinOp.eval, y9, x10, e8, BitVec.add_zero]
    memw
  · rw [← y8, ← y18]; rfl

end

end ShrincsGolfCandidate.S2769.Machine.TreeT

end E1TreeLeafFrame
