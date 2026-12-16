-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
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
  refine ⟨_, symRun_reloc lfBSym rfl hT.ht_leaf_s1 s hpc (by simp [Result.obligs, lfBSym.res, Oblig.all]),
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

/-- Arguments of a whole chain. -/
theorem lfG_spec (s : MachineState) (hpc : s.pc = T.ht_leaf + 0x104#64) (h : LeafRegs s F l tree lf sv cb c) :
    ∃ t, Steps image s 4 4 t ∧ t.pc = T.ht_leaf + 0x114#64 ∧ RegsPreserved [.x14, .x15, .x16, .x17] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x14 = BitVec.ofNat 64 tree ∧ t.getReg .x15 = BitVec.ofNat 64 0 ∧ t.getReg .x16 = BitVec.ofNat 64 (htW l - 1) ∧ t.getReg .x17 = 0#64 :=
  ⟨_, symRun_reloc lfGSym rfl hT.ht_leaf_s3 s hpc (by simp [Result.obligs, lfGSym.res, Oblig.all]),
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

def lfInit : List (BitVec 32) := CODE_ht_leaf.take 22
shrincs_block lfInitSym := symRun {} lfInit 0x1000#64 30
def lfN : List (BitVec 32) := (leafC4.drop 10).take 1
def lfR : List (BitVec 32) := (leafC5.drop 0).take 5
def lfU : List (BitVec 32) := (leafC5.drop 5).take 10
shrincs_block lfNSym := symRun {} lfN 0x1000#64 30
shrincs_block lfUSym := symRun {} lfU 0x1000#64 30
shrincs_block lfRSym := symRun {} lfR 0x1000#64 30

section
variable {image : Image} {T : TreeEnt} {pad : Word} (hT : TreeLayout image T pad) {F l tree lf sv : Nat} {cb : Word}
include hT

theorem lfP_spec (s : MachineState) (hpc : s.pc = T.ht_leaf) (hsp : s.getReg .x2 = BitVec.ofNat 64 (F + 128))
    (hF8 : F % 8 = 0) (hFlo : 0x200000 ≤ F) (hFhi : F + 128 ≤ MEMORY_BYTES)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 l) (ha1 : s.getReg .x11 = BitVec.ofNat 64 tree) (ha2 : s.getReg .x12 = BitVec.ofNat 64 lf)
    (ha3 : s.getReg .x13 = BitVec.ofNat 64 sv) (ha4 : s.getReg .x14 = BitVec.ofNat 64 (htL l)) (ha5 : s.getReg .x15 = BitVec.ofNat 64 (htW l - 1))
    (ha6 : s.getReg .x16 = cb) :
    ∃ t, Steps image s 167 167 t ∧ t.pc = T.ht_leaf + 0x68#64 ∧ RegsPreserved leafAll s t ∧ MemEqOutside [(0x1600, 0x1780), (F, F + 104)] s t ∧
      LeafRegs t F l tree lf sv cb 0 ∧ t.getReg .x24 = 0#64 ∧ Saved leafSave F s t ∧
      ∀ n, 0x1600 ≤ n → n < 0x1780 → n % 8 = 0 → t.getMem (BitVec.ofNat 64 n) = 0#64 := by
  have hFhi' := hFhi
  unfold MEMORY_BYTES at hFhi'
  obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := leafFrame F
  have st1 := symRun_reloc lfInitSym rfl (piece (off' := 0#64) hT.ht_leaf_s0 0 22 (by decide) rfl) s (by rw [hpc, BitVec.add_zero]) (by
    simp only [Result.obligs, lfInitSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsp, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9]
    oblw)
  generalize hq : lfInitSym.res.pc.eval s + (T.ht_leaf + 0#64 - 0x1000#64) = q at st1
  have p1 : q = T.ht_leaf + 0x58#64 := hq.symm.trans (bv_reloc_off _ _ _ _ (by simp [lfInitSym.res, E.eval]))
  have r1 : RegsPreserved leafAll s (lfInitSym.res.st.toState s q) := SymState.regsPreserved rfl s _
  have m1 : MemEqOutside [(F, F + 104)] s (lfInitSym.res.st.toState s q) := by
    apply SymState.memEqOutside s _
    intro kv hkv a ha
    simp only [lfInitSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    have ha' := ha _ List.mem_cons_self
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Addr.eval, E.eval, hsp, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9] <;> rintro rfl <;>
      natw at ha' <;> omega
  have v1 : (lfInitSym.res.st.toState s q).getReg .x2 = BitVec.ofNat 64 F := by
    simp only [SymState.toState_getReg, lfInitSym.res, RegFile.get, E.eval, BinOp.eval, hsp, f0, Nat.add_zero]
  have sv1 : Saved leafSave F s (lfInitSym.res.st.toState s q) := by
    simp only [Saved, leafSave, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [SymState.toState_getMem, lfInitSym.res, memEval, Addr.eval, E.eval, hsp, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9] <;> memw
  have w1 : (lfInitSym.res.st.toState s q).getReg .x8 = s.getReg .x10 ∧ (lfInitSym.res.st.toState s q).getReg .x9 = s.getReg .x11 ∧
      (lfInitSym.res.st.toState s q).getReg .x18 = s.getReg .x12 ∧ (lfInitSym.res.st.toState s q).getReg .x19 = s.getReg .x13 ∧
      (lfInitSym.res.st.toState s q).getReg .x20 = s.getReg .x14 ∧ (lfInitSym.res.st.toState s q).getReg .x21 = s.getReg .x15 ∧
      (lfInitSym.res.st.toState s q).getReg .x22 = s.getReg .x16 ∧ (lfInitSym.res.st.toState s q).getReg .x24 = 0#64 ∧
      (lfInitSym.res.st.toState s q).getReg .x5 = BitVec.ofNat 64 0x1600 ∧ (lfInitSym.res.st.toState s q).getReg .x6 = BitVec.ofNat 64 0x1780 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have pc1 : (lfInitSym.res.st.toState s q).pc = T.ht_leaf + 0x58#64 := p1
  have st1' : Steps image s 22 22 (lfInitSym.res.st.toState s q) := st1
  clear st1 hq
  generalize lfInitSym.res.st.toState s q = t1 at *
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
    (r3 r (fun h => hr (by simp_all))).trans (r2 r (fun h => hr (by simp_all)))
  refine ⟨_, Steps.of_eq ((st1'.trans st2).trans st3) (by simp [lfZSym.res]) (by simp [lfZSym.res]), hq.symm.trans (bv_reloc_off _ _ _ _ (by simp [lfZSym.res, E.eval])),
    (r1.trans r2 (fun _ h => h) (by decide)).trans r3 (fun _ h => h) (by decide), fun a ha => ?_,
    ⟨(k _ (by decide)).trans v1, (k _ (by decide)).trans (w8.trans ha0), (k _ (by decide)).trans (w9.trans ha1), (k _ (by decide)).trans (w18.trans ha2),
      (k _ (by decide)).trans (w19.trans ha3), (k _ (by decide)).trans (w20.trans ha4), (k _ (by decide)).trans (w21.trans ha5),
      (k _ (by decide)).trans (w22.trans ha6), rfl⟩, (k _ (by decide)).trans w24,
    (sv1.keep m2 (by decide) (by omega) (by simp only [List.forall_mem_singleton]; omega) (by decide)).keep (rs := []) (fun a _ => m3 a) (by decide) (by omega)
      (by simp) (by decide), fun n h1 h2 h3 => (m3 _).trans (z2 n h1 h2 h3)⟩
  rw [m3, m2 a (by intro r hr; exact ha r (by simp_all)), m1 a (by intro r hr; exact ha r (by simp_all))]

/-- Exit. -/
theorem lfX_spec (s : MachineState) (hpc : s.pc = T.ht_leaf + 0x184#64) (hsp : s.getReg .x2 = BitVec.ofNat 64 F)
    (hF8 : F % 8 = 0) (hFhi : F + 128 ≤ MEMORY_BYTES) :
    ∃ t, Steps image s 12 12 t ∧ t.pc = t.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved (.x2 :: leafSave.map Prod.fst) s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x2 = BitVec.ofNat 64 (F + 128) ∧ ∀ p ∈ leafSave, t.getReg p.1 = s.getMem (BitVec.ofNat 64 (F + p.2)) := by
  unfold MEMORY_BYTES at hFhi
  have st1 := symRun_reloc lfXSym rfl (piece (off' := 0x184#64) hT.ht_leaf_s5 0 11 (by decide) rfl) s hpc (by
    simp only [Result.obligs, lfXSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hsp]
    oblw)
  have pc1 := bv_reloc_off T.ht_leaf 0x184#64 (lfXSym.res.pc.eval s) 0x1b0#64 (by simp [lfXSym.res, E.eval])
  have st2 := Steps.of_ret hT.ht_leaf_s5 11 rfl (lfXSym.res.st.toState s (lfXSym.res.pc.eval s + (T.ht_leaf + 0x184#64 - 0x1000#64)))
    (by rw [SymState.toState_pc, pc1, BitVec.add_assoc]; rfl)
  refine ⟨_, st1.trans st2, rfl, fun r hr => ?_, fun a => ?_, ?_, ?_⟩
  · rw [MachineState.getReg_setPC]
    exact SymState.regsPreserved (clob := .x2 :: leafSave.map Prod.fst) rfl s _ r hr
  · rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil rfl s _ a
  · rw [MachineState.getReg_setPC]
    simp only [SymState.toState_getReg, lfXSym.res, RegFile.get, E.eval, BinOp.eval, hsp, BitVec.ofNat_add, BitVec.add_zero]
  · simp only [leafSave, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, MachineState.getReg_setPC,
      SymState.toState_getReg, lfXSym.res, RegFile.get, E.eval, BinOp.eval, hsp, BitVec.ofNat_add, BitVec.add_zero]

/-- The mask and source pointer returned by fold_buf address the last three ends. -/
theorem lfQ_spec (s : MachineState) (hpc : s.pc = T.ht_leaf + 0x140#64) (h : LeafRegs s F l tree lf sv cb (htL l)) (hl : l < 4)
    (hm : Nat) (h24 : s.getReg .x24 >>> (htL l - 3) = BitVec.ofNat 64 hm) :
    ∃ t, Steps image s 14 17 t ∧ t.pc = T.ht_leaf + 0x15c#64 ∧ RegsPreserved (.x24 :: callerClob) s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧ t.getReg .x10 = BitVec.ofNat 64 (0x15d0 + 16 * htL l) ∧
      t.getReg .x11 = BitVec.ofNat 64 (0x70000 + 96 * lf) ∧
      t.getReg .x12 = BitVec.ofNat 64 (0x70000 + 96 * lf + 96) ∧ t.getReg .x24 = BitVec.ofNat 64 hm := by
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
  have y18 : s3.getReg .x18 = BitVec.ofNat 64 lf := (R3 _ (by decide)).trans h.r18
  have a4 := symRun_reloc lfRSym rfl (piece (off' := 0x148#64) hT.ht_leaf_s6 0 5 (by decide) rfl) s3 p3 (by trivial)
  have e : (0x70000#64 : Word) + BitVec.ofNat 64 lf * 96#64 = BitVec.ofNat 64 (0x70000 + 96 * lf) := by
    rw [Nat.mul_comm, BitVec.ofNat_add, BitVec.ofNat_mul]
  refine ⟨_, ((a1.trans a2).trans a3).trans a4, bv_reloc_off _ _ _ _ (by simp [lfRSym.res, E.eval]),
    R3.trans (SymState.regsPreserved (clob := callerClob) rfl s3 _) (fun _ h => h) (by decide),
    fun a => (SymState.memEq_of_nil rfl s3 _ a).trans (M3 a), ?_, ?_, ?_, ?_⟩
  all_goals simp only [SymState.toState_getReg, lfRSym.res, RegFile.get, E.eval, BinOp.eval, x10, y18, y24]
  · rw [BitVec.add_comm]; exact e
  · rw [BitVec.ofNat_add (0x70000 + 96 * lf) 96, ← e, BitVec.add_comm (0x70000#64 : Word), BitVec.add_assoc]; rfl

/-- Copy one 129-bit end into its own aligned slot. -/
theorem lfU_spec (s : MachineState) (hpc : s.pc = T.ht_leaf + 0x15c#64)
    (a b j m : Nat) (ha : a % 8 = 0) (ha' : a < 0x1800) (hb : b % 8 = 0) (hb' : b ≤ 0x87400)
    (hj : j < 3) (hm : m < 8)
    (x10 : s.getReg .x10 = BitVec.ofNat 64 a) (x11 : s.getReg .x11 = BitVec.ofNat 64 b)
    (x12 : s.getReg .x12 = BitVec.ofNat 64 (b + 96 - 32*j)) (x24 : s.getReg .x24 = BitVec.ofNat 64 m) :
    ∃ t, Steps image s 10 10 t ∧ t.pc = T.ht_leaf + (if j+1 < 3 then 0x15c#64 else 0x184#64) ∧
      RegsPreserved (.x24 :: callerClob) s t ∧ MemEqOutside [(b, b+32)] s t ∧
      t.getReg .x10 = BitVec.ofNat 64 (a+16) ∧ t.getReg .x11 = BitVec.ofNat 64 (b+32) ∧
      t.getReg .x12 = s.getReg .x12 ∧ t.getReg .x24 = BitVec.ofNat 64 (m / 2) ∧
      t.getMem (BitVec.ofNat 64 b) = s.getMem (BitVec.ofNat 64 (a+16)) ∧
      t.getMem (BitVec.ofNat 64 b + 8#64) = s.getMem (BitVec.ofNat 64 (a+24)) ∧
      t.getMem (BitVec.ofNat 64 b + 16#64) = BitVec.ofNat 64 (m % 2) := by
  have e1 : (BitVec.ofNat 64 a + 16#64 : Word) = BitVec.ofNat 64 (a+16) := (BitVec.ofNat_add _ _).symm
  have e2 : (BitVec.ofNat 64 a + 24#64 : Word) = BitVec.ofNat 64 (a+24) := (BitVec.ofNat_add _ _).symm
  have e3 : (BitVec.ofNat 64 b + 32#64 : Word) = BitVec.ofNat 64 (b+32) := (BitVec.ofNat_add _ _).symm
  have e4 : BitVec.ofNat 64 m &&& 1#64 = BitVec.ofNat 64 (m % 2) := by interval_cases m <;> decide
  have e5 : BitVec.ofNat 64 m >>> ((1#64 : Word).toNat % 64) = BitVec.ofNat 64 (m / 2) := by interval_cases m <;> decide
  refine ⟨_, symRun_reloc lfUSym rfl (piece (off' := 0x15c#64) hT.ht_leaf_s6 5 10 (by decide) rfl) s hpc ?_,
    ?_, SymState.regsPreserved rfl s _, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · simp only [Result.obligs, lfUSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, x10, x11, BitVec.add_zero]
    oblw
  · simp only [SymState.toState_pc, lfUSym.res, E.eval, CmpOp.eval, BinOp.eval, x11, x12, e3]
    have h : (BitVec.ofNat 64 (b+32)).ult (BitVec.ofNat 64 (b+96-32*j)) = decide (j+1 < 3) := by
      rw [VfCommonHelpers.bv_ult_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      exact decide_eq_decide.mpr (by omega)
    rw [h]
    by_cases h0 : j+1 < 3 <;> simp only [h0, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;> exact bv_reloc_off _ _ _ _ rfl
  · apply SymState.memEqOutside s _
    intro kv hkv a ha
    simp only [lfUSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    have hh := ha _ List.mem_cons_self
    rcases hkv with rfl | rfl | rfl <;> simp only [Addr.eval, E.eval, x11, BitVec.add_zero] <;> rintro rfl <;> natw at hh <;> omega
  · simp only [SymState.toState_getReg, lfUSym.res, RegFile.get, E.eval, BinOp.eval, x10, e1]
  · simp only [SymState.toState_getReg, lfUSym.res, RegFile.get, E.eval, BinOp.eval, x11, e3]
  · simp only [SymState.toState_getReg, lfUSym.res, RegFile.get, E.eval, BinOp.eval, x24, e5]
  all_goals
    simp only [SymState.toState_getMem, lfUSym.res, memEval, Addr.eval, E.eval, BinOp.eval, x10, x11, x24, e1, e2, e4, BitVec.add_zero]
    memw

end

end ShrincsGolfCandidate.S2769.Machine.TreeT

end E1TreeLeafFrame
