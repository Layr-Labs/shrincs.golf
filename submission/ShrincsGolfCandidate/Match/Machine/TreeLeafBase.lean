import ShrincsGolfCandidate.Match.Machine.Hash
import ShrincsGolfCandidate.Match.Machine.TreeLeafLay
import ShrincsGolfCandidate.S2795.Machine.TreeLeafFrame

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
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.VmHybrid

set_option maxRecDepth 8000

theorem coef_keep {rs : List (Nat × Nat)} {s t : MachineState} {b : Word} {cs : List Nat} (hm : MemEqOutside rs s t) (h : CoefAt s b cs)
    (hb : CBuf b) (ho : ∀ rng ∈ rs, b.toNat + 296 ≤ rng.1 ∨ rng.2 ≤ b.toNat) : CoefAt t b cs := by
  have hb' : b.toNat = 0x4100 ∨ b.toNat = 0x4300 ∨ b.toNat = 0x4700 := by rcases hb with rfl | rfl | rfl <;> decide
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

/-- `HybridSimRun.seqM_run` with other costs for the first round. -/
theorem hyb_seqM_run_first {α : Type} {f : Nat → OracleComp HashSpec α} {I : Nat → List α → MachineState → Prop} {n m K B m0 K0 : Nat}
    (hstep : ∀ i xs s, i < n → I i xs s → HybridSimRun s (f i) m (fun t a c => I (i + 1) (xs ++ [a]) t ∧ Cost c K B)) (k i : Nat) (xs : List α) (s : MachineState) (hi : i + (k + 1) = n)
    (h0 : HybridSimRun s (f i) m0 (fun t a c => I (i + 1) (xs ++ [a]) t ∧ Cost c K0 B)) :
    HybridSimRun s (seqM f (k + 1) i) (m0 + k * m) (fun t as c => I n (xs ++ as) t ∧ Cost c (K0 + k * K) ((k + 1) * B)) := by
  rw [seqM]
  refine h0.bind_flat (m₂ := k * m) (fun t a c ⟨h1, h2⟩ _ => ?_)
  have h3 := (HybridSimRun.seqM_run' hstep k (i + 1) (xs ++ [a]) t (by omega) h1).map (fun as => a :: as)
  rw [map_eq_bind_pure_comp] at h3
  refine h3.conseq le_rfl ?_
  rintro u as c' ⟨as', ⟨h4, h5⟩, rfl⟩ _
  exact ⟨by rw [show i + 1 + k = n by omega] at h4; simpa using h4, cost_mono (cost_add h2 h5) le_rfl (by rw [Nat.succ_mul]; omega)⟩

theorem hiMaskOf_append (a b : List Node) : hiMaskOf (a ++ b) = hiMaskOf a + 2 ^ a.length * hiMaskOf b := by
  induction b using List.reverseRecOn with
  | nil => simp [hiMaskOf]
  | append_singleton b x ih => rw [← List.append_assoc, hiMaskOf_append_singleton, ih, hiMaskOf_append_singleton, List.length_append, pow_add]; ring

end ShrincsGolfCandidate.S2769.Machine.TreeT
