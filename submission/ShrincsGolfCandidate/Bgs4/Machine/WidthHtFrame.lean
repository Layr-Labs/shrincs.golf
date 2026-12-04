import ShrincsGolfCandidate.Bgs4.Machine.WidthHtBase
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthHt
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv Base Codebook Images Wire Scheme VerTree WidthVerifyInterface WidthEmit
set_option maxHeartbeats 700000
set_option maxRecDepth 8000

def Protected (n : Nat) : Prop :=
  n<4096 ∨ (0x1350≤n ∧ n<0x1378) ∨ (0x2c00≤n ∧ n<0x2e00) ∨ (0x20000≤n ∧ n<0x20028)

def Safe (ranges : List (Nat × Nat)) : Prop :=
  ∀ r∈ranges,4096≤r.1 ∧ (r.2≤0x1350 ∨ 0x1378≤r.1) ∧
    (r.2≤0x2c00 ∨ 0x2e00≤r.1) ∧ (r.2≤0x20000 ∨ 0x20028≤r.1)

theorem frame {sig pk fs s t} (h : HtInputs sig pk fs s)
    (mem : ∀ a,Protected a.toNat → t.getMem a=s.getMem a) : HtInputs sig pk fs t := by
  refine ⟨h.rankValid,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi;exact (mem _ (Or.inl (by rw [BitVec.toNat_ofNat];omega))).trans (h.key i hi)
  · intro j i hi;have hj : j.val<184 := j.isLt
    exact (mem _ (Or.inl (by rw [BitVec.toNat_ofNat];omega))).trans (h.lows j i hi)
  · intro l hl
    have keep (k : Nat) (hk : k≤72) :
        t.getMem (ADDR_HT_PARAMS+BitVec.ofNat 64 (128*l)+BitVec.ofNat 64 k) =
          s.getMem (ADDR_HT_PARAMS+BitVec.ofNat 64 (128*l)+BitVec.ofNat 64 k) := by
      apply mem
      right;right;left
      change 0x2c00 ≤ (BitVec.ofNat 64 0x2c00+BitVec.ofNat 64 (128*l)+BitVec.ofNat 64 k).toNat ∧
        (BitVec.ofNat 64 0x2c00+BitVec.ofNat 64 (128*l)+BitVec.ofNat 64 k).toNat<0x2e00
      rw [←BitVec.ofNat_add,←BitVec.ofNat_add,BitVec.toNat_ofNat];omega
    have st := keep 0 (by decide)
    rw [show BitVec.ofNat 64 0=0#64 from rfl,BitVec.add_zero] at st
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := h.ht l hl
    exact ⟨st.trans h1,(keep 8 (by decide)).trans h2,(keep 16 (by decide)).trans h3,
      (keep 24 (by decide)).trans h4,(keep 32 (by decide)).trans h5,(keep 40 (by decide)).trans h6,
      (keep 48 (by decide)).trans h7,(keep 56 (by decide)).trans h8,(keep 64 (by decide)).trans h9,(keep 72 (by decide)).trans h10⟩
  · intro j;have hj : j.val<4 := j.isLt
    refine (mem _ (Or.inr (Or.inl ?_))).trans (h.ctrs j)
    rw [BitVec.toNat_ofNat];omega
  · intro j hj;unfold atBit
    rw [mem _ (Or.inr (Or.inr (Or.inr (by rw [BitVec.toNat_ofNat];omega))))]
    exact h.packed j hj
  · change (cursor t).toNat=_
    simp only [cursor,mem 0x20020#64 (Or.inr (Or.inr (Or.inr (by decide))))]
    exact h.cursor
  · intro j hj;unfold atBit
    rw [mem _ (Or.inl (by rw [BitVec.toNat_ofNat];omega))]
    exact h.highs j hj

theorem same {sig pk fs s t} (h : HtInputs sig pk fs s) (mem : ∀ a,t.getMem a=s.getMem a) :
    HtInputs sig pk fs t := frame h (fun a _ => mem a)

theorem scratch {sig pk fs s t ranges} (h : HtInputs sig pk fs s) (mem : MemEqOutside ranges s t)
    (safe : Safe ranges) : HtInputs sig pk fs t := by
  apply frame h
  intro a pa;apply mem a;intro r hr
  have rs := safe r hr;unfold Protected at pa;omega

theorem safe_tree : Safe (htVerTreeMem SP_INIT) := by unfold Safe htVerTreeMem;rw [sp_init_toNat];unfold MEMORY_BYTES;decide

theorem pos_next (l p : Nat) (hl : l<4) (hp : p<2^(37-htBitOffset l)) :
    p/2^htHeight l < 2^htTreeBits l ∧ p/2^htHeight l < 2^(37-htBitOffset (l+1)) := by
  interval_cases l <;> norm_num [htHeight,htBitOffset,htTreeBits] at * <;> omega

def treeSteps (l : Nat) := htVerTreeMaxSteps (htL l) (htHeight l) (htV l) + 62*(htV l+1+htHeight l)
def treeCycles (l : Nat) := htVerTreeMaxCycles (htL l) (htHeight l) (htV l) + 62*(htV l+1+htHeight l)
def stepsLeft : Nat → Nat | 0 => 0 | k+1 => 1750+treeSteps (D_LAYERS-(k+1))+stepsLeft k
def cyclesLeft : Nat → Nat | 0 => 0 | k+1 => 2100+treeCycles (D_LAYERS-(k+1))+cyclesLeft k

theorem budgets : stepsLeft D_LAYERS + 42 ≤ 185000 ∧ cyclesLeft D_LAYERS+42≤500000 := by decide
end ShrincsGolfCandidate.Bgs4.Machine.WidthHt
