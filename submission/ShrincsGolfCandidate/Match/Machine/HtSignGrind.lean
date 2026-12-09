import ShrincsGolfCandidate.Match.Machine.HtSignBase
import ShrincsGolfCandidate.Match.Machine.WotsDp
import ShrincsGolfCandidate.Match.Machine.FoldImg

/-! # `ht_sign`: what the old counter search kept (2,760: no counter search; the frame lemmas stay) -/

namespace ShrincsGolfCandidate.S2769.Machine.HtS

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff searchSkipM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false


theorem ofNat_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun h' => by
  have := congrArg BitVec.toNat h'; rw [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at this; exact h this

theorem ofNat_dec {n : Nat} (h : n + 1 < 2 ^ 64) : BitVec.ofNat 64 (n + 1) + 18446744073709551615#64 = BitVec.ofNat 64 n := by
  rw [BitVec.ofNat_add, BitVec.add_assoc, show BitVec.ofNat 64 1 + 18446744073709551615#64 = 0#64 by decide, BitVec.add_zero]

/-! ### What the search keeps -/

/-- Layer, frame and metadata row. -/
structure Geo (l : Nat) (sp m : Word) : Prop where
  l4 : l < 4
  m : m.toNat = RODATA_LO + 128 * l
  sp8 : sp.toNat % 8 = 0
  lo : 0x200000 + 272 ≤ sp.toNat
  hi : sp.toNat + 192 ≤ RODATA_LO

def gClob : List Reg := .x18 :: .x26 :: callerClob
def gR (sp : Word) : List (Nat × Nat) := [(0x1000, 0x1008), (0x1040, 0x1060), (0x1260, 0x1310), (sp.toNat - 48, sp.toNat)]

/-- The fixed words of the hash input. -/
def TailAt (s : MachineState) (tree : Nat) (a b : Node) : Prop :=
  s.getMem 0x1008#64 = BitVec.ofNat 64 tree ∧ s.getMem 0x1010#64 = nodeLo0 a ∧ s.getMem 0x1018#64 = nodeLo1 a ∧ s.getMem 0x1020#64 = nodeLo0 b ∧
    s.getMem 0x1028#64 = nodeLo1 b ∧ s.getMem 0x1030#64 = 0#64 ∧ s.getMem 0x1038#64 = 0#64

structure GI (s : MachineState) (l tree lf tgt : Nat) (a b : Node) (sp m : Word) : Prop where
  x2 : s.getReg .x2 = sp
  x8 : s.getReg .x8 = BitVec.ofNat 64 tgt
  x9 : s.getReg .x9 = BitVec.ofNat 64 (wHdr l lf a b)
  x19 : s.getReg .x19 = BitVec.ofNat 64 (htMaxCtr l)
  x20 : s.getReg .x20 = BitVec.ofNat 64 l
  x27 : s.getReg .x27 = m
  lim : s.getMem (sp + 152#64) = BitVec.ofNat 64 (K_HIT_144 * htCarryT l)
  tl : TailAt s tree a b
  dp : DpInMem s (dpA l) (htW l) (htV l)
  mt : MetaAt s m l

theorem meta_frame {rs : List (Nat × Nat)} {s t : MachineState} {m : Word} {l : Nat} (hl : l < 4) (hm : m.toNat = RODATA_LO + 128 * l) (h : MetaAt s m l)
    (hf : MemEqOutside rs s t) (hr : ∀ rng ∈ rs, rng.2 ≤ RODATA_LO) : MetaAt t m l := fun i hi => by
  have hR : RODATA_LO = 0xfffa70 := rfl
  rw [hf _ fun rng hrng => Or.inr ((hr rng hrng).trans ?_), h i hi]
  rw [addN (by omega)]; omega

theorem dp_addr {l k x : Nat} (hl : l < 4) (hk : k ≤ 11) (hx : x ≤ htV l) : 0x10000 ≤ dpA l + 8192 * k + 512 + 8 * x ∧ dpA l + 8192 * k + 512 + 8 * x < 0x50000 := by
  have h1 : dpA l = 0x28000 ∨ dpA l = 0x10000 := by unfold dpA; split <;> simp
  have h2 : htV l ≤ 444 := by interval_cases l <;> decide
  omega

theorem dp_frame {rs : List (Nat × Nat)} {s t : MachineState} {l : Nat} (hl : l < 4) (h : DpInMem s (dpA l) (htW l) (htV l))
    (hf : MemEqOutside rs s t) (hr : ∀ rng ∈ rs, rng.2 ≤ 0x10000 ∨ 0x50000 ≤ rng.1) : DpInMem t (dpA l) (htW l) (htV l) := fun k hk x hx => by
  have := dp_addr hl hk hx
  rw [hf _ fun rng hrng => ?_, h k hk x hx]
  rw [bv_ofNat_toNat_of_lt (by omega)]; have := hr rng hrng; omega

theorem GI.frame {s t : MachineState} {l tree lf tgt : Nat} {a b : Node} {sp m : Word} (g : Geo l sp m) (h : GI s l tree lf tgt a b sp m)
    (hr : RegsPreserved gClob s t) (hm : MemEqOutside (gR sp) s t) : GI t l tree lf tgt a b sp m := by
  have := g.lo; have := g.hi
  have hR : RODATA_LO = 0xfffa70 := rfl
  have e : ∀ n : Nat, 0x1008 ≤ n → n < 0x1040 → t.getMem (BitVec.ofNat 64 n) = s.getMem (BitVec.ofNat 64 n) := fun n h1 h2 => hm _ (by
    rw [bv_ofNat_toNat_of_lt (by omega)]; simp only [gR, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)
  refine ⟨(hr _ (by decide)).trans h.x2, (hr _ (by decide)).trans h.x8, (hr _ (by decide)).trans h.x9, (hr _ (by decide)).trans h.x19, (hr _ (by decide)).trans h.x20,
    (hr _ (by decide)).trans h.x27, (hm _ ?_).trans h.lim, ?_, dp_frame g.l4 h.dp hm ?_, meta_frame g.l4 g.m h.mt hm ?_⟩
  · rw [show (152#64 : Word) = BitVec.ofNat 64 152 from rfl, addN (by omega)]; simp only [gR, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h.tl
    exact ⟨(e 0x1008 (by decide) (by decide)).trans h1, (e 0x1010 (by decide) (by decide)).trans h2, (e 0x1018 (by decide) (by decide)).trans h3,
      (e 0x1020 (by decide) (by decide)).trans h4, (e 0x1028 (by decide) (by decide)).trans h5, (e 0x1030 (by decide) (by decide)).trans h6,
      (e 0x1038 (by decide) (by decide)).trans h7⟩
  · simp only [gR, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega
  · simp only [gR, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega

end ShrincsGolfCandidate.S2769.Machine.HtS
