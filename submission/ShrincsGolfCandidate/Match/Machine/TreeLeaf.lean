import ShrincsGolfCandidate.Match.Machine.IfaceSign
import ShrincsGolfCandidate.Match.SparseProof
import ShrincsGolfCandidate.Match.Machine.TreeLeafFrame
import ShrincsGolfCandidate.Match.Machine.TreeLeafFieldRun
import ShrincsGolfCandidate.Match.Machine.HtVerBase
import ShrincsGolfCandidate.Match.Machine.TreeLeafPos

section E1TreeLeafChain

/-! # Lane T1: one chain of `ht_leaf` -/

namespace ShrincsGolfCandidate.S2769.Machine.TreeT

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.S2769.Fold (foldA foldM)
open ShrincsGolfCandidate.S2769.Scheme.Fold (foldChainM pairOf)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs

open ShrincsGolfCandidate.S2795.Machine.TreeT

set_option maxRecDepth 8000

/-! ### One call of `run_fold` -/

/-- `n` steps of chain `c`, ordinary or absorbing. `es`: ends of the ordinary chains. -/
def runM (l tree lf c : Nat) (es : List Node) (st n : Nat) (x : Node) : OracleComp HashSpec Node :=
  if c < foldA l then htChainM l tree lf c st n x else foldChainM l tree lf c es st n x

theorem runM_add (l tree lf c : Nat) (es : List Node) (a b st : Nat) (x : Node) :
    runM l tree lf c es st (a + b) x = runM l tree lf c es st a x >>= fun mid => runM l tree lf c es (st + a) b mid := by
  unfold runM; split_ifs
  · exact htChainM_add ..
  · exact foldChainM_add ..

/-- What `run_fold` needs before chain `c`. -/
def FoldPre (s : MachineState) (l tree c : Nat) (es : List Node) : Prop := foldA l ≤ c → es.length = foldA l ∧ if c = foldA l then EndsIn s l es else PairBlk s l tree es

theorem endsKeep {s t : MachineState} {l : Nat} {es : List Node} {rs : List (Nat × Nat)} (hl : l < 4) (h : EndsIn s l es) (hr : t.getReg .x24 = s.getReg .x24) (hm : MemEqOutside rs s t)
    (ho : ∀ r ∈ rs, r.2 ≤ 0x1610 ∨ 0x1750 ≤ r.1) : EndsIn t l es := by
  have hM : 2 * foldM l ≤ 20 := by rcases layer_cases hl with rfl | rfl | rfl | rfl <;> decide
  refine ⟨fun i hi => ?_, hr.trans h.hi⟩
  rw [hm _ fun r hx => by have := ho r hx; natw; omega, hm _ fun r hx => by have := ho r hx; natw; omega]
  exact h.mem i hi

theorem pairKeep {s t : MachineState} {l tree : Nat} {es : List Node} {rs : List (Nat × Nat)} (hl : l < 4) (h : PairBlk s l tree es) (hm : MemEqOutside rs s t)
    (ho : ∀ r ∈ rs, r.2 ≤ 0x3600 ∨ 0x38d0 ≤ r.1) : PairBlk t l tree es := fun p hp => by
  have hM : foldM l ≤ 10 := by rcases layer_cases hl with rfl | rfl | rfl | rfl <;> decide
  have k : ∀ z < 72, t.getMem (BitVec.ofNat 64 (pairA p + z)) = s.getMem (BitVec.ofNat 64 (pairA p + z)) := fun z hz =>
    hm _ fun r hx => by
      have := ho r hx
      have hz' : pairA p + z < 2 ^ 64 ∧ 0x3600 ≤ pairA p + z ∧ pairA p + z < 0x38d0 := by unfold pairA; omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hz'.1]; omega
  have k0 := k 0 (by omega)
  rw [Nat.add_zero] at k0
  rw [k0, k 16 (by omega), k 40 (by omega), k 48 (by omega), k 56 (by omega), k 64 (by omega)]
  exact h p hp

theorem FoldPre.keep {s t : MachineState} {l tree c : Nat} {es : List Node} {rs : List (Nat × Nat)} (hl : l < 4) (h : FoldPre s l tree c es) (hr : t.getReg .x24 = s.getReg .x24)
    (hm : MemEqOutside rs s t) (ho : ∀ r ∈ rs, (r.2 ≤ 0x1610 ∨ 0x1750 ≤ r.1) ∧ (r.2 ≤ 0x3600 ∨ 0x38d0 ≤ r.1)) : FoldPre t l tree c es := fun hc => by
  obtain ⟨h1, h2⟩ := h hc
  refine ⟨h1, ?_⟩
  split_ifs at h2 ⊢
  · exact endsKeep hl h2 hr hm fun r hx => (ho r hx).1
  · exact pairKeep hl h2 hm fun r hx => (ho r hx).2

/-- Costs of a call: `r + a n` steps, `r + b n` cycles. -/
def Rt (l c r a b : Nat) : Prop := (c < foldA l ∧ r = 33 ∧ a = 19 ∧ b = 21) ∨ (c = foldA l ∧ r = 221 ∧ a = 23 ∧ b = 25) ∨ (foldA l < c ∧ r = 45 ∧ a = 23 ∧ b = 25)

/-- The signer can execute three dispatch instructions before entering the fold. -/
def FoldEntry (image : Image) (pc target : Word) (s : MachineState) (extra : Nat) : Prop :=
  ∃ t n, n ≤ 1 + extra ∧ Steps image s n n t ∧ t.pc = target ∧
    t.getReg .x1 &&& ~~~1#64 = pc + 4#64 ∧ RegsPreserved [.x1, .x5] s t ∧ ∀ a, t.getMem a = s.getMem a

theorem directEntry {image : Image} {pc target : Word} (h : CallAt image pc target)
    (s : MachineState) (hp : s.pc = pc) (extra : Nat) : FoldEntry image pc target s extra := by
  obtain ⟨t, st, p, a, r, m⟩ := call_step h s hp
  exact ⟨t, 1, by omega, st, p, a, r.mono (by decide), m⟩

def FullRoute (image : Image) (T : TreeEnt) (l : Nat) : Prop :=
  ∀ s : MachineState, s.pc = T.ht_leaf + 0x114#64 → s.getReg .x8 = BitVec.ofNat 64 l →
    FoldEntry image (T.ht_leaf + 0x114#64) T.run_fold s 3

theorem chainCall {image : Image} {T : TreeEnt} {pad : Word} (hT : TreeLayout image T pad) {off : Word} {extra : Nat}
    (s : MachineState) (entry : FoldEntry image (T.ht_leaf + off) T.run_fold s extra) (l tree lf c start steps : Nat) (nd : Node) (es : List Node) {r a b : Nat} (hR : Rt l c r a b) (hl : l < 4) (hc : c < htL l)
    (hb : start + steps ≤ htW l - 1) (hP : FoldPre s l tree c es)
    (hn : NodeRegs s .x10 .x11 .x12 nd) (h13 : s.getReg .x13 = packHdr0 0 KIND_F_HT l lf c 0 0) (h14 : s.getReg .x14 = BitVec.ofNat 64 tree)
    (h15 : s.getReg .x15 = BitVec.ofNat 64 start) (h16 : s.getReg .x16 = BitVec.ofNat 64 steps) (h17 : s.getReg .x17 = 0#64) :
    SimRun image s (runM l tree lf c es start steps nd) (r + extra + a * steps) (fun t res k =>
      t.pc = T.ht_leaf + off + 4#64 ∧ NodeRegs t .x10 .x11 .x12 res ∧ RegsPreserved callerClob s t ∧ MemEqOutside [(0x1000, 0x1060), (0x3600, 0x38d0)] s t ∧
      (foldA l ≤ c → PairBlk t l tree es) ∧ Cost k (r + extra + b * steps) steps) := by
  obtain ⟨-, -, hW1, hW2, -⟩ := htL_bd hl
  obtain ⟨u, n, hnStep, hu, upc, ura, ur, um⟩ := entry
  have k : ∀ r, r ∉ [Reg.x1, Reg.x5] → u.getReg r = s.getReg r := ur
  have A : ChainArgs u l tree lf c start steps nd := ⟨⟨(k _ (by decide)).trans hn.1, (k _ (by decide)).trans hn.2.1, (k _ (by decide)).trans hn.2.2⟩, (k _ (by decide)).trans h13,
    (k _ (by decide)).trans h14, (k _ (by decide)).trans h15, (k _ (by decide)).trans h16, (k _ (by decide)).trans h17⟩
  by_cases h0 : c < foldA l
  · have h := hT.fold.low u l tree lf c start steps nd upc hl h0 (by omega) A
    rw [runM, if_pos h0]
    obtain ⟨-, rfl, rfl, rfl⟩ | ⟨z, -⟩ | ⟨z, -⟩ := hR
    · refine (SimRun.steps_then hu h).conseq (by omega) ?_
      rintro t res k' ⟨k1, ⟨h2, ⟨h1, h5, h6⟩, h8⟩, _, rfl⟩ _
      exact ⟨h1.trans ura, h2, ur.trans h5 (by decide) (by decide), fun a ha => (h6 a fun r hx => ha r (by simp_all)).trans (um a), fun h => absurd h (by omega),
        cost_mono (cost_add (cost_steps _ _) h8) (by omega) (by omega)⟩
    all_goals omega
  · have P : FoldPre u l tree c es := hP.keep (rs := []) hl (k _ (by decide)) (fun a _ => um a) (by simp)
    obtain ⟨p1, p2⟩ := P (by omega)
    have h := hT.fold.high u l tree lf c start steps nd es upc hl (by omega) hc hb p1 A p2
    rw [runM, if_neg h0]
    have hC : r = 1 + foldC l c ∧ a = 23 ∧ b = 25 := by
      unfold foldC
      rcases hR with ⟨z, -⟩ | ⟨z, rfl, rfl, rfl⟩ | ⟨z, rfl, rfl, rfl⟩
      · omega
      · rw [if_pos z]; exact ⟨rfl, rfl, rfl⟩
      · rw [if_neg (by omega)]; exact ⟨rfl, rfl, rfl⟩
    obtain ⟨rfl, rfl, rfl⟩ := hC
    refine (SimRun.steps_then hu h).conseq (by omega) ?_
    rintro t res k' ⟨k1, ⟨h2, h3, ⟨h1, h5, h6⟩, h8⟩, _, rfl⟩ _
    exact ⟨h1.trans ura, h2, ur.trans h5 (by decide) (by decide), fun a ha => (h6 a ha).trans (um a), fun _ => h3,
      cost_mono (cost_add (cost_steps _ _) h8) (by omega) (by omega)⟩

/-- One chain as the ideal leaf runs it: end and opened value. -/
def oneChainM (l tree lf : Nat) (cs ds : List Nat) (es : List Node) (c : Nat) : OracleComp HashSpec (Node × Node) := do
  let mid ← runM l tree lf c es 0 (htW l - 1 - ds.getD c 0) (startOf cs lf c)
  let fin ← runM l tree lf c es (htW l - 1 - ds.getD c 0) (ds.getD c 0) mid
  pure (fin, mid)

theorem oneChainM_fst (l tree lf : Nat) (cs ds : List Nat) (es : List Node) (c : Nat) (hd : ds.getD c 0 ≤ htW l - 1) :
    Prod.fst <$> oneChainM l tree lf cs ds es c = runM l tree lf c es 0 (htW l - 1) (startOf cs lf c) := by
  conv_rhs => rw [← Nat.sub_add_cancel hd, runM_add, Nat.zero_add]
  simp [oneChainM]

theorem out1 {a : Word} {r : Nat × Nat} (h : a.toNat < r.1 ∨ r.2 ≤ a.toNat) : ∀ x ∈ [r], a.toNat < x.1 ∨ x.2 ≤ a.toNat := List.forall_mem_singleton.2 h
theorem out2 {a : Word} {r r' : Nat × Nat} (h : a.toNat < r.1 ∨ r.2 ≤ a.toNat) (h' : a.toNat < r'.1 ∨ r'.2 ≤ a.toNat) : ∀ x ∈ [r, r'], a.toNat < x.1 ∨ x.2 ≤ a.toNat :=
  List.forall_mem_cons.2 ⟨h, out1 h'⟩

theorem chainStart {image : Image} {T : TreeEnt} {pad : Word} (hT : TreeLayout image T pad) {F l tree lf sv : Nat} {cb : Word} {c : Nat} (cs : List Nat) (es : List Node)
    (s : MachineState) (hpc : s.pc = T.ht_leaf + 0x68#64) (h : LeafRegs s F l tree lf sv cb c) (hl : l < 4) (hlf : lf < 4096) (hc : c < htL l)
    (hF8 : F % 8 = 0) (hFlo : 0x200020 ≤ F) (hFhi : F + 128 ≤ MEMORY_BYTES) (hsv : sv < 2^64)
    (hcb : CBuf cb) (hcs : CoefAt s cb cs) (hP : FoldPre s l tree c es) :
    ∃ t k cy, k ≤ 1434 ∧ cy ≤ 2040 ∧ Steps image s k cy t ∧
      t.pc = T.ht_leaf + (if sv = 0 then 0x104#64 else 0xa0#64) ∧
      RegsPreserved callerClob s t ∧ MemEqOutside [(F-32,F)] s t ∧
      NodeRegs t .x10 .x11 .x12 (startOf cs lf c) ∧ t.getReg .x13 = packHdr0 0 KIND_F_HT l lf c 0 0 ∧
      FoldPre t l tree c es := by
  obtain ⟨hL1, hL2, hW1, hW2, _⟩ := htL_bd hl
  have hc' : c < 22 := by omega
  have hFhi' := hFhi
  unfold MEMORY_BYTES at hFhi'
  -- start value
  obtain ⟨s1, a1, p1, r1, m1, v1, w1⟩ := lfA_spec hT s hpc h hlf hc'
  obtain ⟨s2, a2, p2, ra2, r2, m2⟩ := call_step hT.ht_leaf_c0 s1 p1
  have R2 : RegsPreserved callerClob s s2 := r1.trans r2 (fun _ h => h) (by decide)
  have M2 : ∀ a, s2.getMem a = s.getMem a := fun a => (m2 a).trans (m1 a)
  have sp2 : (s2.getReg .x2).toNat = F := by rw [(h.keep R2).r2, BitVec.toNat_ofNat]; omega
  obtain ⟨s3, n3, y3, hn3, hy3, a3, v3, p3, r3, m3⟩ := polyAt_spec hT.field s2 p2 (L_MAX * (lf % 12) + c + 1) cb cs (by simp only [L_MAX]; omega) hcb
    (coef_keep (rs := []) (fun a _ => M2 a) hcs hcb (by simp)) ⟨by rw [sp2]; exact hF8, by rw [sp2]; omega, by rw [sp2]; unfold MEMORY_BYTES; omega⟩
    ((r2 _ (by decide)).trans v1) ((r2 _ (by decide)).trans w1)
  rw [ra2] at p3
  have R3 : RegsPreserved callerClob s s3 := R2.trans r3 (fun _ h => h) (fun _ h => h)
  have M3 : MemEqOutside [(F - 32, F)] s s3 := fun a ha => (m3 a (by rw [stk, sp2]; exact ha)).trans (M2 a)
  obtain ⟨s4, a4, p4, r4, m4, v4⟩ := lfB_spec hT s3 (by rw [p3, BitVec.add_assoc]; rfl) (h.keep R3) hl hlf hc' (by omega)
  have R4 : RegsPreserved callerClob s s4 := R3.trans r4 (fun _ h => h) (by decide)
  have M4 : MemEqOutside [(F - 32, F)] s s4 := fun a ha => (m4 a).trans (M3 a ha)
  have V4 : NodeRegs s4 .x10 .x11 .x12 (startOf cs lf c) :=
    ⟨(r4 _ (by decide)).trans v3.1, (r4 _ (by decide)).trans v3.2.1, (r4 _ (by decide)).trans v3.2.2⟩
  have A4 := ((a1.trans a2).trans a3).trans a4
  have P4 : FoldPre s4 l tree c es := hP.keep hl (R4 _ (by decide)) M4 (by simp only [List.forall_mem_singleton]; omega)
  exact ⟨s4,7+1+n3+6,13+1+y3+6,by omega,by omega,A4,p4,R4,M4,V4,v4,P4⟩

theorem oneChain_spec {image : Image} {T : TreeEnt} {pad : Word} (hT : TreeLayout image T pad) {F l tree lf sv : Nat} {cb : Word} {c : Nat} (route : FullRoute image T l) (cs ds : List Nat) (es : List Node) {r a b : Nat} (hR : Rt l c r a b)
    (s : MachineState) (hpc : s.pc = T.ht_leaf + 0x68#64) (h : LeafRegs s F l tree lf sv cb c) (hl : l < 4) (hlf : lf < 4096) (hc : c < htL l)
    (hF8 : F % 8 = 0) (hFlo : 0x200020 ≤ F) (hFhi : F + 128 ≤ MEMORY_BYTES) (h0 : sv = 0)
    (hcb : CBuf cb) (hcs : CoefAt s cb cs) (hds : ds.getD c 0 < htW l) (hP : FoldPre s l tree c es) :
    SimRun image s (oneChainM l tree lf cs ds es c) (1470 + 2 * r + a * (htW l - 1)) (fun t y k =>
      t.pc = T.ht_leaf + 0x118#64 ∧ NodeRegs t .x10 .x11 .x12 y.1 ∧ RegsPreserved callerClob s t ∧
      MemEqOutside [(0x1000, 0x1060), (0x3600, 0x38d0), (F - 32, F), (F + 104, F + 128)] s t ∧
      (foldA l ≤ c → PairBlk t l tree es) ∧ Cost k (2070 + 2 * r + b * (htW l - 1)) (htW l - 1)) := by
  obtain ⟨s4,_,_,hk,hy,A4,p4,R4,M4,V4,v4,P4⟩ :=
    chainStart hT cs es s hpc h hl hlf hc hF8 hFlo hFhi (by omega) hcb hcs hP
  rw [if_pos h0] at p4
  obtain ⟨s5, a5, p5, r5, m5, x14, x15, x16, x17⟩ := lfG_spec hT s4 p4 (h.keep R4)
  have run := chainCall (off := 0x114#64) hT s5 (route s5 p5 ((r5 _ (by decide)).trans (h.keep R4).r8)) l tree lf c 0 (htW l - 1) (startOf cs lf c) es hR hl hc (by omega) (P4.keep (rs := []) hl (r5 _ (by decide)) (fun a _ => m5 a) (by simp))
    ⟨(r5 _ (by decide)).trans V4.1, (r5 _ (by decide)).trans V4.2.1, (r5 _ (by decide)).trans V4.2.2⟩ ((r5 _ (by decide)).trans v4) x14 x15 x16 x17
  rw [← oneChainM_fst l tree lf cs ds es c (by omega)] at run
  refine (SimRun.steps_then (A4.trans a5) (simRun_ghost 0 run)).conseq (by omega) ?_
  rintro t y k ⟨k1, ⟨q1, q2, q3, q4, qP, q5⟩, _, rfl⟩ _
  refine ⟨by rw [q1, BitVec.add_assoc]; rfl, q2, (R4.trans r5 (fun _ h => h) (by decide)).trans q3 (fun _ h => h) (fun _ h => h), fun a ha => ?_,
    qP, cost_mono (cost_add (cost_steps _ _) q5) (by omega) (by omega)⟩
  rw [q4 a (out2 (ha _ (by simp)) (ha _ (by simp))), m5, M4 a (out1 (ha _ (by simp)))]

end ShrincsGolfCandidate.S2769.Machine.TreeT

end E1TreeLeafChain

section E1TreeLeafRun

/-! # Lane T1: the chain loop of `ht_leaf` and the leaf hash -/

namespace ShrincsGolfCandidate.S2769.Machine.TreeT

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.S2769.Fold (foldA foldM)
open ShrincsGolfCandidate.S2769.Scheme.Fold (wireFoldLeaf)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine

open ShrincsGolfCandidate.S2795.Machine.TreeT

set_option maxRecDepth 8000

theorem getD_snoc {α : Type} (xs : List α) (a d : α) (j : Nat) (hj : j < xs.length + 1) :
    (xs ++ [a]).getD j d = if j < xs.length then xs.getD j d else a := by
  split_ifs with h
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]
  · obtain rfl : j = xs.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl

/-- The nonzero argument selects the layer's retained traces. -/
def saveR (sv l : Nat) : Nat × Nat := if sv = 0 then (0, 0) else (activeBase l, activeBase (l+1))

/-- Before chain `i`: `s` is the state at the entry of `ht_leaf`, `xs` the chains that are done. -/
structure LeafInv (T : TreeEnt) (F l tree lf sv : Nat) (cb : Word) (s : MachineState) (i : Nat) (xs : List (Node × Node)) (t : MachineState) : Prop where
  pc : t.pc = T.ht_leaf + if i < htL l then 0x68#64 else 0x140#64
  regs : LeafRegs t F l tree lf sv cb i
  len : xs.length = i
  hi : t.getReg .x24 = BitVec.ofNat 64 (hiMaskOf (xs.map Prod.fst))
  keep : RegsPreserved leafAll s t
  mem : MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), saveR sv l, (F - 32, F + 128)] s t
  saved : Saved leafSave F s t
  ends : ∀ j < i, t.getMem (BitVec.ofNat 64 (0x1610 + 16 * j)) = nodeLo0 (xs.getD j 0).1 ∧ t.getMem (BitVec.ofNat 64 (0x1618 + 16 * j)) = nodeLo1 (xs.getD j 0).1
  zero : ∀ n, 0x1610 + 16 * i ≤ n → n < 0x1780 → n % 8 = 0 → t.getMem (BitVec.ofNat 64 n) = 0#64
  activeEnds : sv ≠ 0 → ∀ x ∈ xs.map Prod.fst, InChain x
  pair : foldA l < i → PairBlk t l tree ((xs.map Prod.fst).take (foldA l))

/-- What chain `i` needs. -/
theorem LeafInv.pre {T : TreeEnt} {F l tree lf sv : Nat} {cb : Word} {s : MachineState} {i : Nat} {xs : List (Node × Node)} {t : MachineState} (hl : l < 4)
    (I : LeafInv T F l tree lf sv cb s i xs t) : FoldPre t l tree i ((xs.map Prod.fst).take (foldA l)) := fun hi => by
  obtain ⟨hL1, hL2, -, -, hA, hM⟩ := htL_bd hl
  have hlen := I.len
  refine ⟨by rw [List.length_take, List.length_map]; omega, ?_⟩
  split_ifs with h
  · have e : (xs.map Prod.fst).take (foldA l) = xs.map Prod.fst := List.take_of_length_le (by rw [List.length_map]; omega)
    rw [e]
    refine ⟨fun j hj => ?_, I.hi⟩
    by_cases h1 : j < i
    · have g : (xs.map Prod.fst).getD j 0 = (xs.getD j 0).1 := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by omega)]; rfl
      rw [g]; exact I.ends j h1
    · rw [List.getD_eq_default _ _ (by rw [List.length_map]; omega), show nodeLo0 0 = 0#64 from rfl, show nodeLo1 0 = 0#64 from rfl]
      have : htL l % 21 ≤ 1 := by omega
      exact ⟨I.zero _ (by omega) (by omega) (by omega), I.zero _ (by omega) (by omega) (by omega)⟩
  · exact I.pair (by omega)

/-- The shared ten instructions after either chain path update the packed
end buffer and the high-bit mask. Only an active leaf may write a trace. -/
theorem advance {T : TreeEnt} {F l tree lf sv i : Nat} {cb : Word} {s t u v : MachineState}
    {xs : List (Node × Node)} {y : Node × Node} {es : List Node}
    (hl : l < 4) (hi : i < htL l) (hFlo : 0x200020 ≤ F) (hFhi : F + 128 ≤ MEMORY_BYTES)
    (region : sv ≠ 0 → 0x1780 ≤ activeBase l ∧ activeBase (l+1) ≤ F)
    (I : LeafInv T F l tree lf sv cb s i xs t) (hes : foldA l ≤ i → es = (xs.map Prod.fst).take (foldA l))
    (n1 : NodeRegs u .x10 .x11 .x12 y.1) (r1 : RegsPreserved callerClob t u)
    (m1 : MemEqOutside [(0x1000,0x1060),(0x3600,0x38d0),saveR sv l,(F-32,F),(F+104,F+128)] t u)
    (inc : sv ≠ 0 → InChain y.1) (oP : foldA l ≤ i → PairBlk u l tree es)
    (p2 : v.pc = T.ht_leaf + (if i + 1 < htL l then 0x68#64 else 0x140#64))
    (r2 : RegsPreserved [.x5,.x6,.x24,.x27] u v)
    (m2 : MemEqOutside [(0x1610 + 16 * i, 0x1620 + 16 * i)] u v)
    (x27 : v.getReg .x27 = BitVec.ofNat 64 (i+1))
    (x24 : v.getReg .x24 = u.getReg .x24 ||| (u.getReg .x12 <<< i))
    (g0 : v.getMem (BitVec.ofNat 64 (0x1610 + 16 * i)) = u.getReg .x10)
    (g1 : v.getMem (BitVec.ofNat 64 (0x1618 + 16 * i)) = u.getReg .x11) :
    LeafInv T F l tree lf sv cb s (i+1) (xs ++ [y]) v := by
  have hL2 := (htL_bd hl).2.1
  unfold MEMORY_BYTES at hFhi
  have R := I.regs.keep r1
  have k : ∀ r, r ∉ [Reg.x5, .x6, .x24, .x27] → v.getReg r = u.getReg r := r2
  -- memory seen from `t`
  have M : ∀ a : Word, (a.toNat < 0x1000 ∨ 0x1060 ≤ a.toNat) → (a.toNat < 0x3600 ∨ 0x38d0 ≤ a.toNat) → (a.toNat < 0x1610 + 16 * i ∨ 0x1620 + 16 * i ≤ a.toNat) → (a.toNat < F - 32 ∨ F ≤ a.toNat) →
      (a.toNat < F + 104 ∨ F + 128 ≤ a.toNat) →
      (a.toNat < (saveR sv l).1 ∨ (saveR sv l).2 ≤ a.toNat) → v.getMem a = t.getMem a := by
    intro a h1 h6 h2 h3 h4 h5
    rw [m2 a (by simp only [List.forall_mem_singleton]; exact h2), m1 a]
    simp; exact ⟨h1,h6,h5,h3,h4⟩
  have far : ∀ a : Word, (a.toNat < 0x1780 ∨ F ≤ a.toNat) →
      a.toNat < (saveR sv l).1 ∨ (saveR sv l).2 ≤ a.toNat := by
    intro z hz
    unfold saveR
    split_ifs with h
    · omega
    · have := region h; omega
  have hlen := I.len
  refine ⟨p2, ⟨(k _ (by decide)).trans R.r2, (k _ (by decide)).trans R.r8, (k _ (by decide)).trans R.r9, (k _ (by decide)).trans R.r18,
    (k _ (by decide)).trans R.r19, (k _ (by decide)).trans R.r20, (k _ (by decide)).trans R.r21, (k _ (by decide)).trans R.r22, x27⟩,
    by simp [hlen], ?_, (I.keep.trans r1 (fun _ h => h) (by decide)).trans r2 (fun _ h => h) (by decide), fun a ha => ?_, fun p hp => ?_, fun j hj => ?_,
    fun n h1 h2 h3 => ?_, fun h => ?_, fun h => ?_⟩
  · rw [x24, r1 .x24 (by decide), I.hi, n1.2.2, List.map_append, List.map_singleton, ← hiMaskOf_or_append _ _ (by rw [List.length_map]; omega),
      List.length_map, hlen]
  · have ha' := ha
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha'
    rw [M a (by omega) (by omega) (by omega) (by omega) (by omega) ha'.2.2.2.1, I.mem a ha]
  · have h104 : p.2 ≤ 96 := by revert p; decide
    rw [M _ (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega) (far _ (by natw; omega)), I.saved p hp]
  · rw [getD_snoc _ _ _ _ (by omega), hlen]
    split_ifs with h
    · rw [M _ (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega) (far _ (by natw; omega)),
        M _ (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega) (far _ (by natw; omega))]
      exact I.ends j h
    · obtain rfl : j = i := by omega
      exact ⟨g0.trans n1.1, g1.trans n1.2.1⟩
  · rw [M _ (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega) (far _ (by natw; omega))]
    exact I.zero n (by omega) h2 h3
  · rw [List.map_append,List.map_singleton,List.forall_mem_append,List.forall_mem_singleton]
    exact ⟨I.activeEnds h,inc h⟩
  · have e : (((xs ++ [y]).map Prod.fst).take (foldA l)) = es := by
      rw [hes (by omega), List.map_append, List.take_append_of_le_length (by rw [List.length_map]; omega)]
    rw [e]
    exact pairKeep hl (oP (by omega)) m2 (by simp only [List.forall_mem_singleton]; omega)

theorem leafLoop_step {image : Image} {T : TreeEnt} {pad : Word} (hT : TreeLayout image T pad) {F l tree lf sv : Nat} {cb : Word} (route : FullRoute image T l) (cs ds : List Nat) (s : MachineState)
    (hl : l < 4) (hlf : lf < 4096) (hF8 : F % 8 = 0) (hFlo : 0x200020 ≤ F) (hFhi : F + 128 ≤ MEMORY_BYTES) (h0 : sv = 0)
    (hcb : CBuf cb) (hcs : CoefAt s cb cs) (hds : ∀ c, ds.getD c 0 < htW l) (i : Nat) (xs : List (Node × Node)) (t : MachineState) (hi : i < htL l) (I : LeafInv T F l tree lf sv cb s i xs t) (es : List Node)
    (hes : foldA l ≤ i → es = (xs.map Prod.fst).take (foldA l)) {r a b : Nat} (hR : Rt l i r a b) :
    SimRun image t (oneChainM l tree lf cs ds es i) (1480 + 2 * r + a * (htW l - 1)) (fun u y c => LeafInv T F l tree lf sv cb s (i + 1) (xs ++ [y]) u ∧
      Cost c (2080 + 2 * r + b * (htW l - 1)) (htW l - 1)) := by
  obtain ⟨hL1, hL2, hW1, hW2, _⟩ := htL_bd hl
  have pre : FoldPre t l tree i es := fun h => by rw [hes h]; exact I.pre hl h
  have hFhi' := hFhi
  unfold MEMORY_BYTES at hFhi'
  have hb : cb.toNat = 0x5c00 ∨ cb.toNat = 0x6000 ∨ cb.toNat = 0x6400 := by rcases hcb with rfl | rfl | rfl <;> decide
  have run := oneChain_spec hT route cs ds es hR t (by rw [I.pc, if_pos hi]) I.regs hl hlf hi hF8 hFlo hFhi h0 hcb
    (coef_keep I.mem hcs hcb (by simp [saveR,h0]; omega)) (hds i) pre
  refine (SimRun.then_steps_var (M := 10) run ?_).conseq (by omega) (fun _ _ _ h _ => h)
  rintro u y c ⟨p1, n1, r1, m1, oP, c1⟩ _
  obtain ⟨v, st, p2, r2, m2, x27, x24, g0, g1⟩ := lfH_spec hT u p1 (I.regs.keep r1) hi hL2
  refine ⟨10, 10, v, le_rfl, st, ?_, cost_mono (cost_add c1 (cost_steps _ _)) (by omega) (by omega)⟩
  exact advance hl hi hFlo hFhi (fun h => absurd h0 h) I hes n1 r1
    (m1.mono (by intro a ha; simp at ha ⊢; omega)) (fun h => absurd h0 h) oP p2 r2 m2 x27 x24 g0 g1

/-- The nonce search reads three 32-byte slots per physical leaf. -/
def staged (s : MachineState) (lf : Nat) (ys : List Node) : Prop :=
  ys.length = 3 ∧ ∀ j < 3, NodeAt s (BitVec.ofNat 64 (0x70000 + 96 * lf + 32*j)) (ys.getD j 0)

theorem copy_ends {image : Image} {T : TreeEnt} {pad : Word} (hT : TreeLayout image T pad)
    (s : MachineState) (a b : Nat) (ys : List Node) (hlen : ys.length = 3)
    (ha : a % 8 = 0) (ha' : a + 64 ≤ 0x1800) (hb : b % 8 = 0)
    (hb0 : 0x70000 ≤ b) (hb' : b + 96 ≤ 0x87400)
    (src : ∀ i < 3, s.getMem (BitVec.ofNat 64 (a + 16*i + 16)) = nodeLo0 (ys.getD i 0) ∧
        s.getMem (BitVec.ofNat 64 (a + 16*i + 24)) = nodeLo1 (ys.getD i 0))
    (pc : s.pc = T.ht_leaf + 0x15c#64) (x10 : s.getReg .x10 = BitVec.ofNat 64 a)
    (x11 : s.getReg .x11 = BitVec.ofNat 64 b) (x12 : s.getReg .x12 = BitVec.ofNat 64 (b+96))
    (x24 : s.getReg .x24 = BitVec.ofNat 64 (hiMaskOf ys)) :
    ∀ j ≤ 3, ∃ t, Steps image s (10*j) (10*j) t ∧
      t.pc = T.ht_leaf + (if j < 3 then 0x15c#64 else 0x184#64) ∧
      RegsPreserved (.x24 :: callerClob) s t ∧ MemEqOutside [(b, b+32*j)] s t ∧
      t.getReg .x10 = BitVec.ofNat 64 (a+16*j) ∧ t.getReg .x11 = BitVec.ofNat 64 (b+32*j) ∧
      t.getReg .x12 = BitVec.ofNat 64 (b+96) ∧ t.getReg .x24 = BitVec.ofNat 64 (hiMaskOf ys / 2^j) ∧
      ∀ i < j, NodeAt t (BitVec.ofNat 64 (b+32*i)) (ys.getD i 0) := by
  intro j hj
  induction j with
  | zero =>
    exact ⟨s, Steps.refl s, pc, fun _ _ => rfl, fun _ _ => rfl, x10, x11, x12, by simpa using x24, fun i h => absurd h (by omega)⟩
  | succ j ih =>
    obtain ⟨u, st, up, ur, um, u10, u11, u12, u24, slots⟩ := ih (by omega)
    rw [if_pos (by omega)] at up
    have hm := hiMaskOf_lt_pow ys
    rw [hlen] at hm
    obtain ⟨t, st', tp, tr, tm, t10, t11, t12, t24, g0, g8, g16⟩ :=
      lfU_spec hT u up (a+16*j) (b+32*j) j (hiMaskOf ys / 2^j)
        (by omega) (by omega) (by omega) (by omega) (by omega)
        ((Nat.div_le_self _ _).trans_lt hm) u10 u11 (by rw [u12]; congr 1; omega) u24
    refine ⟨t, Steps.of_eq (st.trans st') (by omega) (by omega), tp,
      ur.trans tr (fun _ h => h) (fun _ h => h), memOut_trans um tm (by intro a h; mout) (by intro a h; mout),
      t10, t11, t12.trans u12, ?_, ?_⟩
    · rw [t24, Nat.div_div_eq_div_mul, pow_succ]
    · intro i hi
      by_cases he : i = j
      · subst i
        have hsrc := src j (by omega)
        have hhi := hiMaskOf_bit ys (i := j) (by omega)
        rw [← List.getD_eq_getElem ys 0 (show j < ys.length by omega)] at hhi
        refine ⟨g0.trans ((um _ ?_).trans hsrc.1), g8.trans ((um _ ?_).trans hsrc.2), g16.trans (congrArg _ hhi)⟩ <;>
          simp only [List.forall_mem_singleton] <;> natw <;> omega
      · exact (slots i (by omega)).of_memEqOutside tm
          (by simp only [List.forall_mem_singleton]; natw; omega)
          (by simp only [List.forall_mem_singleton]; natw; omega)
          (by simp only [List.forall_mem_singleton]; natw; omega)

/-- Stage the absorbing ends and return without making a leaf query. -/
theorem leafTail_core {image : Image} {T : TreeEnt} {pad : Word} (hT : TreeLayout image T pad) {F l tree lf sv : Nat} {cb : Word} (s : MachineState)
    (hl : l < 4) (hlf : lf < 992) (hF8 : F % 8 = 0) (hFlo : 0x200020 ≤ F) (hFhi : F + 128 ≤ MEMORY_BYTES)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (F + 128)) (xs : List (Node × Node)) (t : MachineState)
    (I : LeafInv T F l tree lf sv cb s (htL l) xs t) :
    ∃ u, Steps image t 56 59 u ∧ u.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved callerClob s u ∧
      MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), saveR sv l,
        (0x70000 + 96*lf, 0x70000 + 96*lf + 96), (F - 32, F + 128)] s u ∧
      staged u lf ((xs.drop (foldA l)).map Prod.fst) ∧
      MemEqOutside [(0x70000 + 96*lf, 0x70000 + 96*lf + 96)] t u := by
  obtain ⟨hL1, hL2, hW1, hW2, hA, _⟩ := htL_bd hl
  have hFhi' := hFhi
  unfold MEMORY_BYTES at hFhi'
  have hlen := I.len
  have hld : ((xs.drop (foldA l)).map Prod.fst).length = 3 := by rw [List.length_map, List.length_drop]; omega
  have hhm : hiMaskOf ((xs.drop (foldA l)).map Prod.fst) < 2 ^ 24 := lt_of_lt_of_le (hiMaskOf_lt_pow _) (Nat.pow_le_pow_right (by decide) (by omega))
  have h24 : t.getReg .x24 >>> (htL l - 3) = BitVec.ofNat 64 (hiMaskOf ((xs.drop (foldA l)).map Prod.fst)) := by
    have e := hiMaskOf_append ((xs.take (foldA l)).map Prod.fst) ((xs.drop (foldA l)).map Prod.fst)
    have hlt := hiMaskOf_lt_pow ((xs.take (foldA l)).map Prod.fst)
    have hall := hiMaskOf_lt_pow (xs.map Prod.fst)
    rw [← List.map_append, List.take_append_drop] at e
    rw [List.length_map, List.length_take, Nat.min_eq_left (by omega)] at e hlt
    rw [List.length_map] at hall
    have h64 : hiMaskOf (xs.map Prod.fst) < 2 ^ 64 := hall.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    rw [I.hi, show htL l - 3 = foldA l by omega]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64, Nat.mod_eq_of_lt (hhm.trans (by decide)), Nat.shiftRight_eq_div_pow, e,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlt, Nat.zero_add]
  obtain ⟨t1, a1, p1, r1, m1, x10, x11, x12, x24⟩ := lfQ_spec hT t
    (by rw [I.pc, if_neg (by omega)]) I.regs hl _ h24
  let ys := (xs.drop (foldA l)).map Prod.fst
  have src : ∀ i < 3, t1.getMem (BitVec.ofNat 64 (0x15d0 + 16*htL l + 16*i + 16)) = nodeLo0 (ys.getD i 0) ∧
      t1.getMem (BitVec.ofNat 64 (0x15d0 + 16*htL l + 16*i + 24)) = nodeLo1 (ys.getD i 0) := by
    intro i hi
    have e : ys.getD i 0 = (xs.getD (foldA l+i) 0).1 := by
      unfold ys
      rw [List.getD_eq_getElem _ _ (by omega), List.getElem_map, List.getElem_drop,
        List.getD_eq_getElem _ _ (by omega)]
    rw [m1, m1, e, show 0x15d0 + 16*htL l + 16*i + 16 = 0x1610 + 16*(foldA l+i) by omega,
      show 0x15d0 + 16*htL l + 16*i + 24 = 0x1618 + 16*(foldA l+i) by omega]
    exact I.ends _ (by omega)
  obtain ⟨t4, a4, p4, r4, m4, _, _, _, _, slots⟩ :=
    copy_ends hT t1 _ _ ys hld (by omega) (by omega) (by omega) (by omega) (by omega) src p1 x10 x11 x12 x24 3 le_rfl
  have R4 := r1.trans (c := .x24 :: callerClob) r4 (fun _ h => h) (fun _ h => h)
  have sv4 : Saved leafSave F s t4 := by
    intro p hp
    have h104 : p.2 ≤ 96 := by revert p; decide
    rw [m4 _ (by simp only [List.forall_mem_singleton]; natw; omega), m1, I.saved p hp]
  obtain ⟨t5, a5, p5, r5, m5, v5, s5⟩ := lfX_spec hT t4 p4 ((R4 _ (by decide)).trans I.regs.r2) hF8 hFhi
  have S5 : ∀ p ∈ leafSave, t5.getReg p.1 = s.getReg p.1 := fun p hp => (s5 p hp).trans (sv4 p hp)
  refine ⟨t5, (a1.trans a4).trans a5, ?_, ?_, fun a ha => ?_, ⟨hld, fun j hj => ?_⟩, fun a ha => (m5 a).trans ((m4 a ha).trans (m1 a))⟩
  · rw [p5, S5 (.x1, 0) (by decide)]
  · have sub1 : ∀ r ∈ Reg.x2 :: leafSave.map Prod.fst, r ∈ leafAll := by decide
    have sub2 : ∀ r ∈ leafAll, r ∈ callerClob ∨ r = .x2 ∨ r ∈ leafSave.map Prod.fst := by decide
    have R5 : ∀ r, r ∉ leafAll → t5.getReg r = s.getReg r := fun r hr =>
      ((r5 r (fun h => hr (sub1 r h))).trans (R4 r (fun h => hr ((by decide : ∀ r ∈ Reg.x24 :: callerClob, r ∈ leafAll) r h)))).trans (I.keep r hr)
    intro r hr
    by_cases h2 : r = .x2
    · subst h2; exact v5.trans hsp.symm
    by_cases h3 : r ∈ leafSave.map Prod.fst
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h3
      exact S5 p hp
    · refine R5 r fun h => ?_
      rcases sub2 r h with h | h | h
      exacts [hr h, h2 h, h3 h]
  · rw [m5, m4 a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha ⊢; omega), m1, I.mem a]
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha ⊢
    exact ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.2⟩
  · have e := slots j hj
    unfold NodeAt at e ⊢
    simp only [m5]
    exact e

theorem leafTail_spec {image : Image} {T : TreeEnt} {pad : Word} (hT : TreeLayout image T pad) {F l tree lf sv : Nat} {cb : Word} (s : MachineState)
    (hl : l < 4) (hlf : lf < 992) (hF8 : F % 8 = 0) (hFlo : 0x200020 ≤ F) (hFhi : F + 128 ≤ MEMORY_BYTES)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (F + 128)) (xs : List (Node × Node)) (t : MachineState)
    (I : LeafInv T F l tree lf sv cb s (htL l) xs t) :
    ∃ u, Steps image t 56 59 u ∧ u.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved callerClob s u ∧
      MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), saveR sv l,
        (0x70000 + 96*lf, 0x70000 + 96*lf + 96), (F - 32, F + 128)] s u ∧
      staged u lf ((xs.drop (foldA l)).map Prod.fst) := by
  obtain ⟨u,run,pc,r,m,st,-⟩ := leafTail_core hT s hl hlf hF8 hFlo hFhi hsp xs t I
  exact ⟨u,run,pc,r,m,st⟩

end ShrincsGolfCandidate.S2769.Machine.TreeT

end E1TreeLeafRun

section E1TreeLeaf

/-! # Lane T1: `leaf_pos` and `ht_leaf` (keygen and sign) -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.S2769.Fold (foldA foldM)
open ShrincsGolfCandidate.S2769.Scheme.Fold (wireFoldLeaf foldChainM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine

open ShrincsGolfCandidate.S2795.Machine.TreeT

set_option maxRecDepth 8000

private theorem erase_dup {run : Sparse.Run} (hr : Sparse.Chain run) (n : Nat) (x : Node) :
    Sparse.Erases (run 0 n x >>= fun y => pure (y,y)) (fun p => (p.1, ([] : List Node)))
      (traceM run false n 0 x) := by
  intro δ k
  rw [Sparse.trace_false hr]
  simp only [bind_assoc, pure_bind]

private theorem folded_in (l tree lf c : Nat) (es : List Node) (st n : Nat) (x : Node) :
    PathInv InChain (foldChainM l tree lf c es st (n+1) x) := by
  induction n generalizing st x with
  | zero =>
    rw [foldChainM]
    intro a
    change InChain (chainNodeOf a)
    have := (a.extractLsb' 0 121).isLt
    unfold InChain CHAIN_RADIX chainNodeOf HI_A
    rw [BitVec.toNat_ofNat]
    omega
  | succ n ih =>
    rw [foldChainM]
    exact fun a => ih _ _

private theorem seq_in (f : Nat → OracleComp HashSpec (Node × Node))
    (hf : ∀ c, PathInv (fun p => InChain p.1) (f c)) (n i : Nat) :
    PathInv (fun ys => ∀ x ∈ ys.map Prod.fst, InChain x) (seqM f n i) := by
  induction n generalizing i with
  | zero => rw [seqM]; exact fun _ h => nomatch h
  | succ n ih =>
    rw [seqM]
    refine PathInv.bind (hf i) fun x hx => PathInv.bind (ih _) fun xs hxs => ?_
    change ∀ y ∈ (x :: xs).map Prod.fst, InChain y
    rw [List.map_cons, List.forall_mem_cons]
    exact ⟨hx, hxs⟩

/-- A non-active leaf stages its three unsealed ends for nonce search. -/
theorem htLeaf_layout {image : Image} {E : TreeEnt} {pad : Word} (hT : TreeLayout image E pad) (s : MachineState) (hpc : s.pc = E.ht_leaf)
    (l tree lf : Nat) (cs : List Nat) (cb : Word) (hl : l < 4) (route : TreeT.FullRoute image E l) (hlf : lf < htN l) (hcb : CBuf cb)
    (hcs : CoefAt s cb cs)
    (hsp : StackOK s 160) (ha0 : s.getReg .x10 = BitVec.ofNat 64 l) (ha1 : s.getReg .x11 = BitVec.ofNat 64 tree)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 lf) (ha3 : s.getReg .x13 = 0#64) (ha4 : s.getReg .x14 = BitVec.ofNat 64 (htL l))
    (ha5 : s.getReg .x15 = BitVec.ofNat 64 (htW l - 1)) (ha6 : s.getReg .x16 = cb) :
    SimRun image s (htLeafM l tree lf cs false) 58000 (fun t r c =>
      Ret s t callerClob [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (0x70000 + 96*lf, 0x70000 + 96*lf + 96), stk s 160] ∧
      TreeT.staged t lf r.1 ∧ (∀ x ∈ r.1, InChain x) ∧ r.2 = [] ∧
      Cost c 74000 (htL l * (htW l - 1))) := by
  obtain ⟨hL1, hL2, hW1, hW2, hA, -⟩ := TreeT.htL_bd hl
  obtain ⟨sp8, splo, sphi⟩ := hsp
  have hN := TreeT.htN_bd hl
  let sv : Nat := 0
  let ds : List Nat := []
  have hds : ∀ c, ds.getD c 0 < htW l := fun c => by simp [ds]; omega
  obtain ⟨F, hF⟩ : ∃ F, (s.getReg .x2).toNat = F + 128 := ⟨(s.getReg .x2).toNat - 128, by omega⟩
  have hx2 : s.getReg .x2 = BitVec.ofNat 64 (F + 128) := by rw [← hF, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hmb : MEMORY_BYTES = 16777216 := rfl
  rw [hF] at sp8 splo sphi
  obtain ⟨t, a1, p1, r1, m1, R1, x24, S1, z1⟩ := TreeT.lfP_spec hT s hpc hx2 (by omega) (by omega) sphi ha0 ha1 ha2 (show s.getReg .x13 = BitVec.ofNat 64 sv from ha3) ha4 ha5 ha6
  have I0 : TreeT.LeafInv E F l tree lf sv cb s 0 [] t := by
    refine ⟨by rw [p1, if_pos (by omega)], R1, rfl, x24, r1, m1.mono fun a ha => ?_, S1, fun _ h => absurd h (by omega), fun n h1 h2 h3 => z1 n (by omega) h2 h3,
      fun _ _ h => absurd h (by omega), fun h => absurd h (by omega)⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha ⊢
    omega
  -- one round, for any chain
  have step := TreeT.leafLoop_step (F := F) (l := l) (tree := tree) (lf := lf) (sv := sv) (cb := cb) hT route cs ds s hl (by omega) (by omega) (by omega) sphi rfl hcb hcs hds
  -- the ordinary chains
  let f1 : Nat → OracleComp HashSpec (Node × Node) := fun c => do
    let y ← htChainM l tree lf c 0 (htW l - 1) (startOf cs lf c)
    pure (y,y)
  let f2 : List Node → Nat → OracleComp HashSpec (Node × Node) := fun es c => do
    let y ← foldChainM l tree lf c es 0 (htW l - 1) (startOf cs lf c)
    pure (y,y)
  have e1 : ∀ c < foldA l, f1 c = TreeT.oneChainM l tree lf cs ds [] c := fun c hc => by
    simp [f1, TreeT.oneChainM, TreeT.runM, hc, ds, htChainM]
  have e2 : ∀ es c, foldA l ≤ c → f2 es c = TreeT.oneChainM l tree lf cs ds es c := fun es c hc => by
    simp [f2, TreeT.oneChainM, TreeT.runM, Nat.not_lt.2 hc, ds, foldChainM]
  have loop1 := TreeT.seqM_run (image := image) (f := f1) (I := TreeT.LeafInv E F l tree lf sv cb s) (n := foldA l) (m := 1480 + 2 * 33 + 19 * (htW l - 1))
    (K := 2080 + 2 * 33 + 21 * (htW l - 1)) (B := htW l - 1)
    (fun i xs t hi I => by rw [e1 i hi]; exact step i xs t (by omega) I [] (fun h => absurd h (by omega)) (Or.inl ⟨hi, rfl, rfl, rfl⟩)) (foldA l) 0 [] t (by omega) I0
  -- the absorbing chains
  have e : htLeafM l tree lf cs false = seqM f1 (foldA l) 0 >>= fun xs => seqM (f2 (xs.map Prod.fst)) 3 (foldA l) >>= fun ys =>
      pure (ys.map Prod.fst, ([] : Active)) := by
    unfold htLeafM
    rw [Sparse.Erases.seq (fun c => erase_dup (Sparse.lowChain l tree lf c) (htW l - 1) (startOf cs lf c))]
    refine bind_congr fun xs => ?_
    simp only [List.map_map, Function.comp_def]
    rw [Sparse.Erases.seq (fun c => erase_dup (Sparse.highChain l tree lf c (xs.map Prod.fst)) (htW l - 1) (startOf cs lf c))]
    simp only [List.map_map, Function.comp_def, Bool.false_eq_true, if_false]
    rfl
  have num : foldA l * (1480 + 2 * 33 + 19 * (htW l - 1)) + (1480 + 2 * 221 + 23 * (htW l - 1) + 2 * (1480 + 2 * 45 + 23 * (htW l - 1))) ≤ 57700 ∧
      foldA l * (2080 + 2 * 33 + 21 * (htW l - 1)) + (2080 + 2 * 221 + 25 * (htW l - 1) + 2 * (2080 + 2 * 45 + 25 * (htW l - 1))) ≤ 73700 ∧
      foldA l * (htW l - 1) + (2 + 1) * (htW l - 1) = htL l * (htW l - 1) := by rcases TreeT.layer_cases hl with rfl | rfl | rfl | rfl <;> decide
  obtain ⟨num1, num2, num3⟩ := num
  rw [e]
  refine TreeT.steps_run (m := foldA l * (1480 + 2 * 33 + 19 * (htW l - 1)) + ((1480 + 2 * 221 + 23 * (htW l - 1) + 2 * (1480 + 2 * 45 + 23 * (htW l - 1))) + 56)) a1 ?_ (by omega)
  refine VfCommonHelpers.SimRun.bind_flat loop1 ?_
  rintro t1 ws c1 ⟨I1, hc1⟩ _
  rw [List.nil_append] at I1
  have hes : (ws.map Prod.fst).take (foldA l) = ws.map Prod.fst := List.take_of_length_le (by rw [List.length_map, I1.len])
  have step2 : ∀ {r a b : Nat} i xs t, i < htL l → TreeT.LeafInv E F l tree lf sv cb s i xs t ∧ foldA l ≤ i ∧ (xs.map Prod.fst).take (foldA l) = ws.map Prod.fst → TreeT.Rt l i r a b →
      SimRun image t (f2 (ws.map Prod.fst) i) (1480 + 2 * r + a * (htW l - 1)) (fun u y c =>
        (TreeT.LeafInv E F l tree lf sv cb s (i + 1) (xs ++ [y]) u ∧ foldA l ≤ i + 1 ∧ ((xs ++ [y]).map Prod.fst).take (foldA l) = ws.map Prod.fst) ∧
        Cost c (2080 + 2 * r + b * (htW l - 1)) (htW l - 1)) := fun i xs t hi ⟨I, h1, h2⟩ hR => by
    rw [e2 _ i h1]
    refine (step i xs t hi I _ (fun _ => h2.symm) hR).conseq le_rfl ?_
    rintro u y c ⟨J, hc⟩ _
    exact ⟨⟨J, by omega, by rw [List.map_append, List.take_append_of_le_length (by rw [List.length_map, I.len]; exact h1), h2]⟩, hc⟩
  have loop2 := TreeT.seqM_run_first (image := image) (f := f2 (ws.map Prod.fst)) (n := htL l)
    (I := fun i xs t => foldA l < i ∧ TreeT.LeafInv E F l tree lf sv cb s i xs t ∧ foldA l ≤ i ∧ (xs.map Prod.fst).take (foldA l) = ws.map Prod.fst)
    (m := 1480 + 2 * 45 + 23 * (htW l - 1)) (K := 2080 + 2 * 45 + 25 * (htW l - 1)) (B := htW l - 1) (m0 := 1480 + 2 * 221 + 23 * (htW l - 1)) (K0 := 2080 + 2 * 221 + 25 * (htW l - 1))
    (fun i xs t hi ⟨h0, I⟩ => (step2 i xs t hi I (Or.inr (Or.inr ⟨h0, rfl, rfl, rfl⟩))).conseq le_rfl (by rintro u y c ⟨J, hc⟩ _; exact ⟨⟨by omega, J⟩, hc⟩)) 2 (foldA l) ws t1 (by omega)
    ((step2 (foldA l) ws t1 (by omega) ⟨I1, le_rfl, hes⟩ (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))).conseq le_rfl (by rintro u y c ⟨J, hc⟩ _; exact ⟨⟨by omega, J⟩, hc⟩))
  have hIn := seq_in (f2 (ws.map Prod.fst)) (fun i => by
    unfold f2
    rw [show htW l - 1 = htW l - 2 + 1 by omega]
    exact PathInv.bind (folded_in l tree lf i _ 0 (htW l - 2) _) fun y hy => hy) 3 (foldA l)
  refine VfCommonHelpers.SimRun.bind_flat (loop2.inv hIn) ?_
  rintro u ys c ⟨⟨⟨-, I, -, -⟩, hc⟩, bound⟩ _
  have hys : (ws ++ ys).drop (foldA l) = ys := by rw [← I1.len, List.drop_left]
  obtain ⟨v, st, q1, q2, q3, q4⟩ := TreeT.leafTail_spec hT s hl (by omega) (by omega) (by omega) sphi hx2 (ws ++ ys) u I
  rw [hys] at q4
  refine (SimRun.of_steps_val (ys.map Prod.fst, ([] : Active)) st).conseq le_rfl ?_
  rintro v' r c2 ⟨rfl, rfl, rfl⟩ _
  refine ⟨⟨q1, q2, q3.mono fun a ha => ?_⟩, q4, bound, rfl, ?_⟩
  · simp only [stk, hF, TreeT.saveR, sv, if_true, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha ⊢
    exact ⟨ha.1, ha.2.1, ha.2.2.1, by omega, ha.2.2.2.1, by have := ha.2.2.2.2; omega⟩
  · exact TreeT.cost_mono (TreeT.cost_add (TreeT.cost_steps _ _) (TreeT.cost_add hc1 (TreeT.cost_add hc (TreeT.cost_steps _ _)))) (by omega) (by omega)

theorem htLeaf_spec {image : Image} {E : TreeEnt} (hT : TreeAt image E) (s : MachineState) (hpc : s.pc = E.ht_leaf)
    (l tree lf : Nat) (cs : List Nat) (cb : Word) (hl : l < 4) (hlf : lf < htN l) (hcb : CBuf cb)
    (hcs : CoefAt s cb cs)
    (hsp : StackOK s 160) (ha0 : s.getReg .x10 = BitVec.ofNat 64 l) (ha1 : s.getReg .x11 = BitVec.ofNat 64 tree)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 lf) (ha3 : s.getReg .x13 = 0#64) (ha4 : s.getReg .x14 = BitVec.ofNat 64 (htL l))
    (ha5 : s.getReg .x15 = BitVec.ofNat 64 (htW l - 1)) (ha6 : s.getReg .x16 = cb) :
    SimRun image s (htLeafM l tree lf cs false) 58000 (fun t r c =>
      Ret s t callerClob [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (0x70000 + 96*lf, 0x70000 + 96*lf + 96), stk s 160] ∧
      TreeT.staged t lf r.1 ∧ (∀ x ∈ r.1, InChain x) ∧ r.2 = [] ∧
      Cost c 74000 (htL l * (htW l - 1))) :=
  htLeaf_layout hT s hpc l tree lf cs cb hl (fun u hp _ => TreeT.directEntry hT.ht_leaf_c3 u hp 3)
    hlf hcb hcs hsp ha0 ha1 ha2 ha3 ha4 ha5 ha6

end ShrincsGolfCandidate.S2769.Machine

end E1TreeLeaf
