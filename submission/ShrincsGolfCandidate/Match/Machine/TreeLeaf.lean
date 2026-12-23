-- Modified 2026-12-18 by Kasimir for the paired HT0 signer.
-- Modified 2026-12-17 (Yukon, PR 998 keygen on PR 1006): key generation replaced by RKursatV's PR 998 version (61aa268a).
-- Source: RKursatV, public shrincs.golf PR 998 (submission 61aa268a): key generator; taken unchanged apart from this line and the two PiHiker header lines below, which PR 998 had dropped.
-- Modified 2026-12-17 (Yukon, keygen v7): one keygen chain loop serves both chain kinds; bit 2 of x8 skips the absorbing words of each turn.
-- Modified 2026-12-17 (Yukon, keygen v6): the two keygen chain headers share one head; bit 2 of the call base x8 picks the plain or the absorbing loop.
-- Modified 2026-12-17 (Yukon, keygen v5): the keygen leaf runs its plain and absorbing pairs in one loop; calls go through x8 and the loops stop at an end pointer in x15.
-- Modified 2026-12-17 (Yukon, keygen v4): keygen chain calls run in three counted loops; x14, x15 and x9 walk the pairs, the passes and the roots.
-- Modified 2026-12-17 (Yukon, keygen v3): keygen chains call two shared headers with jal x4; x21, x24 and x17 carry from chain to chain.
-- Modified 2026-12-17 (Yukon, keygen v1h): keygen chains call two shared loop bodies with jal x4.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- Key generation shares one pair of chain walks, layer 3 only.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
-- Load the twiddle center at offset 24152. Use the shortened NTT section size.
import ShrincsGolfCandidate.Match.Machine.IfaceSign
import ShrincsGolfCandidate.Match.Machine.TreeAllAt
import ShrincsGolfCandidate.Match.SparseProof
import ShrincsGolfCandidate.Match.Machine.TreeLeafFrame
import ShrincsGolfCandidate.Match.Machine.TreeLeafFieldRun
import ShrincsGolfCandidate.Match.Machine.HtVerLeaf
import ShrincsGolfCandidate.Match.Machine.TreeLeafPos
import ShrincsGolfCandidate.Match.Machine.FoldKg7
set_option debug.skipKernelTC true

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

/-- The Horner call in the legacy image evaluates a group of twelve leaves. -/
def legacyStart (cs : List Nat) (lf c : Nat) : Node :=
  BitVec.ofNat 129 (legacyPolyAt (L_MAX * (lf % 12) + c + 1) cs)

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
  let mid ← runM l tree lf c es 0 (htW l - 1 - ds.getD c 0) (TreeT.legacyStart cs lf c)
  let fin ← runM l tree lf c es (htW l - 1 - ds.getD c 0) (ds.getD c 0) mid
  pure (fin, mid)

theorem oneChainM_fst (l tree lf : Nat) (cs ds : List Nat) (es : List Node) (c : Nat) (hd : ds.getD c 0 ≤ htW l - 1) :
    Prod.fst <$> oneChainM l tree lf cs ds es c = runM l tree lf c es 0 (htW l - 1) (TreeT.legacyStart cs lf c) := by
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
      NodeRegs t .x10 .x11 .x12 (TreeT.legacyStart cs lf c) ∧ t.getReg .x13 = packHdr0 0 KIND_F_HT l lf c 0 0 ∧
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
  have V4 : NodeRegs s4 .x10 .x11 .x12 (TreeT.legacyStart cs lf c) :=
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
  have run := chainCall (off := 0x114#64) hT s5 (route s5 p5 ((r5 _ (by decide)).trans (h.keep R4).r8)) l tree lf c 0 (htW l - 1) (TreeT.legacyStart cs lf c) es hR hl hc (by omega) (P4.keep (rs := []) hl (r5 _ (by decide)) (fun a _ => m5 a) (by simp))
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

/-- Full trace written by the old signer for one chain. -/
def legacyTraceM (run : Nat → Nat → Node → OracleComp HashSpec Node) :
    Nat → Nat → Node → OracleComp HashSpec (Node × List Node)
  | 0, _, x => pure (x, [x])
  | n + 1, st, x => do
    let y ← run st 1 x
    let (z, xs) ← legacyTraceM run n (st + 1) y
    pure (z, x :: xs)

/-- Semantics of the legacy three-absorber image. The inactive path computes
only the ends. The current nine-chain scheme has a separate schedule. -/
def legacyLeafM (l tree lf : Nat) (cs : List Nat) (save : Bool) :
    OracleComp HashSpec (List Node × Active) :=
  if save then do
    let ws ← seqM (fun c => legacyTraceM (htChainM l tree lf c) (htW l - 1) 0
      (TreeT.legacyStart cs lf c)) (foldA l) 0
    let ys ← seqM (fun c => legacyTraceM (foldChainM l tree lf c (ws.map Prod.fst))
      (htW l - 1) 0 (TreeT.legacyStart cs lf c)) 3 (foldA l)
    pure (ys.map Prod.fst, (ws ++ ys).map Prod.snd)
  else do
    let ws ← seqM (fun c => do
      let y ← htChainM l tree lf c 0 (htW l - 1) (TreeT.legacyStart cs lf c)
      pure (y,y)) (foldA l) 0
    let ys ← seqM (fun c => do
      let y ← foldChainM l tree lf c (ws.map Prod.fst) 0 (htW l - 1) (TreeT.legacyStart cs lf c)
      pure (y,y)) 3 (foldA l)
    pure (ys.map Prod.fst, [])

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
    SimRun image s (legacyLeafM l tree lf cs false) 58000 (fun t r c =>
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
    let y ← htChainM l tree lf c 0 (htW l - 1) (TreeT.legacyStart cs lf c)
    pure (y,y)
  let f2 : List Node → Nat → OracleComp HashSpec (Node × Node) := fun es c => do
    let y ← foldChainM l tree lf c es 0 (htW l - 1) (TreeT.legacyStart cs lf c)
    pure (y,y)
  have e1 : ∀ c < foldA l, f1 c = TreeT.oneChainM l tree lf cs ds [] c := fun c hc => by
    simp [f1, TreeT.oneChainM, TreeT.runM, hc, ds, htChainM]
  have e2 : ∀ es c, foldA l ≤ c → f2 es c = TreeT.oneChainM l tree lf cs ds es c := fun es c hc => by
    simp [f2, TreeT.oneChainM, TreeT.runM, Nat.not_lt.2 hc, ds, foldChainM]
  have loop1 := TreeT.seqM_run (image := image) (f := f1) (I := TreeT.LeafInv E F l tree lf sv cb s) (n := foldA l) (m := 1480 + 2 * 33 + 19 * (htW l - 1))
    (K := 2080 + 2 * 33 + 21 * (htW l - 1)) (B := htW l - 1)
    (fun i xs t hi I => by rw [e1 i hi]; exact step i xs t (by omega) I [] (fun h => absurd h (by omega)) (Or.inl ⟨hi, rfl, rfl, rfl⟩)) (foldA l) 0 [] t (by omega) I0
  -- the absorbing chains
  have e : legacyLeafM l tree lf cs false = seqM f1 (foldA l) 0 >>= fun xs => seqM (f2 (xs.map Prod.fst)) 3 (foldA l) >>= fun ys =>
      pure (ys.map Prod.fst, ([] : Active)) := rfl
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
    SimRun image s (legacyLeafM l tree lf cs false) 58000 (fun t r c =>
      Ret s t callerClob [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (0x70000 + 96*lf, 0x70000 + 96*lf + 96), stk s 160] ∧
      TreeT.staged t lf r.1 ∧ (∀ x ∈ r.1, InChain x) ∧ r.2 = [] ∧
      Cost c 74000 (htL l * (htW l - 1))) :=
  htLeaf_layout hT s hpc l tree lf cs cb hl (fun u hp _ => TreeT.directEntry hT.ht_leaf_c3 u hp 3)
    hlf hcb hcs hsp ha0 ha1 ha2 ha3 ha4 ha5 ha6

end ShrincsGolfCandidate.S2769.Machine

end E1TreeLeaf

/-! ### Active chains

A zero-step call to run_fold prepares the absorbing pairs without making
a query. Ordinary chains use the same hash body with a zero pair. The
cursor in x1 advances once per state, including both endpoints. -/

namespace ShrincsGolfCandidate.S2769.Machine.TreeT.Trace

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Scheme.Fold
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM)
open ShrincsGolfCandidate.S2769.Fold (foldA foldM FoldOK)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

open ShrincsGolfCandidate.S2795.Machine ShrincsGolfCandidate.S2795.Machine.TreeT
set_option maxHeartbeats 1300000

abbrev W := BitVec.ofNat 64
abbrev pc (j : Nat) := SG_PC_trace + W (4*j)
abbrev block (j n : Nat) := (CODE_SG_trace.drop j).take n

shrincs_block init := symRun {} (block 0 9) (pc 0) 30
shrincs_block high := symRun {} (block 9 5) (pc 9) 30
shrincs_block low := symRun {} (block 14 8) (pc 14) 30
shrincs_block save := symRun {} (block 22 5) (pc 22) 30
shrincs_block sel := symRun {} (block 27 4) (pc 27) 30
shrincs_block index := symRun {} (block 31 6) (pc 31) 30
shrincs_block pre := symRun {} (block 37 7) (pc 37) 30
shrincs_block afterHash := symRun {} (block 45 12) (pc 45) 30
shrincs_block leave := symRun {} (block 57 4) (pc 57) 30

theorem atBlock (j n : Nat) (h : j+n ≤ CODE_SG_trace.length) : CodeAt signImage (pc j) (block j n) :=
  CodeAt.sub codeAt_SG_trace j n h

macro "tr_ev" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [Result.toState_getReg, Result.toState_getMem, Result.toState_pc, RegFile.get,
    E.eval, BinOp.eval, CmpOp.eval, memEval, Addr.eval, Result.obligs, Oblig.all, Oblig.holds, $ts,*])

def PB (s : MachineState) (tree : Nat) (es : List Node) (p : Nat) : Prop :=
  s.getMem (BitVec.ofNat 64 (pairA p)) = BitVec.ofNat 64 ((nodeHiBit (pairOf es p).1 + 2 * nodeHiBit (pairOf es p).2) * 2 ^ 41) ∧
  s.getMem (BitVec.ofNat 64 (pairA p + 16)) = BitVec.ofNat 64 tree ∧
  s.getMem (BitVec.ofNat 64 (pairA p + 40)) = nodeLo0 (pairOf es p).1 ∧ s.getMem (BitVec.ofNat 64 (pairA p + 48)) = nodeLo1 (pairOf es p).1 ∧
  s.getMem (BitVec.ofNat 64 (pairA p + 56)) = nodeLo0 (pairOf es p).2 ∧ s.getMem (BitVec.ofNat 64 (pairA p + 64)) = nodeLo1 (pairOf es p).2

theorem PB.frame {s t : MachineState} {tree : Nat} {es : List Node} {p : Nat} (h : PB s tree es p)
    (hm : ∀ d, d = 0 ∨ d = 16 ∨ d = 40 ∨ d = 48 ∨ d = 56 ∨ d = 64 → t.getMem (BitVec.ofNat 64 (pairA p + d)) = s.getMem (BitVec.ofNat 64 (pairA p + d))) : PB t tree es p := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  exact ⟨(hm 0 (by omega)).trans h0, (hm 16 (by omega)).trans h1, (hm 40 (by omega)).trans h2, (hm 48 (by omega)).trans h3, (hm 56 (by omega)).trans h4, (hm 64 (by omega)).trans h5⟩

private theorem fold_bits (a b c : Nat) (ha : a < 2) (hb : b < 2) (hc : c < 2) :
    (BitVec.ofNat 64 ((b + 2 * c) * 2 ^ 41) ||| (BitVec.ofNat 64 a <<< 40) : Word) = BitVec.ofNat 64 (a + 2 * b + 4 * c) <<< 40 := by
  interval_cases a <;> interval_cases b <;> interval_cases c <;> decide

/-- Header of a step: the stored top bits of the pair, the top bit of the node, and the fixed part. -/
private theorem fold_hdr (K l lf c st : Nat) (x y z : Node) :
    ((BitVec.ofNat 64 ((nodeHiBit y + 2 * nodeHiBit z) * 2 ^ 41) ||| (BitVec.ofNat 64 (nodeHiBit x) <<< 40)) ||| packHdr0 0 K l lf c st 0 : Word) = packHdr0 0 K l lf c st (hiMaskOf [x, y, z]) := by
  have hm : hiMaskOf [x, y, z] = nodeHiBit x + 2 * nodeHiBit y + 4 * nodeHiBit z := by simp [hiMaskOf]; ring
  have hx := nodeHiBit_lt2 x
  have hy := nodeHiBit_lt2 y
  have hz := nodeHiBit_lt2 z
  rw [hm, fold_bits _ _ _ hx hy hz, BitVec.or_comm]
  exact packHdr0_or_hiMask K l lf c st _ (by omega)


def count (l c : Nat) := if c < foldA l then 1 else foldM l
def inputs (l c : Nat) (es : List Node) := if c < foldA l then [] else es
def idx (l c st : Nat) := if c < foldA l then 0 else foldIx l c st
def rate (l c : Nat) := if c < foldA l then 32 else 44

theorem limits {l : Nat} (hl : l < 3) (c st : Nat) :
    idx l c st < count l c ∧ count l c ≤ 10 ∧ 9 ≤ foldM l ∧ foldM l ≤ 10 := by
  have hm : 9 ≤ foldM l ∧ foldM l ≤ 10 := by interval_cases l <;> decide
  unfold idx count foldIx
  split_ifs
  · omega
  · exact ⟨Nat.mod_lt _ (by omega),hm.2,hm⟩

abbrev Bank (s : MachineState) (l tree c : Nat) (es : List Node) :=
  ∀ p < count l c, PB s tree (inputs l c es) p

structure Core (s : MachineState) (l tree lf c st n : Nat) (x : Node) (es : List Node) : Prop where
  h5 : s.getReg .x5 = 0#64
  h7 : s.getReg .x7 = 1#64 <<< 33
  h11 : s.getReg .x11 = 64#64
  h12 : s.getReg .x12 = ADDR_HOUT
  h13 : s.getReg .x13 = packHdr0 0 KIND_F_HT l lf c st 0
  h14 : s.getReg .x14 = 135#64
  h15 : s.getReg .x15 = W (3 * (c - foldA l))
  h16 : s.getReg .x16 = W n
  h17 : s.getReg .x17 = if c < foldA l then 0#64 else W (foldM l)
  node : NodeRegs s .x28 .x29 .x30 x
  blk : Bank s l tree c es

abbrev tmp : List Reg := [.x1,.x6,.x10,.x31]
abbrev scratch : List (Nat × Nat) := [(0x1000,0x1060),(0x3600,0x38d0)]
variable {s t : MachineState} {l tree lf c st n d : Nat} {x : Node} {es : List Node}

theorem Core.frame (h : Core s l tree lf c st n x es) (r : RegsPreserved tmp s t)
    (m : ∀ a : Word, 0x3600 ≤ a.toNat → a.toNat < 0x38d0 → t.getMem a = s.getMem a)
    (hl : l < 3) : Core t l tree lf c st n x es := by
  refine ⟨(r _ (by decide)).trans h.h5,(r _ (by decide)).trans h.h7,(r _ (by decide)).trans h.h11,
    (r _ (by decide)).trans h.h12,(r _ (by decide)).trans h.h13,(r _ (by decide)).trans h.h14,
    (r _ (by decide)).trans h.h15,(r _ (by decide)).trans h.h16,(r _ (by decide)).trans h.h17,
    ⟨(r _ (by decide)).trans h.node.1,(r _ (by decide)).trans h.node.2.1,(r _ (by decide)).trans h.node.2.2⟩,
    fun p hp => (h.blk p hp).frame fun z hz => m _ ?_ ?_⟩ <;>
      (have := (limits hl c st).2.1; have hz1 : z ≤ 64 := (by omega); simp only [pairA, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; omega)

theorem finishHash (a : BitVec 256) (hn : st+n+1 < 128) (hp : s.pc = pc 45)
    (h : Core s l tree lf c st (n+1) x es)
    (hw0 : s.getMem ADDR_HOUT = a.extractLsb' 0 64)
    (hw1 : s.getMem (ADDR_HOUT + 8#64) = a.extractLsb' 64 64)
    (hw2 : s.getMem (ADDR_HOUT + 16#64) = a.extractLsb' 128 64) :
    ∃ t, Steps signImage s 12 15 t ∧ t.pc = pc 22 ∧ Core t l tree lf c (st+1) n (chainNodeOf a) es ∧
      RegsPreserved leafClob s t ∧ ∀ z, t.getMem z = s.getMem z := by
  have run := symRun_sound afterHash (atBlock 45 12 (by decide)) s hp (by
    tr_ev [afterHash.res,h.h12,ADDR_HOUT]; decide)
  have r : RegsPreserved [.x6,.x13,.x16,.x28,.x29,.x30] s (afterHash.res.toState s) := SymState.regsPreserved rfl _ _
  have m : ∀ z, (afterHash.res.toState s).getMem z = s.getMem z := SymState.memEq_of_nil rfl _ _
  refine ⟨_,run,rfl,⟨(r _ (by decide)).trans h.h5,(r _ (by decide)).trans h.h7,
    (r _ (by decide)).trans h.h11,(r _ (by decide)).trans h.h12,?_,(r _ (by decide)).trans h.h14,
    (r _ (by decide)).trans h.h15,?_,(r _ (by decide)).trans h.h17,⟨?_,?_,?_⟩,
    fun p hp => (h.blk p hp).frame fun z _ => m _⟩,r.mono (by decide),m⟩
  all_goals tr_ev [afterHash.res,h.h12,h.h13,h.h14,h.h16,h.h7,hw0,hw1,hw2]
  · exact packHdr0_add_step _ _ _ _ _ (by omega)
  · exact bv_add_neg_one (by omega)
  · exact (chainNodeOf_parts a).1.symm
  · exact (chainNodeOf_parts a).2.1.symm
  · exact (chainNodeOf_parts a).2.2.symm

def query (l tree lf c st : Nat) (x : Node) (es : List Node) :=
  wireFold l tree lf c st x (pairOf (inputs l c es) (idx l c st))

theorem hashStep (hl : l < 3) (hn : st+n+1 < 128) (hp0 : s.pc = pc 37)
    (h : Core s l tree lf c st (n+1) x es)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 (pairA (idx l c st) + 8)) :
    SimRun signImage s (hQuery (query l tree lf c st x es)) 20 fun t ans k =>
      Core t l tree lf c (st+1) n (chainNodeOf ans) es ∧ t.pc = pc 22 ∧
      RegsPreserved leafClob s t ∧ MemEqOutside scratch s t ∧ Cost k 22 1 := by
  obtain ⟨hp8,hm,-⟩ := limits hl c st
  have hB := h.blk _ hp8
  unfold query
  generalize hP : pairOf (inputs l c es) (idx l c st) = P
  have hp : idx l c st < 10 := by omega
  have hst1 := symRun_sound pre (atBlock 37 7 (by decide)) s hp0 (by
    tr_ev [pre.res,h10,pairA]
    generalize idx l c st = p at hp
    clear * - hp
    interval_cases p <;> decide)
  set u := pre.res.toState s with hu
  have hupc : u.pc = pc 44 := rfl
  have hur : RegsPreserved [.x6, .x31] s u := SymState.regsPreserved rfl s _
  -- what the block writes
  have hne : ∀ a : Nat, a < 2 ^ 64 → a ≠ pairA (idx l c st) + 8 → a ≠ pairA (idx l c st) + 24 → a ≠ pairA (idx l c st) + 32 → u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := by
    intro a ha e1 e2 e3
    rw [hu, Result.toState_getMem]
    refine memEval_eq_of_ne s _ _ fun kv hkv => ?_
    simp only [pre.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;>
      (intro heq; have := congrArg BitVec.toNat heq
       simp only [Addr.eval, E.eval, h10, BitVec.toNat_add, BitVec.toNat_ofNat, pairA] at this e1 e2 e3; omega)
  have hmo : MemEqOutside scratch s u := fun a ha => by
    have h1 := ha (0x3600, 0x38d0) (by simp)
    have := hne a.toNat a.isLt (by simp only [pairA]; omega) (by simp only [pairA]; omega) (by simp only [pairA]; omega)
    simpa using this
  have hf : fetch signImage u = some (.base .ECALL) := by rw [CodeAt.fetch_at codeAt_SG_trace 44 0x00000073#32 rfl u hupc, decode_ecall]
  have u10 : u.getReg .x10 = BitVec.ofNat 64 (pairA (idx l c st) + 8) := by rw [hur .x10 (by decide), h10]
  have u11 : u.getReg .x11 = 64#64 := by rw [hur .x11 (by decide), h.h11]
  have u12 : u.getReg .x12 = ADDR_HOUT := by rw [hur .x12 (by decide), h.h12]
  have eN : (BitVec.ofNat 64 (pairA (idx l c st) + 8)).toNat = pairA (idx l c st) + 8 := bv_ofNat_toNat_of_lt (by simp only [pairA]; omega)
  have hv : hashArgumentsValid u = true :=
    hashArgumentsValid_of u _ ADDR_HOUT 1 u10 u11 u12 le_rfl (by rw [eN]; simp only [pairA]; omega) (by rw [eN]; simp only [pairA, MEMORY_BYTES]; omega) (by decide) (by decide)
  have hq : hashInput u = wireFold l tree lf c st x P := by
    unfold wireFold wireCircuit
    apply hashInput_eq_mkQuery u _ 1 le_rfl _ u10 u11 (by rw [eN]; simp only [pairA]; omega) (by rw [eN]; simp only [pairA]; omega)
    have hk : ∀ a, a < 2 ^ 63 → a ≠ pairA (idx l c st) + 8 → a ≠ pairA (idx l c st) + 24 → a ≠ pairA (idx l c st) + 32 → u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a ha => hne a (by omega)
    obtain ⟨b0, b1, b2, b3, b4, b5⟩ := hB
    rw [hP] at b0 b2 b3 b4 b5
    intro j hj
    rw [← BitVec.ofNat_add]
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [if_pos rfl, ← fold_hdr]
      rw [← b0, ← h.node.2.2, ← h.h13]
      have e8 : s.getReg .x10 + 18446744073709551608#64 = BitVec.ofNat 64 (pairA (idx l c st)) := by
        rw [h10]; generalize idx l c st = p at hp; clear * - hp; interval_cases p <;> decide
      simp only [hu, Result.toState_getMem, pre.res, memEval, Addr.eval, E.eval, BinOp.eval, e8, h10]
      simp only [pairA]
      generalize idx l c st = p at hp
      clear * - hp
      interval_cases p <;> simp
    · exact (hk (pairA (idx l c st) + 16) (by simp only [pairA]; omega) (by omega) (by omega) (by omega)).trans b1
    · simp only [hu, Result.toState_getMem, pre.res, memEval, Addr.eval, E.eval, BinOp.eval, h10, h.node.1, h.node.2.1]
      simp only [pairA]
      generalize idx l c st = p at hp
      clear * - hp
      interval_cases p <;> simp [nodesPayloadWord]
    · simp only [hu, Result.toState_getMem, pre.res, memEval, Addr.eval, E.eval, BinOp.eval, h10, h.node.1, h.node.2.1]
      simp only [pairA]
      generalize idx l c st = p at hp
      clear * - hp
      interval_cases p <;> simp [nodesPayloadWord]
    · exact (hk (pairA (idx l c st) + 40) (by simp only [pairA]; omega) (by omega) (by omega) (by omega)).trans b2
    · exact (hk (pairA (idx l c st) + 48) (by simp only [pairA]; omega) (by omega) (by omega) (by omega)).trans b3
    · exact (hk (pairA (idx l c st) + 56) (by simp only [pairA]; omega) (by omega) (by omega) (by omega)).trans b4
    · exact (hk (pairA (idx l c st) + 64) (by simp only [pairA]; omega) (by omega) (by omega) (by omega)).trans b5
  have hhash := SimRun.of_hash hf (by rw [hur .x5 (by decide), h.h5]) hv hq
  refine ((SimRun.steps_then hst1 hhash).then_steps_var (M := 12) ?_).conseq (by decide) fun t a k hp _ => hp
  rintro _ ans k ⟨k', ⟨rfl, rfl⟩, _, rfl⟩ _
  have hw := writeHash_getMem_words u ans
  rw [u12] at hw
  have hwo : ∀ a : Word, a.toNat < 0x1040 ∨ 0x1060 ≤ a.toNat → (writeHash u ans).getMem a = u.getMem a := fun a ha => by
    apply writeHash_getMem_ne u ans a <;> (rw [u12]; rintro rfl; revert ha; decide)

  have H : Core (writeHash u ans) l tree lf c st (n+1) x es := by
    refine ⟨by rw [writeHash_getReg,hur _ (by decide),h.h5],by rw [writeHash_getReg,hur _ (by decide),h.h7],
      by rw [writeHash_getReg,u11],by rw [writeHash_getReg,u12],by rw [writeHash_getReg,hur _ (by decide),h.h13],
      by rw [writeHash_getReg,hur _ (by decide),h.h14],by rw [writeHash_getReg,hur _ (by decide),h.h15],
      by rw [writeHash_getReg,hur _ (by decide),h.h16],by rw [writeHash_getReg,hur _ (by decide),h.h17],
      ⟨by rw [writeHash_getReg,hur _ (by decide),h.node.1],by rw [writeHash_getReg,hur _ (by decide),h.node.2.1],
       by rw [writeHash_getReg,hur _ (by decide),h.node.2.2]⟩,?_⟩
    exact (fun q hq => (h.blk q hq).frame fun d hd => by
      have e : (BitVec.ofNat 64 (pairA q + d)).toNat = pairA q + d := bv_ofNat_toNat_of_lt (by simp only [pairA]; omega)
      rw [hwo _ (by rw [e]; simp only [pairA]; omega)]
      exact hne _ (by simp only [pairA]; omega) (by simp only [pairA]; omega) (by simp only [pairA]; omega) (by simp only [pairA]; omega))

  obtain ⟨t,hst2,hpt,hL,hrt,hmt⟩ := finishHash ans hn (by rw [writeHash_pc,hupc]; rfl) H hw.1 hw.2.1 hw.2.2.1
  refine ⟨12,15,t,by decide,hst2,hL,hpt,?_,fun a ha => ?_,?_⟩
  · exact hur.trans ((writeHash_regsPreserved leafClob u ans).trans hrt (fun _ h => h) (fun _ h => h)) (by decide) (fun _ h => h)
  · have h1 := ha (0x1000, 0x1060) (by simp)
    rw [hmt, hwo a (by omega), hmo a ha]
  · simp only [Cost, ExecCost.add, wireFold, wireCircuit, mkQuery_blocks, pre.res]; omega

theorem select (hl : l < 3) (hc : c < htL l) (hn : st+(n+1) = htW l - 1)
    (hp : s.pc = pc 27) (h : Core s l tree lf c st (n+1) x es) :
    ∃ t k cy, k ≤ cy ∧ cy+27 ≤ rate l c ∧ Steps signImage s k cy t ∧ t.pc = pc 37 ∧
      t.getReg .x10 = W (pairA (idx l c st) + 8) ∧ RegsPreserved [.x6,.x10,.x31] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨_,_,hm,hu⟩ := limits hl c st
  obtain ⟨_,_,_,hw,ha,-⟩ := htL_bd (show l < 4 by omega)
  have run := symRun_sound sel (atBlock 27 4 (by decide)) s hp (by simp [sel.res,Result.obligs,Oblig.all])
  let u := sel.res.toState s
  have r : RegsPreserved [.x6,.x10,.x31] s u := SymState.regsPreserved rfl _ _
  have m : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl _ _
  by_cases h0 : c < foldA l
  · refine ⟨u,4,4,le_rfl,by simp [rate,h0],run,?_,?_,r,m⟩
    · simp only [u]; tr_ev [sel.res,h.h17,h0,if_true]; rfl
    · rw [idx,if_pos h0]; rfl
  have ne : W (foldM l) ≠ 0#64 := by
    intro e
    have := congrArg BitVec.toNat e
    simp [W,BitVec.toNat_ofNat] at this
    omega
  have pu : u.pc = pc 31 := by
    simp only [u]; tr_ev [sel.res,h.h17,if_neg h0,beq_iff_eq,ne,if_false]; rfl
  have q := symRun_sound index (atBlock 31 6 (by decide)) u pu (by simp [index.res,Result.obligs,Oblig.all])
  have rr : RegsPreserved [.x6,.x10,.x31] u (index.res.toState u) := SymState.regsPreserved rfl _ _
  have mm : ∀ a, (index.res.toState u).getMem a = u.getMem a := SymState.memEq_of_nil rfl _ _
  refine ⟨_,10,16,by decide,by simp [rate,h0],run.trans q,rfl,?_,r.trans rr (fun _ z => z) (fun _ z => z),fun a => (mm a).trans (m a)⟩
  have u31 : u.getReg .x31 = 13832#64 := rfl
  tr_ev [index.res,u31,r .x15 (by decide),r .x16 (by decide),r .x17 (by decide),h.h15,h.h16,h.h17,if_neg h0,W]
  rw [← BitVec.ofNat_add,← Nat.add_assoc,bv_add_neg_one (by omega),VfCommonHelpers.rv64_remu_ofNat _ _ (by omega) (by omega) (by omega)]
  rw [idx,if_neg h0,foldIx,show htW l - 2 - st = n by omega]
  generalize he : (3 * (c - foldA l) + n) % foldM l = z
  have hz : z < 10 := by rw [← he]; exact (Nat.mod_lt _ (by omega)).trans_le hu
  clear * - hz
  interval_cases z <;> decide

theorem store (hl : l < 3) (hn : n < 128) (hp : s.pc = pc 22) (h : Core s l tree lf c st n x es)
    (ptr : s.getReg .x1 = W d) (lo : 0x620000 ≤ d) (hi : d + 32 ≤ 0x640000) (al : d % 8 = 0) :
    ∃ t, Steps signImage s 5 5 t ∧ t.pc = (if n = 0 then pc 57 else pc 27) ∧
      Core t l tree lf c st n x es ∧ t.getReg .x1 = W (d+32) ∧ RegsPreserved callerClob s t ∧
      MemEqOutside [(d,d+32)] s t ∧ NodeAt t (W d) x := by
  have run := symRun_sound save (atBlock 22 5 (by decide)) s hp (by tr_ev [save.res,ptr,W]; oblw)
  let t := save.res.toState s
  have r : RegsPreserved [.x1] s t := SymState.regsPreserved rfl _ _
  have m : MemEqOutside [(d,d+32)] s t := by
    apply SymState.memEqOutside s _
    intro kv hk a ha
    simp only [save.res,List.mem_cons,List.not_mem_nil,or_false] at hk
    have e := ha _ List.mem_cons_self
    rcases hk with rfl|rfl|rfl <;> simp only [Addr.eval,E.eval,ptr,W] <;> rintro rfl <;> natw at e <;> omega
  refine ⟨t,run,?_,h.frame (r.mono (by decide)) (fun a h1 h2 => m a (by simp; omega)) hl,?_,r.mono (by decide),m,?_,?_,?_⟩
  · simp only [t]; tr_ev [save.res,h.h16,beq_iff_eq]
    by_cases h0 : n = 0
    · subst n; rfl
    · have ne : W n ≠ 0#64 := by
        intro e
        have := congrArg BitVec.toNat e
        simp [W,BitVec.toNat_ofNat] at this
        omega
      rw [if_neg h0,if_neg ne]; rfl
  · simp only [t]; tr_ev [save.res,ptr,W,BitVec.ofNat_add]
  all_goals simp only [t]; tr_ev [save.res,ptr,h.node.1,h.node.2.1,h.node.2.2,W]; memw

theorem exitLoop (hp : s.pc = pc 57) (h : NodeRegs s .x28 .x29 .x30 x) :
    ∃ t, Steps signImage s 4 4 t ∧ t.pc = entSG.ht_leaf + 0x118#64 ∧ NodeRegs t .x10 .x11 .x12 x ∧
      RegsPreserved callerClob s t ∧ ∀ a, t.getMem a = s.getMem a :=
  ⟨_,symRun_sound leave (atBlock 57 4 (by decide)) s hp (by simp [leave.res,Result.obligs,Oblig.all]),
    rfl,h,SymState.regsPreserved rfl _ _,SymState.memEq_of_nil rfl _ _⟩

theorem queryLow (l tree lf c st : Nat) (x : Node) (es : List Node) (hc : c < foldA l) :
    query l tree lf c st x es = wireF l tree lf c st x := by
  rw [query,inputs,idx,if_pos hc,if_pos hc]
  unfold wireFold wireF wireCircuit
  congr 1
  funext j
  have e : hiMaskOf [x,(pairOf [] 0).1,(pairOf [] 0).2] = hiMaskOf [x] := by
    change hiMaskOf [x,0,0] = _
    simp [hiMaskOf,show nodeHiBit 0#129 = 0 from rfl]
  rw [e]
  split_ifs
  all_goals try rfl
  by_cases hj : j < 8
  · interval_cases j <;> rfl
  simp [nodesPayloadWord,List.getElem?_eq_none (show [x].length ≤ (j - 2) / 2 by simp; omega),
    List.getElem?_eq_none (show [x,(pairOf [] 0).1,(pairOf [] 0).2].length ≤ (j - 2) / 2 by simp; omega)]

theorem single (l tree lf c st : Nat) (x : Node) (es : List Node) :
    runM l tree lf c es st 1 x = hQuery (query l tree lf c st x es) >>= fun a => pure (chainNodeOf a) := by
  rw [runM]
  split_ifs with h
  · rw [queryLow _ _ _ _ _ _ _ h, htChainM]; rfl
  · rw [query,inputs,idx,if_neg h,if_neg h,foldChainM]; rfl

abbrev area (d n : Nat) := [(0x1000,0x1060),(0x3600,0x38d0),(d,d+32*(n+1))]

structure SavedRow (s : MachineState) (d n : Nat) (xs : List Node) : Prop where
  len : xs.length = n+1
  mem : ∀ j ≤ n, NodeAt s (W (d+32*j)) (xs.getD j 0)

theorem one (hl : l < 3) (hc : c < htL l) (hn : st+(n+1) = htW l - 1)
    (hp : s.pc = pc 22) (h : Core s l tree lf c st (n+1) x es) (ptr : s.getReg .x1 = W d)
    (lo : 0x620000 ≤ d) (hi : d + 32 ≤ 0x640000) (al : d % 8 = 0) :
    SimRun signImage s (hQuery (query l tree lf c st x es)) (rate l c) fun t a k =>
      t.pc = pc 22 ∧ Core t l tree lf c (st+1) n (chainNodeOf a) es ∧ t.getReg .x1 = W (d+32) ∧
      RegsPreserved callerClob s t ∧ MemEqOutside (area d 0) s t ∧ NodeAt t (W d) x ∧ Cost k (rate l c) 1 := by
  have hw := (htL_bd (show l < 4 by omega)).2.2.2.1
  obtain ⟨u,a,p,r,ptr',ru,mu,nd⟩ := store hl (by omega) hp h ptr lo hi al
  rw [if_neg (by omega)] at p
  obtain ⟨v,j,cy,hj,hcy,b,q,g,rv,mv⟩ := select hl hc hn p r
  have V := r.frame (rv.mono (by decide)) (fun z _ _ => mv z) hl
  refine steps_run (m := 20) (a.trans b) ?_ (by omega)
  refine (hashStep hl (by omega) q V g).conseq le_rfl ?_
  rintro t y k ⟨H,pc',rt,mt,kt⟩ _
  refine ⟨pc',H,(rt _ (by decide)).trans ((rv _ (by decide)).trans ptr'),
    (ru.trans rv (fun _ z => z) (by decide)).trans rt (fun _ z => z) (by decide),fun z hz => ?_,?_,
    cost_mono (cost_add (cost_steps _ _) kt) (by omega) (by omega)⟩
  · simp [area] at hz
    rw [mt z (by simp [scratch]; omega),mv,mu z (by simp; omega)]
  · have m : MemEqOutside scratch u t := fun z hz => (mt z hz).trans (mv z)
    exact nd.of_memEqOutside m (by simp [scratch,W]; omega)
      (by simp [scratch,W]; omega) (by simp [scratch,W]; omega)

theorem node_in (a : BitVec 256) : InChain (chainNodeOf a) := by
  have := (a.extractLsb' 0 121).isLt
  unfold InChain CHAIN_RADIX chainNodeOf HI_A
  rw [BitVec.toNat_ofNat]
  omega

theorem loop (hl : l < 3) (hc : c < htL l) :
    ∀ n st d x s, st+n = htW l - 1 → s.pc = pc 22 → Core s l tree lf c st n x es →
    s.getReg .x1 = W d → 0x620000 ≤ d → d + 32*(n+1) ≤ 0x640000 → d % 8 = 0 →
    SimRun signImage s (legacyTraceM (runM l tree lf c es) n st x) (rate l c * n + 9) fun t y k =>
      t.pc = entSG.ht_leaf + 0x118#64 ∧ NodeRegs t .x10 .x11 .x12 y.1 ∧
      RegsPreserved callerClob s t ∧ MemEqOutside (area d n) s t ∧ SavedRow t d n y.2 ∧
      Bank t l tree c es ∧ (0 < n ∨ InChain x → InChain y.1) ∧ Cost k (rate l c * n + 9) n := by
  intro n
  induction n with
  | zero =>
    intro st d x s _ hp h ptr lo hi al
    obtain ⟨u,a,p,r,_,ru,mu,nd⟩ := store hl (by decide) hp h ptr lo hi al
    obtain ⟨t,b,pt,nt,rt,mt⟩ := exitLoop (show u.pc = pc 57 from p) r.node
    rw [legacyTraceM]
    refine (SimRun.of_steps_val (x,[x]) (a.trans b)).conseq (by simp) ?_
    rintro v y k ⟨rfl,rfl,rfl⟩ _
    refine ⟨pt,nt,ru.trans rt (fun _ z => z) (fun _ z => z),fun z hz => ?_,⟨rfl,fun j hj => ?_⟩,
      fun p hp => (r.blk p hp).frame fun _ _ => mt _,fun h => h.resolve_left (by omega),by simp [Cost]⟩
    · simp [area] at hz
      rw [mt,mu z (by simp; omega)]
    · obtain rfl : j = 0 := by omega
      exact nd.of_memEqOutside (ranges := []) (fun z _ => mt z) (by simp) (by simp) (by simp)
  | succ n ih =>
    intro st d x s hn hp h ptr lo hi al
    rw [legacyTraceM,single,bind_assoc]
    simp only [pure_bind, if_true]
    rw [Nat.mul_succ, Nat.add_right_comm, Nat.add_comm _ (rate l c)]
    refine VfCommonHelpers.SimRun.bind_flat (one hl hc hn hp h ptr lo (by omega) al) ?_
    rintro u a k ⟨pu,H,pt,ru,mu,nd,ku⟩ _
    have rest := ih (st+1) (d+32) (chainNodeOf a) u (by omega) pu H pt (by omega) (by omega) (by omega)
    have mapped := rest.map fun y => (y.1,x::y.2)
    rw [map_eq_bind_pure_comp] at mapped
    refine mapped.conseq le_rfl ?_
    rintro t _ k' ⟨y,⟨p,nd',rt,mt,row,bank,inc,kt⟩,rfl⟩ _
    refine ⟨p,nd',ru.trans rt (fun _ z => z) (fun _ z => z),fun z hz => ?_,⟨by simp [row.len],fun j hj => ?_⟩,
      bank,fun _ => inc (Or.inr (node_in a)),cost_mono (cost_add ku kt) (by omega) (by omega)⟩
    · simp [area] at hz
      rw [mt z (by simp [area]; omega),mu z (by simp [area]; omega)]
    · cases j with
      | zero =>
        exact nd.of_memEqOutside mt (by simp [area,W]; omega)
          (by simp [area,W]; omega) (by simp [area,W]; omega)
      | succ j =>
        rw [show d+32*(j+1) = d+32+32*j by omega]
        exact row.mem j (by omega)

abbrev row (l c : Nat) := activeBase l + 32*(c * htW l)
abbrev sv (l : Nat) := slotA (1 + htChainOff l)
abbrev rowRange (l c : Nat) := (row l c, row l c + 32*htW l)
theorem bounds (hl : l < 3) (hc : c < htL l) :
    0x620000 ≤ activeBase l ∧ activeBase (l+1) ≤ 0x640000 ∧
    activeBase l ≤ row l c ∧ row l c + 32*htW l ≤ activeBase (l+1) ∧
    row l c % 8 = 0 ∧ sv l ≠ 0 ∧ sv l < 2^64 := by
  interval_cases l <;> norm_num [row,activeBase,activeOff,htL,htW,sv,slotA,htChainOff] at * <;> omega

abbrev part (j n : Nat) := (CODE_SG_ht_leaf.drop j).take n
abbrev atLeaf (j : Nat) := SG_PC_ht_leaf + W (4*j)
shrincs_block args := symRun {} (part 40 5) (atLeaf 40) 30
shrincs_block resume := symRun {} (part 46 19) (atLeaf 46) 30
theorem zeroCall : CallAt signImage (entSG.ht_leaf + 0xb4#64) entSG.run_fold :=
  ⟨0x021010ef#32, _, codeAt_SG_ht_leaf.piece 45 1 (by decide +kernel),rfl,by decide⟩

variable {F : Nat} {cb : Word}
theorem pass (hp : s.pc = entSG.ht_leaf + 0xa0#64)
    (h : LeafRegs s F l tree lf (sv l) cb c) (h8 : F%8 = 0) (hi : F+128 ≤ 2^24) :
    ∃ t, Steps signImage s 5 5 t ∧ t.pc = entSG.ht_leaf + 0xb4#64 ∧
      RegsPreserved [.x14,.x15,.x16,.x17] s t ∧ MemEqOutside [(F+104,F+128)] s t ∧
      t.getReg .x14 = W tree ∧ t.getReg .x15 = 0#64 ∧ t.getReg .x16 = 0#64 ∧ t.getReg .x17 = 0#64 ∧
      t.getMem (W (F+104)) = s.getReg .x13 := by
  have cod : CodeAt signImage (atLeaf 40) (part 40 5) := CodeAt.sub codeAt_SG_ht_leaf 40 5 (by decide)
  refine ⟨_,symRun_sound args cod s hp ?_,rfl,SymState.regsPreserved rfl _ _,?_,h.r9,rfl,rfl,rfl,?_⟩
  · tr_ev [args.res,h.r2]; oblw
  · apply SymState.memEqOutside s _
    intro kv hk a ha
    simp only [args.res,List.mem_singleton] at hk
    have e := ha _ List.mem_cons_self
    rcases hk with rfl
    simp only [Addr.eval,E.eval,h.r2]
    rintro rfl; natw at e; omega
  · tr_ev [args.res,h.r2,W,BitVec.ofNat_add]; memw

structure Entry (s : MachineState) (l tree lf c : Nat) (x : Node) (es : List Node) : Prop where
  ptr : s.getReg .x1 = W (row l c)
  treeReg : s.getReg .x9 = W tree
  hdr : s.getReg .x13 = packHdr0 0 KIND_F_HT l lf c 0 0
  len : s.getReg .x20 = W (htL l)
  width : s.getReg .x21 = W (htW l - 1)
  chain : s.getReg .x27 = W c
  ptr0 : s.getReg .x31 = 13832#64
  node : NodeRegs s .x28 .x29 .x30 x
  pairs : foldA l ≤ c → PairBlk s l tree es

theorem address (hl : l < 3) (hc : c < htL l) :
    (((W l * 1040#64 + (W l &&& 1#64) * 94#64 + W c * (W (htW l - 1) + 1#64)) <<< 5) + 0x620000#64) =
      W (row l c) := by
  interval_cases l <;> norm_num [htL] at hc <;> interval_cases c <;> decide

theorem resumeRun (hl : l < 3) (hc : c < htL l) (hp : s.pc = entSG.ht_leaf + 0xb4#64 + 4#64)
    (h : LeafRegs s F l tree lf (sv l) cb c) (h8 : F%8 = 0) (hi : F+128 ≤ 2^24)
    (hdr : s.getMem (W (F+104)) = packHdr0 0 KIND_F_HT l lf c 0 0)
    (node : NodeRegs s .x10 .x11 .x12 x) (pair : foldA l ≤ c → PairBlk s l tree es) :
    ∃ t, Steps signImage s 19 28 t ∧ t.pc = pc 0 ∧ RegsPreserved callerClob s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧ Entry t l tree lf c x es := by
  have cod : CodeAt signImage (atLeaf 46) (part 46 19) := CodeAt.sub codeAt_SG_ht_leaf 46 19 (by decide)
  refine ⟨_,symRun_sound resume cod s hp ?_,rfl,SymState.regsPreserved rfl _ _,SymState.memEq_of_nil rfl _ _,
    ?_,h.r9,?_,h.r20,h.r21,h.r27,rfl,node,pair⟩
  · tr_ev [resume.res,h.r2]; oblw
  · tr_ev [resume.res,h.r8,h.r27,h.r21]
    exact address hl hc
  · tr_ev [resume.res,h.r2,← BitVec.ofNat_add]
    exact hdr

theorem initRun (hl : l < 3) (hc : c < htL l) (hp : s.pc = pc 0) (h : Entry s l tree lf c x es) :
    ∃ t k, k ≤ 17 ∧ Steps signImage s k k t ∧ t.pc = pc 22 ∧ RegsPreserved leafClob s t ∧
      MemEqOutside scratch s t ∧ Core t l tree lf c 0 (htW l - 1) x es := by
  have hL := htL_bd (show l < 4 by omega)
  have st1 := symRun_sound init (atBlock 0 9 (by decide)) s hp (by simp [init.res,Result.obligs,Oblig.all])
  let u := init.res.toState s
  have r : RegsPreserved leafClob s u := SymState.regsPreserved rfl _ _
  have m : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl _ _
  have a : u.getReg .x6 = W (foldA l) := by
    simp only [u]; tr_ev [init.res,h.len]
    clear * - hl
    interval_cases l <;> decide
  have p : u.pc = if c < foldA l then pc 14 else pc 9 := by
    have eq : (W c).ult (W (foldA l)) = decide (c < foldA l) := by
      rw [VfCommonHelpers.bv_ult_eq,W,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
    have a' : W (htL l) + 18446744073709551613#64 = W (foldA l) := by clear * - hl; interval_cases l <;> decide
    simp only [u]; tr_ev [init.res,h.len,h.chain,a',eq]
    by_cases h0 : c < foldA l <;> simp only [h0,decide_true,decide_false,if_true,if_false,Bool.false_eq_true] <;> rfl
  by_cases h0 : c < foldA l
  · rw [if_pos h0] at p
    have st2 := symRun_sound low (atBlock 14 8 (by decide)) u p (by
      have e : u.getReg .x31 = 13832#64 := h.ptr0
      tr_ev [low.res,e]; decide)
    have rr : RegsPreserved leafClob u (low.res.toState u) := SymState.regsPreserved rfl _ _
    have e : u.getReg .x31 = 13832#64 := h.ptr0
    refine ⟨_,17,le_rfl,st1.trans st2,rfl,r.trans rr (fun _ z => z) (fun _ z => z),?_,
      rfl,rfl,rfl,rfl,h.hdr,rfl,?_,h.width,by rw [if_pos h0]; rfl,h.node,?_⟩
    · have M : MemEqOutside scratch u (low.res.toState u) := by
        apply SymState.memEqOutside u _
        intro kv hk z hz
        have en := hz (0x3600,0x38d0) (by simp [scratch])
        simp only [low.res,List.mem_cons,List.not_mem_nil,or_false] at hk
        rcases hk with rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [Addr.eval,E.eval,e] <;> rintro rfl <;> revert en <;> decide
      exact fun z hz => (M z hz).trans (m z)
    · rw [Nat.sub_eq_zero_of_le h0.le]; rfl
    · intro j hj
      rw [count,if_pos h0] at hj
      obtain rfl : j = 0 := by omega
      rw [inputs,if_pos h0]
      have e9 : u.getReg .x9 = W tree := h.treeReg
      unfold PB
      tr_ev [low.res,e,e9]
      exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  · rw [if_neg h0] at p
    have st2 := symRun_sound high (atBlock 9 5 (by decide)) u p (by simp [high.res,Result.obligs,Oblig.all])
    have rr : RegsPreserved leafClob u (high.res.toState u) := SymState.regsPreserved rfl _ _
    have mm : ∀ a, (high.res.toState u).getMem a = u.getMem a := SymState.memEq_of_nil rfl _ _
    refine ⟨_,14,by decide,st1.trans st2,rfl,r.trans rr (fun _ z => z) (fun _ z => z),
      fun z _ => (mm z).trans (m z),rfl,rfl,rfl,rfl,h.hdr,rfl,?_,h.width,?_,h.node,?_⟩
    · have e27 : u.getReg .x27 = W c := h.chain
      tr_ev [high.res,e27,a,W]
      rw [bv_ofNat_sub (by omega) (by omega)]
      have hz : c - foldA l < 3 := by omega
      generalize c - foldA l = z at hz ⊢
      clear * - hz
      interval_cases z <;> decide
    · have e20 : u.getReg .x20 = W (htL l) := h.len
      tr_ev [high.res,e20,if_neg h0]
      clear * - hl
      interval_cases l <;> decide
    · intro j hj
      rw [count,if_neg h0] at hj
      rw [inputs,if_neg h0]
      exact (show PB s tree es j from h.pairs (by omega) j hj).frame fun z _ => (mm _).trans (m _)

abbrev charge (l c : Nat) := 2400 + rate l c * (htW l - 1)
abbrev perChain (l tree lf : Nat) (cs : List Nat) (es : List Node) (c : Nat) :=
  legacyTraceM (runM l tree lf c es) (htW l - 1) 0 (TreeT.legacyStart cs lf c)

theorem chain (cs : List Nat) (es : List Node) (hl : l < 3) (hc : c < htL l) (hlf : lf < 4096)
    (hp : s.pc = entSG.ht_leaf + 0x68#64) (h : LeafRegs s F l tree lf (sv l) cb c)
    (h8 : F%8 = 0) (lo : 0xdd3020 ≤ F) (hi : F+128 ≤ 2^24) (hcb : CBuf cb)
    (co : CoefAt s cb cs) (pre : FoldPre s l tree c es) :
    SimRun signImage s (perChain l tree lf cs es c) (charge l c - 10) fun t y k =>
      t.pc = entSG.ht_leaf + 0x118#64 ∧ NodeRegs t .x10 .x11 .x12 y.1 ∧ RegsPreserved callerClob s t ∧
      MemEqOutside [(0x1000,0x1060),(0x3600,0x38d0),rowRange l c,(F-32,F),(F+104,F+128)] s t ∧
      SavedRow t (row l c) (htW l - 1) y.2 ∧ (foldA l ≤ c → PairBlk t l tree es) ∧
      InChain y.1 ∧ Cost k (charge l c - 10) (htW l - 1) := by
  obtain ⟨alo,ahi,rlo,rhi,al,ne,lt⟩ := bounds hl hc
  have hw := (htL_bd (show l < 4 by omega)).2.2.1
  obtain ⟨u,i,cy,ik,iy,st1,p1,r1,m1,node,hdr,P⟩ :=
    chainStart treeAt_SG cs es s hp h (by omega) hlf hc h8 (by omega) hi lt hcb co pre
  rw [if_neg ne] at p1
  obtain ⟨v,st2,p2,r2,m2,g14,g15,g16,g17,g⟩ := pass p1 (h.keep r1) h8 hi
  have V := P.keep (by omega) (r2 _ (by decide)) m2 (by simp; omega)
  obtain ⟨r,a,b,rt,hr⟩ : ∃ r a b, Rt l c r a b ∧ r ≤ 221 := by
    rcases lt_trichotomy c (foldA l) with q|q|q
    · exact ⟨33,19,21,Or.inl ⟨q,rfl,rfl,rfl⟩,by decide⟩
    · exact ⟨221,23,25,Or.inr (Or.inl ⟨q,rfl,rfl,rfl⟩),le_rfl⟩
    · exact ⟨45,23,25,Or.inr (Or.inr ⟨q,rfl,rfl,rfl⟩),by decide⟩
  have z := chainCall (off := 0xb4#64) treeAt_SG v (directEntry zeroCall v p2 0)
    l tree lf c 0 0 (TreeT.legacyStart cs lf c) es rt (by omega) hc (by omega) V
    ⟨(r2 _ (by decide)).trans node.1,(r2 _ (by decide)).trans node.2.1,(r2 _ (by decide)).trans node.2.2⟩
    ((r2 _ (by decide)).trans hdr) g14 g15 g16 g17
  have ze : runM l tree lf c es 0 0 (TreeT.legacyStart cs lf c) = pure (TreeT.legacyStart cs lf c) := by
    unfold runM; split <;> rfl
  rw [ze] at z
  have Z := z.inv (Q := fun y => y = TreeT.legacyStart cs lf c) (by exact rfl)
  let m := rate l c * (htW l - 1) + 9
  have eq : perChain l tree lf cs es c =
      (pure (TreeT.legacyStart cs lf c) : OracleComp HashSpec Node) >>= fun _ => perChain l tree lf cs es c := by simp
  rw [eq]
  refine steps_run (m := (r+0+a*0) + (19+17+m)) (st1.trans st2) ?_ (by unfold charge m; omega)
  refine VfCommonHelpers.SimRun.bind_flat Z ?_
  rintro w _ k ⟨⟨p3,n3,r3,m3,pairs,c3⟩,rfl⟩ _
  have R3 : RegsPreserved callerClob s w := (r1.trans r2 (fun _ z => z) (by decide)).trans r3 (fun _ z => z) (fun _ z => z)
  have hdr' : w.getMem (W (F+104)) = packHdr0 0 KIND_F_HT l lf c 0 0 := by
    rw [m3 _ (by simp [W]; omega),g,hdr]
  obtain ⟨w1,st4,p4,r4,m4,E⟩ := resumeRun hl hc p3 (h.keep R3) h8 hi hdr' n3 pairs
  obtain ⟨w2,j,hj,st5,p5,r5,m5,H⟩ := initRun hl hc p4 E
  refine steps_run (m := m) (st4.trans st5) ?_ (by omega)
  refine (loop hl hc _ 0 _ _ w2 (by omega) p5 H ((r5 _ (by decide)).trans E.ptr)
    (by omega) (by omega) al).conseq le_rfl ?_
  rintro t y k' ⟨p6,n6,r6,m6,row6,bank,inc,c6⟩ _
  refine ⟨p6,n6,((R3.trans r4 (fun _ z => z) (fun _ z => z)).trans r5 (fun _ z => z) (by decide)).trans r6
      (fun _ z => z) (fun _ z => z),fun z hz => ?_,row6,fun hc' => ?_,inc (Or.inl (by omega)),
    cost_mono (cost_add (cost_steps _ _) (cost_add c3 (cost_add (cost_steps _ _) c6))) (by unfold charge; omega) (by omega)⟩
  · simp [rowRange] at hz
    rw [m6 z (by simp [area]; omega),m5 z (by simp [scratch]; omega),m4,m3 z (by simp; omega),m2 z (by simp; omega),m1 z (by simp; omega)]
  · unfold Bank count inputs at bank
    simp only [if_neg (Nat.not_lt.mpr hc')] at bank
    exact bank

abbrev Hist := List (Node × List Node)
def ends (xs : Hist) := xs.map fun y => (y.1,y.1)

theorem proj (xs : Hist) : (ends xs).map Prod.fst = xs.map Prod.fst := by
  rw [ends,List.map_map]; rfl

structure Inv (F l tree lf : Nat) (cb : Word) (s : MachineState) (i : Nat) (xs : Hist) (t : MachineState) : Prop where
  base : LeafInv entSG F l tree lf (sv l) cb s i (ends xs) t
  rows : ∀ j < i, SavedRow t (row l j) (htW l - 1) (xs.getD j (0,[])).2

theorem Inv.len {i : Nat} {xs : Hist} (I : Inv F l tree lf cb s i xs t) : xs.length = i := by
  simpa [ends] using I.base.len

theorem SavedRow.keep {xs : List Node} (h : SavedRow s d n xs) (hi : d + 32*(n+1) ≤ 0x640000)
    (m : ∀ a : Word, d ≤ a.toNat → a.toNat < d + 32*(n+1) → t.getMem a = s.getMem a) :
    SavedRow t d n xs := by
  refine ⟨h.len,fun j hj => ?_⟩
  obtain ⟨h0,h1,h2⟩ := h.mem j hj
  refine ⟨(m _ ?_ ?_).trans h0,(m _ ?_ ?_).trans h1,(m _ ?_ ?_).trans h2⟩ <;>
    simp only [W,BitVec.toNat_ofNat,BitVec.toNat_add] <;> omega

theorem step (cs : List Nat) (hl : l < 3) (hlf : lf < 4096)
    (h8 : F%8 = 0) (lo : 0xdd3020 ≤ F) (hi : F+128 ≤ 2^24) (hcb : CBuf cb) (co : CoefAt s cb cs)
    (i : Nat) (xs : Hist) (t : MachineState) (hc : i < htL l) (I : Inv F l tree lf cb s i xs t)
    (es : List Node) (hes : foldA l ≤ i → es = (xs.map Prod.fst).take (foldA l)) :
    SimRun signImage t (perChain l tree lf cs es i) (charge l i) fun u y k =>
      Inv F l tree lf cb s (i+1) (xs ++ [y]) u ∧ Cost k (charge l i) (htW l - 1) := by
  obtain ⟨alo,ahi,rlo,rhi,_,ne,_⟩ := bounds hl hc
  obtain ⟨_,hL2,hw,-⟩ := htL_bd (show l < 4 by omega)
  have hb : cb.toNat = 0x5c00 ∨ cb.toNat = 0x6000 ∨ cb.toNat = 0x6400 := by rcases hcb with rfl | rfl | rfl <;> decide
  have E : foldA l ≤ i → es = ((ends xs).map Prod.fst).take (foldA l) := by rw [proj]; exact hes
  have pre : FoldPre t l tree i es := fun h => by rw [E h]; exact I.base.pre (by omega) h
  have run := chain cs es hl hc hlf (by rw [I.base.pc,if_pos hc]) I.base.regs h8 lo hi hcb
    (coef_keep I.base.mem co hcb (by simp [saveR,ne]; omega)) pre
  refine (SimRun.then_steps_var (M := 10) run ?_).conseq (by unfold charge; omega) (fun _ _ _ h _ => h)
  rintro u y k ⟨p1,n1,r1,m1,o1,pair,inc,c1⟩ _
  obtain ⟨v,st,p2,r2,m2,x27,x24,g0,g1⟩ := lfH_spec treeAt_SG u p1 (I.base.regs.keep r1) hc hL2
  refine ⟨10,10,v,le_rfl,st,⟨?_,fun j hj => ?_⟩,cost_mono (cost_add c1 (cost_steps _ _)) (by unfold charge; omega) (by omega)⟩
  · rw [show ends (xs ++ [y]) = ends xs ++ [(y.1,y.1)] by simp [ends]]
    exact advance (by omega) hc (by omega) hi (fun _ => by omega) I.base E n1 r1
      (m1.mono (by intro a ha; simp [saveR,ne,rowRange] at ha ⊢; omega)) (fun _ => inc) pair p2 r2 m2 x27 x24 g0 g1
  · have len := I.len
    rw [getD_snoc _ _ _ _ (by omega),len]
    split_ifs with h
    · obtain ⟨_,_,jlo,jhi,-⟩ := bounds hl (show j < htL l by omega)
      have sep : row l j + 32*htW l ≤ row l i := by
        have := Nat.mul_le_mul_right (htW l) h
        rw [Nat.succ_mul] at this
        unfold row; omega
      refine (I.rows j h).keep (by omega) fun z h1 h2 => ?_
      rw [m2 z (by simp; omega),m1 z (by simp [rowRange]; omega)]
    · obtain rfl : j = i := by omega
      exact o1.keep (by omega) fun z h1 h2 => m2 z (by simp; omega)

theorem activeRows {xs : Hist} {u : MachineState} (hl : l < 3)
    (I : Inv F l tree lf cb s (htL l) xs t)
    (m : MemEqOutside [(0x70000+96*lf,0x70000+96*lf+96)] t u) (hf : lf < 992) :
    ActiveAt u l (xs.map Prod.snd) := by
  have hw := (htL_bd (show l < 4 by omega)).2.2.1
  have all : ∀ i < htL l, SavedRow u (row l i) (htW l - 1) ((xs.map Prod.snd).getD i []) := by
    intro i hi
    have e : (xs.map Prod.snd).getD i [] = (xs.getD i (0,[])).2 := by
      rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_map]
      cases xs[i]? <;> rfl
    rw [e]
    obtain ⟨alo,ahi,rlo,rhi,-⟩ := bounds hl hi
    exact (I.rows i hi).keep (by omega) fun z h1 h2 => m z (by simp; omega)
  refine ⟨by rw [List.length_map,I.len],fun i hi => (all i hi).len.trans (by omega),fun i hi j hj => ?_⟩
  rw [Nat.mul_add 32,← Nat.add_assoc]
  exact (all i hi).mem j (by omega)

abbrev regular (l : Nat) := 2400 + 32 * (htW l - 1)
abbrev absorbing (l : Nat) := 2400 + 44 * (htW l - 1)
abbrev loRun (l tree lf : Nat) (cs : List Nat) (c : Nat) :=
  legacyTraceM (htChainM l tree lf c) (htW l - 1) 0 (TreeT.legacyStart cs lf c)
abbrev hiRun (l tree lf : Nat) (cs : List Nat) (es : List Node) (c : Nat) :=
  legacyTraceM (foldChainM l tree lf c es) (htW l - 1) 0 (TreeT.legacyStart cs lf c)

section
variable (cs : List Nat) (hl : l < 3) (hlf : lf < 4096) (h8 : F%8 = 0)
    (lo : 0xdd3020 ≤ F) (hi : F+128 ≤ 2^24) (hcb : CBuf cb) (co : CoefAt s cb cs)
include hl hlf h8 lo hi hcb co

theorem regularLoop (I0 : Inv F l tree lf cb s 0 [] t) :
    SimRun signImage t (seqM (loRun l tree lf cs) (foldA l) 0) (foldA l * regular l) fun u xs k =>
      Inv F l tree lf cb s (foldA l) xs u ∧ Cost k (foldA l * regular l) (foldA l * (htW l - 1)) := by
  have A := (htL_bd (show l < 4 by omega)).2.2.2.2.1
  have r := seqM_run (image := signImage) (f := loRun l tree lf cs) (I := Inv F l tree lf cb s)
    (n := foldA l) (m := regular l) (K := regular l) (B := htW l - 1)
    (fun i xs t h I => by
      have R := step cs hl hlf h8 lo hi hcb co i xs t (by omega) I [] (fun z => absurd h (by omega))
      have e : runM l tree lf i [] = htChainM l tree lf i := by funext j n x; simp [runM,h]
      unfold perChain charge rate at R
      rw [e,if_pos h] at R
      exact R) (foldA l) 0 [] t (by omega) I0
  simpa only [List.nil_append] using r

theorem absorbingLoop (ws : Hist) (I0 : Inv F l tree lf cb s (foldA l) ws t) :
    SimRun signImage t (seqM (hiRun l tree lf cs (ws.map Prod.fst)) 3 (foldA l)) (3 * absorbing l) fun u xs k =>
      Inv F l tree lf cb s (htL l) (ws ++ xs) u ∧ Cost k (3 * absorbing l) (3 * (htW l - 1)) := by
  have A := (htL_bd (show l < 4 by omega)).2.2.2.2.1
  let J := fun i xs t => Inv F l tree lf cb s i xs t ∧ foldA l ≤ i ∧ (xs.map Prod.fst).take (foldA l) = ws.map Prod.fst
  have h0 : J (foldA l) ws t := ⟨I0,le_rfl,List.take_of_length_le (by rw [List.length_map,I0.len])⟩
  have run := seqM_run (image := signImage) (f := hiRun l tree lf cs (ws.map Prod.fst)) (I := J)
    (n := htL l) (m := absorbing l) (K := absorbing l) (B := htW l - 1)
    (fun i xs t h ⟨I,ha,he⟩ => by
      have R := step cs hl hlf h8 lo hi hcb co i xs t h I _ (fun _ => he.symm)
      have e : runM l tree lf i (ws.map Prod.fst) = foldChainM l tree lf i (ws.map Prod.fst) := by
        funext j n x; simp [runM,Nat.not_lt.mpr ha]
      unfold perChain charge rate at R
      rw [e,if_neg (Nat.not_lt.mpr ha)] at R
      refine R.conseq le_rfl ?_
      rintro u y k ⟨I',ck⟩ _
      exact ⟨⟨I',by omega,by rw [List.map_append,List.take_append_of_le_length (by rw [List.length_map,I.len]; exact ha),he]⟩,ck⟩)
    3 (foldA l) ws t A h0
  exact run.conseq le_rfl fun _ _ _ h _ => ⟨h.1.1,h.2⟩

end
end ShrincsGolfCandidate.S2769.Machine.TreeT.Trace

namespace ShrincsGolfCandidate.S2769.Machine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2769.Fold (foldA)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine ShrincsGolfCandidate.S2795.Machine.TreeT
open TreeT.Trace

set_option maxRecDepth 8000
set_option maxHeartbeats 1400000

/-- The nonzero output argument selects all states of the active leaf.
The three unsealed ends still go to the common staging area. -/
theorem htLeaf_active (s : MachineState) (hpc : s.pc = SG_PC_ht_leaf)
    (l tree lf : Nat) (cs : List Nat) (cb : Word) (hl : l < 3) (hlf : lf < htN l) (hcb : CBuf cb)
    (hcs : CoefAt s cb cs)
    (hsp : StackMS s 160) (ha0 : s.getReg .x10 = BitVec.ofNat 64 l) (ha1 : s.getReg .x11 = BitVec.ofNat 64 tree)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 lf) (ha3 : s.getReg .x13 = BitVec.ofNat 64 (slotA (1 + htChainOff l))) (ha4 : s.getReg .x14 = BitVec.ofNat 64 (htL l))
    (ha5 : s.getReg .x15 = BitVec.ofNat 64 (htW l - 1)) (ha6 : s.getReg .x16 = cb) :
    SimRun signImage s (legacyLeafM l tree lf cs true) 90000 (fun t r c =>
      Ret s t callerClob [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (0x70000 + 96*lf, 0x70000 + 96*lf + 96), (activeBase l, activeBase (l+1)), stk s 160] ∧
      TreeT.staged t lf r.1 ∧ (∀ x ∈ r.1, InChain x) ∧ ActiveAt t l r.2 ∧
      Cost c 90000 (htL l * (htW l - 1))) := by
  obtain ⟨hL1,_,hw,-⟩ := TreeT.htL_bd (show l < 4 by omega)
  have hN := TreeT.htN_bd (show l < 4 by omega)
  have ne := (bounds hl (show 0 < htL l by omega)).2.2.2.2.2.1
  obtain ⟨sp8,splo,sphi⟩ := hsp
  unfold MS_TAB_END at splo
  obtain ⟨F,hF⟩ : ∃ F, (s.getReg .x2).toNat = F+128 := ⟨(s.getReg .x2).toNat-128,by omega⟩
  have hx2 : s.getReg .x2 = W (F+128) := by rw [← hF,W,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  rw [hF] at sp8 splo sphi
  obtain ⟨t,a1,p1,r1,m1,R1,x24,S1,z1⟩ := TreeT.lfP_spec (sv := sv l) treeAt_SG s hpc hx2 (by omega)
    (by omega) sphi ha0 ha1 ha2 ha3 ha4 ha5 ha6
  have I0 : Inv F l tree lf cb s 0 [] t := by
    refine ⟨⟨by rw [p1,if_pos (by omega)],R1,rfl,x24,r1,m1.mono fun a ha => ?_,S1,
      fun _ h => absurd h (by omega),fun n h1 h2 h3 => z1 n (by omega) h2 h3,
      fun _ _ h => (nomatch h),fun h => absurd h (by omega)⟩,fun _ h => absurd h (by omega)⟩
    simp at ha ⊢
    omega
  have limit : 167 + (foldA l * regular l + (3 * absorbing l + 59)) ≤ 90000 ∧
      foldA l * (htW l - 1) + 3 * (htW l - 1) = htL l * (htW l - 1) := by
    interval_cases l <;> decide
  have run := regularLoop cs hl (by omega) (by omega) (by omega) sphi hcb hcs I0
  rw [legacyLeafM, if_pos rfl]
  refine steps_run (m := foldA l * regular l + (3 * absorbing l + 56)) a1 ?_ (by omega)
  refine VfCommonHelpers.SimRun.bind_flat run ?_
  rintro t1 ws k1 ⟨I1,ck1⟩ _
  have run2 := absorbingLoop cs hl (by omega) (by omega) (by omega) sphi hcb hcs ws I1
  refine VfCommonHelpers.SimRun.bind_flat run2 ?_
  rintro u ys k2 ⟨I2,ck2⟩ _
  obtain ⟨v,st,q1,q2,q3,q4,keep⟩ := TreeT.leafTail_core treeAt_SG s (by omega) (by omega) (by omega)
    (by omega) sphi hx2 _ u I2.base
  rw [List.map_drop,proj,← List.map_drop,← I1.len,List.drop_left] at q4
  have valid := I2.base.activeEnds ne
  rw [proj,List.map_append,List.forall_mem_append] at valid
  refine (SimRun.of_steps_val (ys.map Prod.fst,(ws ++ ys).map Prod.snd) st).conseq le_rfl ?_
  rintro v' r k ⟨rfl,rfl,rfl⟩ _
  refine ⟨⟨q1,q2,q3.mono fun a ha => ?_⟩,q4,valid.2,activeRows hl I2 keep (by omega),
    cost_mono (cost_add (cost_steps _ _) (cost_add ck1 (cost_add ck2 (cost_steps _ _)))) (by omega) (by omega)⟩
  simp [stk,hF,TreeT.saveR,ne] at ha ⊢
  omega

end ShrincsGolfCandidate.S2769.Machine

namespace ShrincsGolfCandidate.S2769.Machine.Ntt
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open TreeField
open Pass (w)
open CosetNTT.Clip (D)
open CosetNTT (size)
open S2795.Red.Gen (digits)

/-- A normalized transform cell is already a three-word node. No radix
conversion or padding word is needed at the point of use. -/
theorem startNodeAt {l : Fin 4} {s : MachineState} {addr : Word}
    (X : Nat) (x : CosetNTT.Pos l)
    (h : cellLimbs s addr =
      packedWords (CosetNTT.Clip.start (digits CosetNTT.P (D l) X) x).val) :
    NodeAt s addr (startOf l (coefsOf (CosetNTT.Clip.D l) X) x.1 x.2) := by
  let v := CosetNTT.Clip.start (digits CosetNTT.P (D l) X) x
  rw [CosetNTT.Clip.startOf_eq, FieldRun.nodeAt_field v.isLt]
  simp only [cellLimbs,cell,packedWords,Prod.mk.injEq] at h
  refine ⟨BitVec.eq_of_toNat_eq ?_,BitVec.eq_of_toNat_eq ?_,BitVec.eq_of_toNat_eq ?_⟩
  · rw [BitVec.toNat_ofNat]; exact h.1
  · rw [BitVec.toNat_ofNat]; exact h.2.1
  · rw [BitVec.toNat_ofNat, ← h.2.2, Nat.mod_eq_of_lt (BitVec.isLt _)]

/-- A whole coset of the leaf inputs, indexed by the scheme's leaf and chain
coordinates. The next invocation may reuse the prepared coefficients. -/
theorem transform_start_run {image : Image} {entry : Word} (hc : CodeAt image entry code)
    {l : Fin 4} (X : Nat) (j : Fin (CosetNTT.cosets l))
    {s : MachineState} {ro : Nat} (pc : s.pc = entry)
    (base : s.getReg .x8 = w ro) (load : Prep.Loaded ro s)
    (len : s.getReg .x10 = w (size l)) (count : s.getReg .x11 = w (D l))
    (coset : s.getReg .x12 = w j) (table : s.getReg .x13 = w (ro+twiddleOffset))
    (src : ∀ i, Prep.Input (l := l) (digits CosetNTT.P (D l) X) j i s) :
    ∃ t, Steps image s (transformSteps l j) (transformCycles l j) t ∧
      t.pc = (s.getReg .x1 &&& ~~~1#64) ∧ RegsPreserved transformRegs s t ∧
      MemEqOutside (Prep.frame l) s t ∧
      (∀ i, Prep.Input (l := l) (digits CosetNTT.P (D l) X) (j.val+1) i t) ∧
      ∀ x : CosetNTT.Pos l, (CosetNTT.place x).1 = j →
        NodeAt t (w (Pass.ptr (CosetNTT.place x).2))
          (startOf l (coefsOf (CosetNTT.Clip.D l) X) x.1 x.2) := by
  obtain ⟨t,run,ret,regs,mem,next,cells⟩ :=
    transform_run hc (digits CosetNTT.P (D l) X) j pc base load len count coset table src
  exact ⟨t,run,ret,regs,mem,next,fun x hx => startNodeAt X x (cells x hx)⟩

end ShrincsGolfCandidate.S2769.Machine.Ntt

namespace ShrincsGolfCandidate.S2769.Machine.TreeT
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2769.Scheme
open CosetNTT (Pos place ix chains size leaves cosets)
open Survive.Fold91

/-- Prefix of cosets copied from the work slab to the leaf-major array. -/
def StartsAt (l : Fin 4) (X count : Nat) (s : MachineState) : Prop :=
  ∀ x : Pos l, (place x).1.val < count →
    NodeAt s (BitVec.ofNat 64 (0x50000+24*ix x))
      (startOf l (coefsOf (CosetNTT.Clip.D l) X) x.1 x.2)

variable {l : Fin 4} {X : Nat} {s t : MachineState}

theorem StartsAt.empty : StartsAt l X 0 s := fun _ h => absurd h (Nat.not_lt_zero _)

/-- The transfer counts every cell including the unused tail of the final
coset. Only positions that correspond to a leaf and chain are projected. -/
theorem StartsAt.append (j : Fin (cosets l)) (prev : StartsAt l X j s)
    (keep : ∀ a, 0x50000 ≤ a → a < 0x50000+24*(size l*j.val) →
      t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a))
    (current : ∀ x : Pos l, (place x).1 = j →
      NodeAt s (Ntt.Pass.w (Ntt.Pass.ptr (place x).2))
        (startOf l (coefsOf (CosetNTT.Clip.D l) X) x.1 x.2))
    (copy : ∀ i < size l, Ntt.cell t (BitVec.ofNat 64 (0x50000+24*(size l*j.val+i))) =
      Ntt.cell s (Ntt.Pass.w (Ntt.Pass.ptr i))) :
    StartsAt l X (j.val+1) t := by
  intro x hx
  have pos : 0 < size l := by fin_cases l <;> decide
  by_cases eq : (place x).1.val = j.val
  · have index : size l*j.val+(place x).2.val = ix x := by
      rw [← eq, Nat.add_comm]
      exact Nat.mod_add_div _ _
    have copied := copy _ (place x).2.isLt
    rw [index] at copied
    simp only [Ntt.cell,Prod.mk.injEq] at copied
    rw [NodeAt,copied.1,copied.2.1,copied.2.2]
    exact current x (Fin.ext eq)
  · have before : (place x).1.val < j.val := by omega
    have low : ix x < size l*j.val := by
      rw [Nat.mul_comm]
      exact (Nat.div_lt_iff_lt_mul pos).mp before
    have old := prev x before
    rw [NodeAt,← BitVec.ofNat_add,← BitVec.ofNat_add] at old ⊢
    rw [keep _ (by omega) (by omega),keep _ (by omega) (by omega),keep _ (by omega) (by omega)]
    exact old

def leafSrc (l : Fin 4) (lf : Nat) := 0x50000+24*(lf*chains l)
def leafDst (lf : Nat) := 0xd4000+72*lf

theorem leafSpace (lf : Fin (leaves l)) : Space (leafSrc l lf) (leafDst lf) := by
  have hi := lf.isLt
  unfold leafSrc leafDst
  fin_cases l <;> norm_num [leaves,chains,htL,htN] at hi ⊢ <;> constructor <;> omega

theorem StartsAt.row (full : StartsAt l X (cosets l) s) (lf : Fin (leaves l)) :
    ∀ i < (row91 l).size, NodeAt s (BitVec.ofNat 64 (leafSrc l lf+24*i))
      (startOf l (coefsOf (CosetNTT.Clip.D l) X) lf i) := by
  intro i hi
  have n : (row91 l).size = chains l := by fin_cases l <;> rfl
  let x : Pos l := (lf,⟨i,n ▸ hi⟩)
  have addr : 0x50000+24*ix x = leafSrc l lf+24*i := by
    simp only [ix,x,leafSrc,Nat.mul_add,Nat.add_assoc]
  have atCell := full x (place x).1.isLt
  rwa [addr] at atCell

/-- Consume one row without an intermediate 32-byte repack. The destination
is the same 72-byte row used by the search descriptor. -/
theorem folded_leaf_run {image : Image} {base : Word} {tree : Nat} (lf : Fin (leaves l))
    (full : StartsAt l X (cosets l) s)
    (link : CodeAt image base (leafCode l)) (pc : s.pc = base)
    (buf : Buffers l tree 0 (fun _ _ => 0) s)
    (z : s.getReg .x5 = 0) (out : s.getReg .x9 = BitVec.ofNat 64 (leafDst lf))
    (len : s.getReg .x11 = 64) (dest : s.getReg .x12 = ADDR_HOUT)
    (src : s.getReg .x21 = BitVec.ofNat 64 (leafSrc l lf)) (pairs : s.getReg .x22 = 0x3600)
    (tab : s.getReg .x23 = BitVec.ofNat 64 (tabBase l))
    (hdr : s.getReg .x24 = (BitVec.ofNat 64 l.val <<< 12) ||| (BitVec.ofNat 64 lf.val <<< 16))
    (mode : s.getReg .x25 = 1#64 <<< 33) (hash : s.getReg .x26 = 0x1000)
    (radix : s.getReg .x27 = 135) :
    SimRun image s (PairedVerify.NewRow.htLeafM l tree lf (coefsOf (CosetNTT.Clip.D l) X) false)
      (total l (row91 l).size).steps fun u y k =>
      u.pc = Survive.Fold91.next base (leafCode l) ∧ y.1.length = 3 ∧ y.2 = [] ∧
      (∀ i < 3, NodeAt u (BitVec.ofNat 64 (leafDst lf+24*i)) (y.1.getD i 0)) ∧
      Buffers l tree 0 (fun _ _ => 0) u ∧
      RegsPreserved walkRegs s u ∧ MemEqOutside (genRange (leafDst lf)) s u ∧
      k = total l (row91 l).size := by
  have hi : lf.val < 1024 := lf.isLt.trans_le (by fin_cases l <;> decide)
  exact leaf_run (leafSpace lf) hi link pc
    ⟨full.row lf,buf,buf.zeros (by fin_cases l <;> decide),fun i h => by omega,z,out,len,dest,src,pairs,tab,hdr,mode,hash,radix⟩

end ShrincsGolfCandidate.S2769.Machine.TreeT

namespace ShrincsGolfCandidate.S2769.Machine.Survive.Keygen
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Fold91

/-- Place the transform at the same entry as the signer. The code before
and after the leaf body belongs to the caller. The table at the end of
the image uses the keygen relocation of x23. -/
def image (pre post : List (BitVec 32)) (extra : List Byte) : Image :=
  ⟨(0x3dc0006f#32 :: Ntt.code) ++ (pre ++ leafCode6) ++ post,
    (Ntt.data ++ List.replicate 8 0 ++ extra) ++ paddedFoldTable (row91 3)⟩

private theorem fixed_length (f : Nat → List Byte) {n : Nat}
    (h : ∀ i, (f i).length = n) (xs : List Nat) :
    (xs.flatMap f).length = xs.length*n := by
  induction xs with
  | nil => simp
  | cons i xs ih => rw [List.flatMap_cons,List.length_append,h,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem table_size : (paddedFoldTable (row91 3)).length = 1552 := by
  have row (i : Nat) : (foldTableRow (row91 3) i).length = 172 := by
    unfold foldTableRow
    dsimp only
    rw [fixed_length _ (n := 4) (fun _ => rfl),List.length_range]
    rfl
  have size : (foldTable (row91 3)).length = 1548 := by
    rw [foldTable,fixed_length _ row,List.length_range]
  simp only [paddedFoldTable,List.length_append,List.length_replicate,size]

variable {pre post : List (BitVec 32)} {extra : List Byte}

theorem size (pre post : List (BitVec 32)) (extra : List Byte) :
    (image pre post extra).byteSize = 4*(283+pre.length+post.length)+76176+extra.length := by
  simp only [image,Image.byteSize,List.length_append,List.length_cons,List.length_replicate,
    Ntt.code_length,Ntt.data_length,table_size,leaf_length6]
  norm_num
  omega

theorem keygen_ntt_code (pre post : List (BitVec 32)) (extra : List Byte) :
    CodeAt (image pre post extra) 0x1004 Ntt.code := by
  apply CodeAt.of_append (pre := [0x3dc0006f#32]) (post := (pre ++ leafCode6) ++ post)
  · simp only [image,List.append_assoc,List.cons_append,List.nil_append]
  · rfl
  · rw [Ntt.code_length]; decide

theorem keygen_fold_code (pre post : List (BitVec 32)) (extra : List Byte)
    (room : pre.length ≤ MAX_PROGRAM_BYTES) :
    CodeAt (image pre post extra) (BitVec.ofNat 64 (0x13dc+4*pre.length)) leafCode6 := by
  have len : ((0x3dc0006f#32 :: Ntt.code) ++ pre).length = 247+pre.length := by
    rw [List.length_append,List.length_cons,Ntt.code_length]
  have count : leafCode6.length = 36 := leaf_length6
  unfold MAX_PROGRAM_BYTES at room
  apply CodeAt.of_append (pre := (0x3dc0006f#32 :: Ntt.code) ++ pre) (post := post)
  · simp only [image,List.append_assoc]
  · rw [BitVec.toNat_ofNat,len]; omega
  · rw [len,count]; omega

private theorem layout (ha : extra.length % 16 = 0) (room : extra.length ≤ MAX_PROGRAM_BYTES) :
    let ro := dataBase (image pre post extra)
    ro % 8 = 0 ∧ 0x4e000 ≤ ro ∧ ro+74624+extra.length = 0xfff9f0 := by
  simp only [image,dataBase,MEMORY_BYTES,List.length_append,List.length_replicate,
    Ntt.data_length,table_size]
  unfold MAX_PROGRAM_BYTES at room
  omega

theorem keygen_fold_table {s : MachineState}
    (ha : extra.length % 16 = 0) (room : extra.length ≤ MAX_PROGRAM_BYTES)
    (h : DataAt (image pre post extra).data (dataBase (image pre post extra)) s) :
    DataAt (paddedFoldTable (row91 3)) 0xfff9f0 s := by
  let before := Ntt.data ++ List.replicate 8 0 ++ extra
  have len : before.length = 74624+extra.length := by
    simp only [before,List.length_append,List.length_replicate,Ntt.data_length]
  have addr : dataBase (image pre post extra)+before.length = 0xfff9f0 := by
    rw [len,← Nat.add_assoc]; exact (layout ha room).2.2
  change DataAt (before ++ paddedFoldTable (row91 3)) _ s at h
  intro i hi
  let j := before.length / 8 + i
  have hj : 8*j = before.length + 8*i := by unfold j; omega
  have read := h j (by rw [List.length_append]; omega)
  rw [hj,← Nat.add_assoc,addr,List.drop_length_add_append] at read
  exact read

private theorem initial_data {s : MachineState} {base : Nat} {xs ys zs ws : List Byte}
    (h : DataAt (xs ++ ys ++ zs ++ ws) base s) (align : xs.length % 8 = 0) :
    DataAt xs base s := by
  intro i hi
  have read := h i (by simp only [List.length_append]; omega)
  rw [List.append_assoc,List.append_assoc,Machine.drop_take_left (by omega)] at read
  exact read

theorem keygen_ntt_table {s : MachineState}
    (ha : extra.length % 16 = 0) (room : extra.length ≤ MAX_PROGRAM_BYTES)
    (h : DataAt (image pre post extra).data (dataBase (image pre post extra)) s) :
    Ntt.Prep.Loaded (dataBase (image pre post extra)) s := by
  obtain ⟨align,lo,bound⟩ := layout (pre := pre) (post := post) ha room
  have hdata : DataAt Ntt.data (dataBase (image pre post extra)) s :=
    initial_data (ys := List.replicate 8 0) (zs := extra) (ws := paddedFoldTable (row91 3))
      h (by rw [Ntt.data_length])
  exact Ntt.Prep.loaded_of_data align lo (by unfold MEMORY_BYTES; omega)
    (fun i hi => hdata i (by rwa [Ntt.data_length]))

end ShrincsGolfCandidate.S2769.Machine.Survive.Keygen

namespace ShrincsGolfCandidate.S2769.Machine.TreeT.Scatter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Ntt (cell cell_preserved)
open Ntt.Pass (w ptr)
set_option maxRecDepth 8000

/-- Load the three limbs before the first store, then advance both cursors. -/
def code : List (BitVec 32) :=
  [0x00033e83#32,0x00833f03#32,0x01033f83#32,0x01de3023#32,0x01ee3423#32,
   0x01fe3823#32,0x01830313#32,0x018e0e13#32,0xfe5310e3#32]

abbrev regs : List Reg := [.x6,.x28,.x29,.x30,.x31]
shrincs_block copyBlock := symRun {} code 0x1000#64 9

variable {image : Image} {entry : Word} {s : MachineState}

private theorem readWord (st : SymState) (pc : Word) (off : Word) {v : E}
    (h : readMem {} ⟨some (.reg .x28), off⟩ st.mem = some (v, [])) :
    (st.toState s pc).getMem (s.getReg .x28 + off) = v.eval s := by
  rw [SymState.toState_getMem]
  exact readMem_sound h s ((Oblig.all_iff s []).mp trivial)

theorem turn (hc : CodeAt image entry code) (pc : s.pc = entry)
    {src dst stop : Nat} (a : s.getReg .x6 = w src) (b : s.getReg .x28 = w dst)
    (e : s.getReg .x5 = w stop) (sa : src%8 = 0) (da : dst%8 = 0)
    (sb : src+24 ≤ stop) (eb : stop ≤ dst) (db : dst+24 ≤ MEMORY_BYTES) :
    ∃ t, Steps image s 9 9 t ∧ t.pc = (if src+24 = stop then entry+36 else entry) ∧
      RegsPreserved regs s t ∧ MemEqOutside [(dst,dst+24)] s t ∧
      t.getReg .x6 = w (src+24) ∧ t.getReg .x28 = w (dst+24) ∧
      cell t (w dst) = cell s (w src) := by
  unfold MEMORY_BYTES at db
  have access {p i : Nat} (al : p%8 = 0) (ia : i%8 = 0) (bd : p+i+8 ≤ MEMORY_BYTES) :
      accessValid (w p + w i) 8 = true := by
    unfold MEMORY_BYTES at bd
    rw [w,w,bv_ofNat_add]
    apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> first | exact bd | omega
  have run := symRun_reloc copyBlock rfl hc s pc (by
    simp only [Result.obligs,copyBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,a,b]
    repeat' first | apply And.intro | apply access <;> first | assumption | decide | unfold MEMORY_BYTES; omega)
  let p := copyBlock.res.pc.eval s + (entry - 0x1000#64)
  let t := copyBlock.res.st.toState s p
  refine ⟨t,run,?_,SymState.regsPreserved rfl s p,?_,?_,?_,?_⟩
  · have eq : w src + 24#64 = w stop ↔ src+24 = stop := by
      change w src + w 24 = w stop ↔ _
      rw [w,w,w,bv_ofNat_add,← BitVec.toNat_inj,bv_ofNat_toNat_of_lt (by omega),
        bv_ofNat_toNat_of_lt (by omega)]
    rw [SymState.toState_pc]
    simp only [p,copyBlock.res,E.eval,BinOp.eval,CmpOp.eval,a,e,bne_iff_ne,ne_eq,eq,ite_not]
    split_ifs
    · simpa only [BitVec.add_zero] using bv_reloc_off entry 0#64 4132#64 36 rfl
    · simpa only [BitVec.add_zero] using bv_reloc_off entry 0#64 4096#64 0#64 rfl
  · apply SymState.memEqOutside s p
    intro kv hk q hq
    have h := hq _ (List.mem_cons_self ..)
    simp only [copyBlock.res,List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl <;>
      simp only [Addr.eval,E.eval,b,w,bv_ofNat_add] <;> rintro rfl <;>
      rw [bv_ofNat_toNat_of_lt (by omega)] at h <;> simp only at h <;> omega
  · change s.getReg .x6 + w 24 = _
    rw [a,w,w,bv_ofNat_add]
  · change s.getReg .x28 + w 24 = _
    rw [b,w,w,bv_ofNat_add]
  · have r0 := readWord (s := s) copyBlock.res.st p 0#64 (v := .ld (.reg .x6)) rfl
    have r8 := readWord (s := s) copyBlock.res.st p 8#64 (v := .ld (.bin .add (.reg .x6) (.c 8))) rfl
    have r16 := readWord (s := s) copyBlock.res.st p 16#64 (v := .ld (.bin .add (.reg .x6) (.c 16))) rfl
    rw [← a,← b]
    simp only [t,cell,E.eval,BinOp.eval,BitVec.add_zero] at r0 r8 r16 ⊢
    rw [r0,r8,r16]; rfl


/-- Copy a nonempty interval. The output cells refer to the entry state. -/
theorem loop (hc : CodeAt image entry code) (n : Nat) (pc : s.pc = entry)
    {src dst : Nat} (a : s.getReg .x6 = w src) (b : s.getReg .x28 = w dst)
    (e : s.getReg .x5 = w (src+24*(n+1))) (sa : src%8 = 0) (da : dst%8 = 0)
    (sep : src+24*(n+1) ≤ dst) (db : dst+24*(n+1) ≤ MEMORY_BYTES) :
    ∃ t, Steps image s (9*(n+1)) (9*(n+1)) t ∧ t.pc = entry+36 ∧
      RegsPreserved regs s t ∧ MemEqOutside [(dst,dst+24*(n+1))] s t ∧
      ∀ i < n+1, cell t (w (dst+24*i)) = cell s (w (src+24*i)) := by
  induction n generalizing s src dst with
  | zero =>
    obtain ⟨t,run,tp,r,m,_,_,out⟩ := turn hc pc a b e sa da (by omega) sep db
    refine ⟨t,run,by simpa using tp,r,m,?_⟩
    intro i hi
    rw [show i = 0 by omega]; exact out
  | succ n ih =>
    obtain ⟨u,su,up,ur,um,ua,ub,out⟩ := turn hc pc a b e sa da (by omega) sep (by omega)
    rw [if_neg (by omega)] at up
    have ue : u.getReg .x5 = w (src+24+24*(n+1)) := by
      rw [ur _ (by decide),e,show src+24+24*(n+1) = src+24*(n+1+1) by omega]
    obtain ⟨t,ut,tp,tr,tm,copy⟩ := ih up ua ub ue (by omega) (by omega) (by omega) (by omega)
    refine ⟨t,(su.trans ut).of_eq (by omega) (by omega),tp,
      ur.trans tr (fun _ h => h) (fun _ h => h),?_,?_⟩
    · intro p h
      simp only [List.forall_mem_singleton] at h
      rw [tm p,um p] <;> simp only [List.forall_mem_singleton] <;> omega
    · rintro (_|i) hi
      · exact (cell_preserved (a := dst) (by omega) tm (by simp)).trans out
      · rw [show dst+24*(i+1) = dst+24+24*i by omega,
            show src+24*(i+1) = src+24+24*i by omega,copy i (by omega)]
        apply cell_preserved (by omega) um
        simp only [List.forall_mem_singleton]; omega

end ShrincsGolfCandidate.S2769.Machine.TreeT.Scatter

namespace ShrincsGolfCandidate.S2769.Machine.Survive.Keygen
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Red.Gen (digits)
open ShrincsGolfCandidate.S2769.Scheme
open TreeT (StartsAt)
open Ntt.Pass (w ptr)
open TreeField
set_option maxRecDepth 8000

/-- x7 counts cosets across the call. x8 holds the base of the embedded
transform table. No stack slots are needed. -/
def args : List (BitVec 32) :=
  [0x20000513#32,0x14900593#32,0x00038613#32,0x000066b7#32,0xe5868693#32,
   0x00d406b3#32,0xaa9ff0ef#32]
def cursors : List (BitVec 32) :=
  [0x00048337#32,0x0004b2b7#32,0x00003e37#32,0x03c38e33#32,0x00050eb7#32,0x01de0e33#32]
def advance : List (BitVec 32) := [0x00138393#32,0x01200293#32,0xfa5390e3#32]
def driver := args ++ cursors ++ TreeT.Scatter.code ++ advance

shrincs_block argsBlock := symRun {} args 0x1544#64 7
shrincs_block cursorsBlock := symRun {} cursors 0x1560#64 6
shrincs_block nextBlock := symRun {} advance 0x159c#64 3

variable {im : Image} {s t : MachineState} {j X ro : Nat}

abbrev offset (j : Nat) := 0x50000+24*(512*j)
abbrev resume (j : Nat) : Word := if j = 18 then 0x15a8 else 0x1544

theorem call_ntt (hc : CodeAt im 0x1544 args) (pc : s.pc = 0x1544)
    (base : s.getReg .x8 = w ro) (idx : s.getReg .x7 = w j) :
    ∃ t, Steps im s 7 7 t ∧ t.pc = 0x1004 ∧ t.getReg .x1 = 0x1560 ∧
      t.getReg .x10 = w 512 ∧ t.getReg .x11 = w 329 ∧ t.getReg .x12 = w j ∧
      t.getReg .x13 = w (ro+Ntt.twiddleOffset) ∧
      RegsPreserved [.x1,.x10,.x11,.x12,.x13] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_,symRun_sound argsBlock hc s pc trivial,rfl,rfl,rfl,rfl,idx,?_,
    SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
  change s.getReg .x8 + w Ntt.twiddleOffset = _
  rw [base,w,w,bv_ofNat_add]

theorem copy_base (hc : CodeAt im 0x1560 cursors) (pc : s.pc = 0x1560)
    (idx : s.getReg .x7 = w j) :
    ∃ t, Steps im s 6 9 t ∧ t.pc = 0x1578 ∧ t.getReg .x6 = w 0x48000 ∧
      t.getReg .x5 = w 0x4b000 ∧ t.getReg .x28 = w (offset j) ∧
      RegsPreserved [.x5,.x6,.x28,.x29] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_,symRun_sound cursorsBlock hc s pc trivial,rfl,rfl,rfl,?_,
    SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
  change s.getReg .x7 * w 12288 + w 0x50000 = _
  rw [idx,w,w,w,← BitVec.ofNat_mul,← BitVec.ofNat_add]
  congr 1
  unfold offset
  omega

theorem next_coset (hc : CodeAt im 0x159c advance) (pc : s.pc = 0x159c)
    (idx : s.getReg .x7 = w j) (hj : j < 18) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = resume (j+1) ∧ t.getReg .x7 = w (j+1) ∧
      RegsPreserved [.x5,.x7] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_,symRun_sound nextBlock hc s pc trivial,?_,?_,
    SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
  · have eq : w j + 1#64 = 18#64 ↔ j+1 = 18 := by
      change w j + w 1 = w 18 ↔ _
      rw [w,w,w,bv_ofNat_add,← BitVec.toNat_inj,bv_ofNat_toNat_of_lt (by omega),
        bv_ofNat_toNat_of_lt (by decide)]
    rw [Result.toState,SymState.toState_pc]
    simp only [nextBlock.res,E.eval,BinOp.eval,CmpOp.eval,idx,bne_iff_ne,ne_eq,eq,ite_not]
    rfl
  · change s.getReg .x7 + w 1 = _
    rw [idx,w,w,bv_ofNat_add]


abbrev scratch : List (Nat × Nat) := [(0x44000,0x4e000),(0x50000,offset 18)]
abbrev inputs (X j : Nat) (s : MachineState) := ∀ i, Ntt.Prep.Input (l := 3)
  (digits CosetNTT.P (CosetNTT.Clip.D 3) X) j i s

structure State (ro X j : Nat) (s : MachineState) : Prop where
  pc : s.pc = resume j
  sp : s.getReg .x2 = w ro
  idx : s.getReg .x7 = w j
  base : s.getReg .x8 = w ro
  data : DataAt Ntt.data ro s
  input : inputs X j s
  starts : StartsAt 3 X j s

structure Table (ro : Nat) : Prop where
  aligned : ro % 8 = 0
  above : 0x100000 ≤ ro
  bound : ro+74616 ≤ MEMORY_BYTES

theorem Table.keep (h : Table ro) (d : DataAt Ntt.data ro s)
    (f : ∀ a : Word, ro ≤ a.toNat → t.getMem a = s.getMem a) :
    DataAt Ntt.data ro t := by
  intro i hi
  refine (f _ ?_).trans (d i hi)
  rw [Ntt.data_length] at hi
  have b := h.bound
  unfold MEMORY_BYTES at b
  rw [bv_ofNat_toNat_of_lt (by omega)]
  omega

private theorem next_starts {u v : MachineState} (hj : j < 18)
    (old : StartsAt 3 X j s)
    (m : ∀ p : Word, 0x50000 ≤ p.toNat → u.getMem p = s.getMem p)
    (cur : ∀ x : CosetNTT.Pos 3, (CosetNTT.place x).1 = ⟨j,hj⟩ →
      ShrincsGolfCandidate.S2795.Machine.MemPreds.NodeAt u (w (ptr (CosetNTT.place x).2))
        (startOf 3 (coefsOf (htCoefs 3) X) x.1 x.2))
    (f : MemEqOutside [(offset j,offset j+24*512)] u v)
    (copy : ∀ i < 512, Ntt.cell v (w (offset j+24*i)) = Ntt.cell u (w (ptr i))) :
    StartsAt 3 X (j+1) v := by
  have prev : StartsAt 3 X j u := by
    intro x hx
    have low : CosetNTT.ix x < 512*j :=
      (Nat.div_lt_iff_lt_mul (by decide : 0 < 512)).mp hx |>.trans_le (Nat.le_of_eq (Nat.mul_comm ..))
    have h := old x hx
    unfold ShrincsGolfCandidate.S2795.Machine.MemPreds.NodeAt
    rw [m,m,m] <;> first | exact h | (simp only [bv_ofNat_add,BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; omega)
  apply StartsAt.append (l := 3) (s := u) ⟨j,hj⟩ prev _ cur
  · intro i hi
    change Ntt.cell v (w (0x50000 + 24*(512*j+i))) = _
    rw [show 0x50000 + 24*(512*j+i) = offset j+24*i by unfold offset; omega]
    exact copy i hi
  · intro a ha hb
    change a < offset j at hb
    apply f
    simp only [List.forall_mem_singleton,offset] at hb ⊢
    rw [bv_ofNat_toNat_of_lt (by omega)]; omega


/-- One complete coset, from argument setup to the loop branch. -/
theorem coset_run (core : CodeAt im 0x1004 Ntt.code) (hc : CodeAt im 0x1544 driver)
    (addr : Table ro) (hj : j < 18) (h : State ro X j s) :
    ∃ t n, Steps im s n (Ntt.transformCycles 3 j + 4627) t ∧
      MemEqOutside scratch s t ∧ State ro X (j+1) t := by
  have call : CodeAt im 0x1544 args := CodeAt.sub hc 0 7 (by decide)
  have setup : CodeAt im 0x1560 cursors := CodeAt.sub hc 7 6 (by decide)
  have cp : CodeAt im 0x1578 TreeT.Scatter.code := CodeAt.sub hc 13 9 (by decide)
  have endAt : CodeAt im 0x159c advance := CodeAt.sub hc 22 3 (by decide)
  obtain ⟨a,sa,ap,ra,len,count,coset,table,ar,am⟩ :=
    call_ntt call (h.pc.trans (if_neg (by omega))) h.base h.idx
  have load : Ntt.Prep.Loaded ro a := Ntt.Prep.loaded_of_data addr.aligned
    ((by decide : 0x4e000 ≤ 0x100000).trans addr.above) addr.bound
    (fun i hi => (am _).trans (h.data i (by rwa [Ntt.data_length])))
  obtain ⟨b,ab,bp,br,bm,inp,cur⟩ := Ntt.transform_start_run core (l := 3) X ⟨j,hj⟩
    ap ((ar _ (by decide)).trans h.base) load len count coset table
    (fun i => (h.input i).same am)
  rw [ra] at bp
  have bj : b.getReg .x7 = w j :=
    (br _ (by decide)).trans ((ar _ (by decide)).trans h.idx)
  obtain ⟨u,bu,up,src,stop,dst,ur,um⟩ := copy_base setup bp bj
  obtain ⟨v,uv,vp,vr,vm,copied⟩ := TreeT.Scatter.loop cp 511 up src dst stop
    (by decide) (by unfold offset; omega) (by unfold offset; omega)
    (by unfold MEMORY_BYTES offset; omega)
  obtain ⟨t,vt,tp,tj,tr,tm⟩ := next_coset endAt vp
    ((vr _ (by decide)).trans ((ur _ (by decide)).trans bj)) hj
  have mt : MemEqOutside [(offset j,offset j+24*512)] b t :=
    fun p hp => (tm p).trans ((vm p hp).trans (um p))
  have sub : MemEqOutside [(0x44000,0x4e000)] s b := by
    intro p hp
    refine (bm p ?_).trans (am _)
    change ∀ r ∈ [(0x44000,0x44000+24*329),(0x48000,0x4b000)], p.toNat < r.1 ∨ r.2 ≤ p.toNat
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at hp ⊢
    omega
  have frame : MemEqOutside scratch s t := by
    intro p hp
    refine (mt p ?_).trans (sub p ?_) <;>
      simp only [scratch,offset,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at hp ⊢ <;>
      omega
  have keep : ∀ r ∈ [Reg.x2,Reg.x8], t.getReg r = s.getReg r := by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · rw [tr,vr,ur,br,ar] <;> decide
    · obtain rfl := List.mem_singleton.mp hr
      rw [tr,vr,ur,br,ar] <;> decide
  refine ⟨t,_,((((sa.trans ab).trans bu).trans uv).trans vt).of_eq rfl ?_,frame,
    tp,(keep _ (by decide)).trans h.sp,tj,(keep _ (by decide)).trans h.base,?_,?_,?_⟩
  · change 7 + Ntt.transformCycles 3 j + 9 + 9*512 + 3 = _
    omega
  · apply addr.keep h.data
    intro p hp
    apply frame
    have := addr.above
    simp [scratch,offset]; omega
  · intro i
    apply (inp i).keep
    intro hi
    change i < 329 at hi
    apply Ntt.cell_preserved (by unfold Ntt.Prep.coef coefBase MEMORY_BYTES; omega) mt
    simp only [List.forall_mem_singleton,Ntt.Prep.coef,coefBase,offset]; omega
  · apply next_starts hj h.starts (u := b) _ cur mt
    · intro i hi
      have c := copied i hi
      simp only [Ntt.cell,tm,um] at c ⊢
      exact c
    · intro p hp
      apply sub
      simp only [List.forall_mem_singleton]; omega


/-- The first coset loads canonical coefficients. Each later one twists
the saved limbs once more before the DIT pass. -/
def elapsed : Nat → Nat
  | 0 => 0
  | n+1 => elapsed n + ((if n = 0 then 348358 else 393431)+4627)

private theorem cost_succ (n : Nat) : elapsed n + (Ntt.transformCycles 3 n + 4627) = elapsed (n+1) := by
  have h : Ntt.transformCycles 3 n = (if n = 0 then 348358 else 393431) := Ntt.transform_cycles 3 n
  exact congrArg (fun c => elapsed n + (c+4627)) h

theorem cosets_run (core : CodeAt im 0x1004 Ntt.code) (hc : CodeAt im 0x1544 driver)
    (addr : Table ro) (init : State ro X 0 s) (n : Nat) (hn : n ≤ 18) :
    ∃ t k, Steps im s k (elapsed n) t ∧ MemEqOutside scratch s t ∧ State ro X n t := by
  induction n with
  | zero => exact ⟨s,0,Steps.refl _,fun _ _ => rfl,init⟩
  | succ n ih =>
    obtain ⟨u,k,su,um,st⟩ := ih (by omega)
    obtain ⟨t,m,ut,tm,next⟩ := coset_run core hc addr hn st
    refine ⟨t,k+m,(su.trans ut).of_eq rfl ?_,fun p hp => (tm p hp).trans (um p hp),next⟩
    exact cost_succ n

private theorem first_digit {n i : Nat} (h : CoefficientsAt s 0 (coefsOf n X))
    (hi : i < n) : CoefficientAt s i (digits CosetNTT.P n X ⟨i,hi⟩).val := by
  rw [CosetNTT.coefsOf_eq] at h
  have hc := h i (by rw [List.length_ofFn]; exact hi)
  rw [Nat.zero_add,List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hi),List.getElem_ofFn] at hc
  exact hc

theorem first_input (h : CoefficientsAt s 0 (coefsOf (htCoefs 3) X)) :
    inputs X 0 s := by
  intro i hi
  rw [if_pos rfl]
  exact first_digit h hi

def beginCode : List (BitVec 32) := [0x00003437#32,0x00140413#32,0x00000913#32,0x0a600993#32]
def resetCode : List (BitVec 32) := [0x00010413#32,0x00000393#32]
def startCode := beginCode ++ prfCode ++ conversionCode 3 ++ resetCode ++ driver

shrincs_block beginBlock := symRun {} beginCode 0x13dc#64 4
shrincs_block resetBlock := symRun {} resetCode 0x153c#64 2

theorem begin_run (hc : CodeAt im 0x13dc beginCode) (pc : s.pc = 0x13dc) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = 0x13ec ∧ t.getReg .x8 = prfHeader 3 0 ∧
      t.getReg .x18 = 0 ∧ t.getReg .x19 = w (prfCalls 3) ∧
      t.getReg .x2 = s.getReg .x2 ∧ ∀ a, t.getMem a = s.getMem a :=
  ⟨_,symRun_sound beginBlock hc s pc trivial,rfl,rfl,rfl,rfl,rfl,SymState.memEq_of_nil rfl s _⟩

theorem reset_run (hc : CodeAt im 0x153c resetCode) (pc : s.pc = 0x153c)
    (sp : s.getReg .x2 = w ro) (d : DataAt Ntt.data ro s)
    (coeff : CoefficientsAt s 0 (coefsOf (htCoefs 3) X)) :
    ∃ t, Steps im s 2 2 t ∧ (∀ a, t.getMem a = s.getMem a) ∧ State ro X 0 t := by
  have run := symRun_sound resetBlock hc s pc trivial
  have mem := SymState.memEq_of_nil (st := resetBlock.res.st) rfl s (resetBlock.res.pc.eval s)
  refine ⟨_,run,mem,rfl,sp,rfl,?_,fun i hi => (mem _).trans (d i hi),
    fun i => (first_input coeff i).same mem,StartsAt.empty⟩
  exact sp


abbrev startFrame : List (Nat × Nat) :=
  [(0x1000,0x1040),(0x40000,0x4e000),(0x50000,offset 18)]

private theorem ordinary_bound {k c : Nat} (run : Steps im s k c t) : k ≤ c := by
  induction run with
  | refl => exact le_rfl
  | @step _ _ _ i _ _ _ _ _ ih =>
    have h : 1 ≤ instructionCycles i := by unfold instructionCycles; split <;> decide
    omega

/-- After the PRF the remainder of the start matrix uses no oracle calls. -/
theorem convert_cosets (core : CodeAt im 0x1004 Ntt.code)
    (conv : CodeAt im 0x1448 (conversionCode 3))
    (reset : CodeAt im 0x153c resetCode) (body : CodeAt im 0x1544 driver)
    (addr : Table ro) (sp : s.getReg .x2 = w ro) (d : DataAt Ntt.data ro s)
    (pc : s.pc = 0x1448) {as : List (BitVec 256)}
    (answers : PrfAnswers s 0 as) (len : as.length = prfCalls 3) :
    ∃ t n, Steps im s n 17294637 t ∧ MemEqOutside startFrame s t ∧
      State ro (S2795.joinAns as) 18 t := by
  obtain ⟨a,sa,ap,ar,coeff,am⟩ := answers.convert_run 3 conv pc len
  have raw : MemEqOutside [(0x40000,0x48000)] s a := by
    intro p hp
    apply am
    change ∀ r ∈ [(0x40000,0x44000),(0x44000,0x44000+24*329)], p.toNat < r.1 ∨ r.2 ≤ p.toNat
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at hp ⊢
    omega
  have d' := addr.keep d (t := a) fun p hp => raw p (by
    simp only [List.forall_mem_singleton]; have := addr.above; omega)
  obtain ⟨b,ab,bm,init⟩ := reset_run reset ap ((ar _ (by decide)).trans sp) d' coeff
  obtain ⟨t,n,bt,tm,st⟩ := cosets_run core body addr init 18 le_rfl
  refine ⟨t,_,((sa.trans ab).trans bt).of_eq rfl ?_,?_,st⟩
  · rw [conversion_cycles]
    rfl
  · intro p hp
    rw [tm p,bm,raw p] <;>
      simp only [startFrame,scratch,List.forall_mem_cons,List.not_mem_nil,false_implies,
        implies_true,and_true] at hp ⊢ <;> omega

abbrev charged (n : Nat) : ExecCost :=
  ((ExecCost.mk 4 4 0 0).add ((ExecCost.mk 17 17 0 0).add (prfCost (prfCalls 3)))).add
    ⟨n,17294637,0,0⟩

private theorem charged_eq (n : Nat) :
    (charged n).cycles = 17317068 ∧ (charged n).blocks = 166 ∧ (charged n).calls = 166 := by
  simp only [charged,ExecCost.add,prfCost]
  exact ⟨rfl,rfl,rfl⟩

/-- The keygen launch through the last scatter, including every coefficient
query. The stack pointer remains at the first word of the data section. -/
theorem starts_run (core : CodeAt im 0x1004 Ntt.code)
    (hc : CodeAt im 0x13dc startCode) (addr : Table ro)
    (d : DataAt Ntt.data ro s) (pc : s.pc = 0x13dc) (sp : s.getReg .x2 = w ro)
    (seed : BitVec 128) (lo : s.getMem 16 = seed.extractLsb' 0 64)
    (hi : s.getMem 24 = seed.extractLsb' 64 64) :
    SimRun im s (htCoefM seed 3 0) (4+(17+6*prfCalls 3)+17294637) fun t cs c =>
      t.pc = 0x15a8 ∧ t.getReg .x2 = w ro ∧ MemEqOutside startFrame s t ∧
      (∃ X, cs = coefsOf (htCoefs 3) X ∧ StartsAt 3 X 18 t) ∧
      c.cycles = 17317068 ∧ c.blocks = 166 ∧ c.calls = 166 := by
  obtain ⟨pre,body⟩ := Fold91.split_code hc
  obtain ⟨pre,reset⟩ := Fold91.split_code pre
  obtain ⟨pre,conv⟩ := Fold91.split_code pre
  obtain ⟨first,prf⟩ := Fold91.split_code pre
  obtain ⟨a,sa,ap,header,tree,num,asp,am⟩ := begin_run first pc
  have conv' : CodeAt im 0x1448 (conversionCode 3) := conv
  have reset' : CodeAt im 0x153c resetCode := reset
  have body' : CodeAt im 0x1544 driver := body
  have main := prf_run (entry := 0x13ec) prf 3 0 seed a ap header tree num
    ((am _).trans lo) ((am _).trans hi)
  refine SimRun.then_steps_var (M := 17294637) (SimRun.steps_then sa main) ?_
  rintro b cs c ⟨c',⟨bp,br,⟨as,len,ans,csEq⟩,bm,costEq⟩,_,totalEq⟩ _
  have f : MemEqOutside startFrame s b := by
    intro p hp
    refine (bm p ?_).trans (am _)
    change ∀ r ∈ [(0x1000,0x1040),(0x40000,0x40000+32*166)], p.toNat < r.1 ∨ r.2 ≤ p.toNat
    simp only [startFrame,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at hp ⊢
    omega
  have data := addr.keep d (t := b) fun p hp => f p (by
    simp [startFrame,offset]; have := addr.above; omega)
  obtain ⟨t,n,bt,tm,st⟩ := convert_cosets core conv' reset' body' addr
    ((br _ (by decide)).trans (asp.trans sp)) data bp ans len
  rw [totalEq,costEq]
  exact ⟨n,17294637,t,ordinary_bound bt,bt,st.pc,st.sp,fun p hp => (tm p hp).trans (f p hp),
    ⟨S2795.joinAns as,csEq,st.starts⟩,charged_eq n⟩

end ShrincsGolfCandidate.S2769.Machine.Survive.Keygen
