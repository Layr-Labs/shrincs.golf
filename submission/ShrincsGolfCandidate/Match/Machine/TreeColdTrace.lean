import ShrincsGolfCandidate.Match.Machine.TreeCold1

set_option Elab.async false

/-!
# Cold-guest active leaf (`TreeColdTrace.lean`)

PR 898's `TreeT.Trace` (`TreeLeaf.lean`) as cold guest code: the active leaf of a layer `l < 3` runs every chain
state through `SG_trace`, which hashes one step at a time and saves each state in the row `row l c` of the
active area (`activeBase l`). Ours runs `ht_leaf` and `SG_trace` in the VM (`ColdSteps` / `GuestRun`), and
`run_fold` natively (`hyb_run_fold`).

- `TraceD`: the `SG_trace` code facts unit D proves once the image holds 898's words (`codeAt_SG_trace`, cold range).
- `active_chain`: one chain from `ht_leaf` word 40 (after `poly_at` and the header) to word 70.
-/

namespace ShrincsGolfCandidate.S2769.Machine.TreeCold.Trace

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Scheme.Fold
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM)
open ShrincsGolfCandidate.S2769.Fold (foldA foldM FoldOK)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm
open ShrincsGolfCandidate.S2769.Machine.HybridSafe ShrincsGolfCandidate.S2769.Machine.SgNatWrap
open ShrincsGolfCandidate.S2769.Machine.Open3
open FtsOwn

set_option maxRecDepth 8000
set_option maxHeartbeats 1300000
set_option linter.unusedSimpArgs false

/-- The `SG_trace` facts that need unit D's image (898's words at `SG_PC_trace`, slots in `coldSlot`). -/
structure TraceD : Prop where
  code : CodeAt signImage SG_PC_trace CODE_SG_trace
  cold : coldRangeBool SG_PC_trace 61 = true

abbrev pc (j : Nat) : Word := SG_PC_trace + W (4*j)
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

theorem trace_len : CODE_SG_trace.length = 61 := by decide

theorem coldAt (hD : TraceD) {j n : Nat} (h : j + n ≤ 61) :
    ∀ i < (block j n).length, ColdPC (pc j + BitVec.ofNat 64 (4 * i)) := by
  intro i hi
  have hi' : i < n := by simp only [block, List.length_take, List.length_drop] at hi; omega
  have := coldRangeBool_spec hD.cold (j + i) (by omega)
  have e : SG_PC_trace + BitVec.ofNat 64 (4 * (j + i)) = pc j + BitVec.ofNat 64 (4 * i) := by
    rw [show 4 * (j + i) = 4 * j + 4 * i by omega, BitVec.ofNat_add, pc, W, BitVec.add_assoc]
  rwa [e] at this

theorem atBlock (hD : TraceD) (j n : Nat) (h : j + n ≤ 61) : CodeAt signImage (pc j) (block j n) :=
  CodeAt.sub hD.code j n (by rw [trace_len]; exact h)

/-- One straight-line block of `SG_trace` as cold guest steps. -/
theorem trStep (hD : TraceD) {cfg : Config} {j n : Nat} {r : Result} (b : symRun cfg (block j n) (pc j) 30 = some r)
    (len : j + n ≤ 61) (s : MachineState) (hp : s.pc = pc j) (h : r.obligsSafe s)
    (hc : symRunConstSafe cfg (block j n) (pc j) 30 SymState.init = true := by decide) :
    ColdSteps s r.steps r.cycles (r.toState s) :=
  symRun_psteps_sound b (atBlock hD j n len) (coldAt hD len) s hp h hc

open Lean.Parser.Tactic in
macro "trc_ev" "[" ts:simpLemma,* "]" : tactic =>
  `(tactic| simp only [Result.toState_getReg, Result.toState_getMem, Result.toState_pc, RegFile.get,
    E.eval, BinOp.eval, CmpOp.eval, memEval, Addr.eval, Result.obligsSafe, Oblig.allSafe, Oblig.holdsSafe, $ts,*])

theorem gmap {α β : Type} {s : MachineState} {p : OracleComp HashSpec α}
    {K B : Nat} {P : MachineState → α → Prop} (f : α → β)
    (h : GuestRun s p K B P) :
    GuestRun s (f <$> p) K B (fun t b => ∃ a, P t a ∧ b = f a) := fun h0 hm0 =>
  ((h h0 hm0).map f).conseq le_rfl fun _ _ _ ⟨a, ⟨g', hm', hp, hcy, hbl⟩, hfa⟩ _ =>
    ⟨g', hm', ⟨a, hp, hfa⟩, hcy, hbl⟩

theorem ginv {α : Type} {s : MachineState} {p : OracleComp HashSpec α}
    {K B : Nat} {P : MachineState → α → Prop} {Q : α → Prop}
    (h : GuestRun s p K B P) (hq : PathInv Q p) :
    GuestRun s p K B (fun t a => P t a ∧ Q a) := fun h0 hm0 =>
  ((h h0 hm0).inv hq).conseq le_rfl fun _ _ _ ⟨⟨g', hm', hp, hcy, hbl⟩, ha⟩ _ =>
    ⟨g', hm', ⟨hp, ha⟩, hcy, hbl⟩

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

theorem finishHash (hD : TraceD) (a : BitVec 256) (hn : st+n+1 < 128) (hp : s.pc = pc 45)
    (h : Core s l tree lf c st (n+1) x es)
    (hw0 : s.getMem ADDR_HOUT = a.extractLsb' 0 64)
    (hw1 : s.getMem (ADDR_HOUT + 8#64) = a.extractLsb' 64 64)
    (hw2 : s.getMem (ADDR_HOUT + 16#64) = a.extractLsb' 128 64) :
    ∃ t, ColdSteps s afterHash.res.steps afterHash.res.cycles t ∧ t.pc = pc 22 ∧
      Core t l tree lf c (st+1) n (chainNodeOf a) es ∧
      RegsPreserved leafClob s t ∧ ∀ z, t.getMem z = s.getMem z := by
  have run := trStep hD afterHash (by decide) s hp (by
    trc_ev [afterHash.res,h.h12,ADDR_HOUT]; decide)
  have r : RegsPreserved [.x6,.x13,.x16,.x28,.x29,.x30] s (afterHash.res.toState s) := SymState.regsPreserved rfl _ _
  have m : ∀ z, (afterHash.res.toState s).getMem z = s.getMem z := SymState.memEq_of_nil rfl _ _
  refine ⟨_,run,rfl,⟨(r _ (by decide)).trans h.h5,(r _ (by decide)).trans h.h7,
    (r _ (by decide)).trans h.h11,(r _ (by decide)).trans h.h12,?_,(r _ (by decide)).trans h.h14,
    (r _ (by decide)).trans h.h15,?_,(r _ (by decide)).trans h.h17,⟨?_,?_,?_⟩,
    fun p hp => (h.blk p hp).frame fun z _ => m _⟩,r.mono (by decide),m⟩
  all_goals trc_ev [afterHash.res,h.h12,h.h13,h.h14,h.h16,h.h7,hw0,hw1,hw2]
  · exact packHdr0_add_step _ _ _ _ _ (by omega)
  · exact bv_add_neg_one (by omega)
  · exact (chainNodeOf_parts a).1.symm
  · exact (chainNodeOf_parts a).2.1.symm
  · exact (chainNodeOf_parts a).2.2.symm

def query (l tree lf c st : Nat) (x : Node) (es : List Node) :=
  wireFold l tree lf c st x (pairOf (inputs l c es) (idx l c st))

theorem query_blocks (l tree lf c st : Nat) (x : Node) (es : List Node) : (query l tree lf c st x es).blocks = 1 := by
  unfold query wireFold wireCircuit
  exact mkQuery_blocks _ _ _

/-- Seven words of pair setup, the cold `HASH` ECALL, and the twelve words after it. -/
theorem hashStep (hD : TraceD) (hl : l < 3) (hn : st+n+1 < 128) (hp0 : s.pc = pc 37)
    (h : Core s l tree lf c st (n+1) x es)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 (pairA (idx l c st) + 8)) :
    GuestRun s (hQuery (query l tree lf c st x es)) 900 1 fun t ans =>
      Core t l tree lf c (st+1) n (chainNodeOf ans) es ∧ t.pc = pc 22 ∧
      RegsPreserved leafClob s t ∧ MemEqOutside scratch s t := by
  obtain ⟨hp8,hm,-⟩ := limits hl c st
  have hB := h.blk _ hp8
  have hblk := query_blocks l tree lf c st x es
  unfold query at hblk ⊢
  generalize hP : pairOf (inputs l c es) (idx l c st) = P at hblk ⊢
  have hp : idx l c st < 10 := by omega
  have hst1 := trStep hD pre (by decide) s hp0 (by
    trc_ev [pre.res,h10,pairA]
    generalize idx l c st = p at hp
    clear * - hp
    interval_cases p <;> decide)
  set u := pre.res.toState s with hu
  have hupc : u.pc = pc 44 := rfl
  have hur : RegsPreserved [.x6, .x31] s u := SymState.regsPreserved rfl s _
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
  have hf : fetch signImage u = some (.base .ECALL) := by
    rw [CodeAt.fetch_at hD.code 44 0x00000073#32 rfl u hupc, decode_ecall]
  have u10 : u.getReg .x10 = BitVec.ofNat 64 (pairA (idx l c st) + 8) := by rw [hur .x10 (by decide), h10]
  have u11 : u.getReg .x11 = 64#64 := by rw [hur .x11 (by decide), h.h11]
  have u12 : u.getReg .x12 = ADDR_HOUT := by rw [hur .x12 (by decide), h.h12]
  have eN : (BitVec.ofNat 64 (pairA (idx l c st) + 8)).toNat = pairA (idx l c st) + 8 := bv_ofNat_toNat_of_lt (by simp only [pairA]; omega)
  have hv : hashArgumentsValid u = true :=
    hashArgumentsValid_of u _ ADDR_HOUT 1 u10 u11 u12 le_rfl (by rw [eN]; simp only [pairA]; omega) (by rw [eN]; simp only [pairA, MEMORY_BYTES]; omega) (by decide) (by decide)
  have hsafe : SafeHash u := by
    have e64 : (64#64 : Word).toNat = 64 := rfl
    refine ⟨Or.inl ?_, Or.inl ?_⟩
    · rw [u10, u11, eN, e64]; simp only [pairA, VM_LO]; omega
    · rw [u12]; decide
  have hcold : ColdPC u.pc := by
    have := coldAt hD (j := 44) (n := 1) (by decide) 0 (by decide)
    rw [hupc]; simpa using this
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
  have hG : GuestRun u (hQuery (wireFold l tree lf c st x P)) 26 1 (fun u4 ans => u4 = writeHash u ans) :=
    (HybRun.of_hash hf (by rw [hur .x5 (by decide), h.h5]) hv hsafe hcold hq).conseq le_rfl
      fun u4 ans c ⟨h1, _, h3, h4, _⟩ _ => ⟨h1, by rw [h4]; omega, by rw [h4, hblk]⟩
  refine (GuestRun.steps hst1 (by decide) (GuestRun.bind hG (K' := 30 * afterHash.res.cycles) (B' := 0)
    fun u4 ans hu4 => ?_)).mono (by decide) le_rfl fun _ _ h => h
  subst hu4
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
  obtain ⟨t,hst2,hpt,hL,hrt,hmt⟩ := finishHash hD ans hn (by rw [writeHash_pc,hupc]; rfl) H hw.1 hw.2.1 hw.2.2.1
  refine (GuestRun.steps hst2 (by decide) (GuestRun.ret ⟨hL, hpt, ?_, fun a ha => ?_⟩)).mono (by omega) le_rfl fun _ _ h => h
  · exact hur.trans ((writeHash_regsPreserved leafClob u ans).trans hrt (fun _ h => h) (fun _ h => h)) (by decide) (fun _ h => h)
  · have h1 := ha (0x1000, 0x1060) (by simp)
    rw [hmt, hwo a (by omega), hmo a ha]

theorem select (hD : TraceD) (hl : l < 3) (hc : c < htL l) (hn : st+(n+1) = htW l - 1)
    (hp : s.pc = pc 27) (h : Core s l tree lf c st (n+1) x es) :
    ∃ t k cy, k ≤ cy ∧ cy ≤ 16 ∧ ColdSteps s k cy t ∧ t.pc = pc 37 ∧
      t.getReg .x10 = W (pairA (idx l c st) + 8) ∧ RegsPreserved [.x6,.x10,.x31] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨_,_,hm,hu⟩ := limits hl c st
  obtain ⟨_,_,_,hw,ha,-⟩ := TreeT.htL_bd (show l < 4 by omega)
  have run := trStep hD sel (by decide) s hp (by simp [sel.res,Result.obligsSafe,Oblig.allSafe])
  let u := sel.res.toState s
  have r : RegsPreserved [.x6,.x10,.x31] s u := SymState.regsPreserved rfl _ _
  have m : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl _ _
  by_cases h0 : c < foldA l
  · refine ⟨u,4,4,le_rfl,by decide,run,?_,?_,r,m⟩
    · simp only [u]; trc_ev [sel.res,h.h17,h0,if_true]; rfl
    · rw [idx,if_pos h0]; rfl
  have ne : W (foldM l) ≠ 0#64 := by
    intro e
    have := congrArg BitVec.toNat e
    simp [W,BitVec.toNat_ofNat] at this
    omega
  have pu : u.pc = pc 31 := by
    simp only [u]; trc_ev [sel.res,h.h17,if_neg h0,beq_iff_eq,ne,if_false]; rfl
  have q := trStep hD index (by decide) u pu (by simp [index.res,Result.obligsSafe,Oblig.allSafe])
  have rr : RegsPreserved [.x6,.x10,.x31] u (index.res.toState u) := SymState.regsPreserved rfl _ _
  have mm : ∀ a, (index.res.toState u).getMem a = u.getMem a := SymState.memEq_of_nil rfl _ _
  refine ⟨_,10,16,by decide,le_rfl,run.trans q,rfl,?_,r.trans rr (fun _ z => z) (fun _ z => z),fun a => (mm a).trans (m a)⟩
  have u31 : u.getReg .x31 = 13832#64 := rfl
  trc_ev [index.res,u31,r .x15 (by decide),r .x16 (by decide),r .x17 (by decide),h.h15,h.h16,h.h17,if_neg h0,W]
  rw [← BitVec.ofNat_add,← Nat.add_assoc,bv_add_neg_one (by omega),VfCommonHelpers.rv64_remu_ofNat _ _ (by omega) (by omega) (by omega)]
  rw [idx,if_neg h0,foldIx,show htW l - 2 - st = n by omega]
  generalize he : (3 * (c - foldA l) + n) % foldM l = z
  have hz : z < 10 := by rw [← he]; exact (Nat.mod_lt _ (by omega)).trans_le hu
  clear * - hz
  interval_cases z <;> decide

theorem store (hD : TraceD) (hl : l < 3) (hn : n < 128) (hp : s.pc = pc 22) (h : Core s l tree lf c st n x es)
    (ptr : s.getReg .x1 = W d) (lo : 0x620000 ≤ d) (hi : d + 32 ≤ 0x640000) (al : d % 8 = 0) :
    ∃ t, ColdSteps s 5 5 t ∧ t.pc = (if n = 0 then pc 57 else pc 27) ∧
      Core t l tree lf c st n x es ∧ t.getReg .x1 = W (d+32) ∧ RegsPreserved callerClob s t ∧
      MemEqOutside [(d,d+32)] s t ∧ NodeAt t (W d) x := by
  have run := trStep hD save (by decide) s hp (by
    trc_ev [save.res,ptr,W,bv_ofNat_add]
    refine ⟨?_, ?_, ?_⟩ <;> exact safe8 (by omega) (by omega) (Or.inl (by omega)))
  let t := save.res.toState s
  have r : RegsPreserved [.x1] s t := SymState.regsPreserved rfl _ _
  have m : MemEqOutside [(d,d+32)] s t := by
    apply SymState.memEqOutside s _
    intro kv hk a ha
    simp only [save.res,List.mem_cons,List.not_mem_nil,or_false] at hk
    have e := ha _ List.mem_cons_self
    rcases hk with rfl|rfl|rfl <;> simp only [Addr.eval,E.eval,ptr,W] <;> rintro rfl <;> natw at e <;> omega
  refine ⟨t,run,?_,h.frame (r.mono (by decide)) (fun a h1 h2 => m a (by simp; omega)) hl,?_,r.mono (by decide),m,?_,?_,?_⟩
  · simp only [t]; trc_ev [save.res,h.h16,beq_iff_eq]
    by_cases h0 : n = 0
    · subst n; rfl
    · have ne : W n ≠ 0#64 := by
        intro e
        have := congrArg BitVec.toNat e
        simp [W,BitVec.toNat_ofNat] at this
        omega
      rw [if_neg h0,if_neg ne]; rfl
  · simp only [t]; trc_ev [save.res,ptr,W,BitVec.ofNat_add]
  all_goals simp only [t]; trc_ev [save.res,ptr,h.node.1,h.node.2.1,h.node.2.2,W]; memw

theorem exitLoop (hD : TraceD) (hp : s.pc = pc 57) (h : NodeRegs s .x28 .x29 .x30 x) :
    ∃ t, ColdSteps s 4 4 t ∧ t.pc = SG_PC_ht_leaf + W (4*70) ∧ NodeRegs t .x10 .x11 .x12 x ∧
      RegsPreserved callerClob s t ∧ ∀ a, t.getMem a = s.getMem a :=
  ⟨_,trStep hD leave (by decide) s hp (by simp [leave.res,Result.obligsSafe,Oblig.allSafe]),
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
    TreeT.runM l tree lf c es st 1 x = hQuery (query l tree lf c st x es) >>= fun a => pure (chainNodeOf a) := by
  rw [TreeT.runM]
  split_ifs with h
  · rw [queryLow _ _ _ _ _ _ _ h, htChainM]; rfl
  · rw [query,inputs,idx,if_neg h,if_neg h,foldChainM]; rfl

abbrev area (d n : Nat) := [(0x1000,0x1060),(0x3600,0x38d0),(d,d+32*(n+1))]

structure SavedRow (s : MachineState) (d n : Nat) (xs : List Node) : Prop where
  len : xs.length = n+1
  mem : ∀ j ≤ n, NodeAt s (W (d+32*j)) (xs.getD j 0)

theorem one (hD : TraceD) (hl : l < 3) (hc : c < htL l) (hn : st+(n+1) = htW l - 1)
    (hp : s.pc = pc 22) (h : Core s l tree lf c st (n+1) x es) (ptr : s.getReg .x1 = W d)
    (lo : 0x620000 ≤ d) (hi : d + 32 ≤ 0x640000) (al : d % 8 = 0) :
    GuestRun s (hQuery (query l tree lf c st x es)) 1600 1 fun t a =>
      t.pc = pc 22 ∧ Core t l tree lf c (st+1) n (chainNodeOf a) es ∧ t.getReg .x1 = W (d+32) ∧
      RegsPreserved callerClob s t ∧ MemEqOutside (area d 0) s t ∧ NodeAt t (W d) x := by
  have hw := (TreeT.htL_bd (show l < 4 by omega)).2.2.2.1
  obtain ⟨u,a,p,r,ptr',ru,mu,nd⟩ := store hD hl (by omega) hp h ptr lo hi al
  rw [if_neg (by omega)] at p
  obtain ⟨v,j,cy,hj,hcy,b,q,g,rv,mv⟩ := select hD hl hc hn p r
  have V := r.frame (rv.mono (by decide)) (fun z _ _ => mv z) hl
  refine (GuestRun.steps (a.trans b) (by omega) (hashStep hD hl (by omega) q V g)).mono (by omega) le_rfl ?_
  rintro t y ⟨H,pc',rt,mt⟩
  refine ⟨pc',H,(rt _ (by decide)).trans ((rv _ (by decide)).trans ptr'),
    (ru.trans rv (fun _ z => z) (by decide)).trans rt (fun _ z => z) (by decide),fun z hz => ?_,?_⟩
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

theorem loop (hD : TraceD) (hl : l < 3) (hc : c < htL l) :
    ∀ n st d x s, st+n = htW l - 1 → s.pc = pc 22 → Core s l tree lf c st n x es →
    s.getReg .x1 = W d → 0x620000 ≤ d → d + 32*(n+1) ≤ 0x640000 → d % 8 = 0 →
    GuestRun s (traceM (TreeT.runM l tree lf c es) true n st x) (1600 * n + 300) n fun t y =>
      t.pc = SG_PC_ht_leaf + W (4*70) ∧ NodeRegs t .x10 .x11 .x12 y.1 ∧
      RegsPreserved callerClob s t ∧ MemEqOutside (area d n) s t ∧ SavedRow t d n y.2 ∧
      Bank t l tree c es ∧ (0 < n ∨ InChain x → InChain y.1) := by
  intro n
  induction n with
  | zero =>
    intro st d x s _ hp h ptr lo hi al
    obtain ⟨u,a,p,r,_,ru,mu,nd⟩ := store hD hl (by decide) hp h ptr lo hi al
    obtain ⟨t,b,pt,nt,rt,mt⟩ := exitLoop hD (show u.pc = pc 57 from p) r.node
    rw [traceM]
    refine (GuestRun.steps (a.trans b) (by decide) (GuestRun.ret (a := (x, [x])) ?_)).mono (by decide) le_rfl fun _ _ h => h
    refine ⟨pt,nt,ru.trans rt (fun _ z => z) (fun _ z => z),fun z hz => ?_,⟨rfl,fun j hj => ?_⟩,
      fun p hp => (r.blk p hp).frame fun _ _ => mt _,fun h => h.resolve_left (by omega)⟩
    · simp [area] at hz
      rw [mt,mu z (by simp; omega)]
    · obtain rfl : j = 0 := by omega
      exact nd.of_memEqOutside (ranges := []) (fun z _ => mt z) (by simp) (by simp) (by simp)
  | succ n ih =>
    intro st d x s hn hp h ptr lo hi al
    rw [traceM,single,bind_assoc]
    simp only [pure_bind, if_true]
    refine (GuestRun.bind (one hD hl hc hn hp h ptr lo (by omega) al) (K' := 1600 * n + 300) (B' := n) ?_).mono
      (by rw [Nat.mul_add, Nat.mul_one]; omega) (by omega) fun _ _ h => h
    rintro u a ⟨pu,H,pt,ru,mu,nd⟩
    have rest := ih (st+1) (d+32) (chainNodeOf a) u (by omega) pu H pt (by omega) (by omega) (by omega)
    have mapped := gmap (fun y => (y.1,x::y.2)) rest
    rw [map_eq_bind_pure_comp] at mapped
    refine mapped.mono le_rfl le_rfl ?_
    rintro t _ ⟨y,⟨p,nd',rt,mt,row,bank,inc⟩,rfl⟩
    refine ⟨p,nd',ru.trans rt (fun _ z => z) (fun _ z => z),fun z hz => ?_,⟨by simp [row.len],fun j hj => ?_⟩,
      bank,fun _ => inc (Or.inr (node_in a))⟩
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
abbrev atLeaf (j : Nat) : Word := SG_PC_ht_leaf + W (4*j)
shrincs_block args := symRun {} (part 40 6) (atLeaf 40) 30
shrincs_block resume := symRun {} (part 46 19) (atLeaf 46) 30

theorem lfStep {cfg : Config} {j n : Nat} {r : Result} (b : symRun cfg (part j n) (atLeaf j) 30 = some r)
    (len : j + n ≤ CODE_SG_ht_leaf.length) (s : MachineState) (hp : s.pc = atLeaf j) (h : r.obligsSafe s)
    (hc : symRunConstSafe cfg (part j n) (atLeaf j) 30 SymState.init = true := by decide)
    (hcold : coldRangeBool (atLeaf j) (part j n).length = true := by decide) :
    ColdSteps s r.steps r.cycles (r.toState s) :=
  symRun_cold_sound b (CodeAt.sub codeAt_SG_ht_leaf j n len) s hp h hc hcold

variable {F : Nat} {cb : Word}

/-- Words 40..45: save the header, zero-step arguments, call `run_fold` (native, slot 2711). -/
theorem pass (hp : s.pc = atLeaf 40)
    (h : TreeT.LeafRegs s F l tree lf (sv l) cb c) (h8 : F%8 = 0) (lo : VM_HI ≤ F) (hi : F+128 ≤ 2^24) :
    ∃ t, ColdSteps s 6 6 t ∧ t.pc = SG_PC_run_fold ∧ t.getReg .x1 = atLeaf 46 ∧
      RegsPreserved [.x1,.x14,.x15,.x16,.x17] s t ∧ MemEqOutside [(F+104,F+128)] s t ∧
      t.getReg .x14 = W tree ∧ t.getReg .x15 = 0#64 ∧ t.getReg .x16 = 0#64 ∧ t.getReg .x17 = 0#64 ∧
      t.getMem (W (F+104)) = s.getReg .x13 := by
  refine ⟨_,lfStep args (by decide) s hp ?_,rfl,rfl,SymState.regsPreserved rfl _ _,?_,h.r9,rfl,rfl,rfl,?_⟩
  · trc_ev [args.res,h.r2,W,bv_ofNat_add]
    exact safe8 (by omega) (by omega) (Or.inr (by unfold VM_HI at lo; omega))
  · apply SymState.memEqOutside s _
    intro kv hk a ha
    simp only [args.res,List.mem_singleton] at hk
    have e := ha _ List.mem_cons_self
    rcases hk with rfl
    simp only [Addr.eval,E.eval,h.r2]
    rintro rfl; natw at e; omega
  · trc_ev [args.res,h.r2,W,BitVec.ofNat_add]; memw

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

/-- Words 46..64: reload the header, the row address, the node registers, jump into `SG_trace`. -/
theorem resumeRun (hl : l < 3) (hc : c < htL l) (hp : s.pc = atLeaf 46)
    (h : TreeT.LeafRegs s F l tree lf (sv l) cb c) (h8 : F%8 = 0) (lo : VM_HI ≤ F) (hi : F+128 ≤ 2^24)
    (hdr : s.getMem (W (F+104)) = packHdr0 0 KIND_F_HT l lf c 0 0)
    (node : NodeRegs s .x10 .x11 .x12 x) (pair : foldA l ≤ c → PairBlk s l tree es) :
    ∃ t, ColdSteps s resume.res.steps resume.res.cycles t ∧ t.pc = pc 0 ∧ RegsPreserved callerClob s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧ Entry t l tree lf c x es := by
  refine ⟨_,lfStep resume (by decide) s hp ?_,rfl,SymState.regsPreserved rfl _ _,SymState.memEq_of_nil rfl _ _,
    ?_,h.r9,?_,h.r20,h.r21,h.r27,rfl,node,pair⟩
  · trc_ev [resume.res,h.r2,W,bv_ofNat_add]
    exact safe8 (by omega) (by omega) (Or.inr (by unfold VM_HI at lo; omega))
  · trc_ev [resume.res,h.r8,h.r27,h.r21]
    exact address hl hc
  · trc_ev [resume.res,h.r2,← BitVec.ofNat_add]
    exact hdr

theorem initRun (hD : TraceD) (hl : l < 3) (hc : c < htL l) (hp : s.pc = pc 0) (h : Entry s l tree lf c x es) :
    ∃ t k, k ≤ 17 ∧ ColdSteps s k k t ∧ t.pc = pc 22 ∧ RegsPreserved leafClob s t ∧
      MemEqOutside scratch s t ∧ Core t l tree lf c 0 (htW l - 1) x es := by
  have hL := TreeT.htL_bd (show l < 4 by omega)
  have st1 := trStep hD init (by decide) s hp (by simp [init.res,Result.obligsSafe,Oblig.allSafe])
  let u := init.res.toState s
  have r : RegsPreserved leafClob s u := SymState.regsPreserved rfl _ _
  have m : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl _ _
  have a : u.getReg .x6 = W (foldA l) := by
    simp only [u]; trc_ev [init.res,h.len]
    clear * - hl
    interval_cases l <;> decide
  have p : u.pc = if c < foldA l then pc 14 else pc 9 := by
    have eq : (W c).ult (W (foldA l)) = decide (c < foldA l) := by
      rw [VfCommonHelpers.bv_ult_eq,W,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
    have a' : W (htL l) + 18446744073709551613#64 = W (foldA l) := by clear * - hl; interval_cases l <;> decide
    simp only [u]; trc_ev [init.res,h.len,h.chain,a',eq]
    by_cases h0 : c < foldA l <;> simp only [h0,decide_true,decide_false,if_true,if_false,Bool.false_eq_true] <;> rfl
  by_cases h0 : c < foldA l
  · rw [if_pos h0] at p
    have e : u.getReg .x31 = 13832#64 := h.ptr0
    have st2 := trStep hD low (by decide) u p (by trc_ev [low.res,e]; decide)
    have rr : RegsPreserved leafClob u (low.res.toState u) := SymState.regsPreserved rfl _ _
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
      trc_ev [low.res,e,e9]
      exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  · rw [if_neg h0] at p
    have st2 := trStep hD high (by decide) u p (by simp [high.res,Result.obligsSafe,Oblig.allSafe])
    have rr : RegsPreserved leafClob u (high.res.toState u) := SymState.regsPreserved rfl _ _
    have mm : ∀ a, (high.res.toState u).getMem a = u.getMem a := SymState.memEq_of_nil rfl _ _
    refine ⟨_,14,by decide,st1.trans st2,rfl,r.trans rr (fun _ z => z) (fun _ z => z),
      fun z _ => (mm z).trans (m z),rfl,rfl,rfl,rfl,h.hdr,rfl,?_,h.width,?_,h.node,?_⟩
    · have e27 : u.getReg .x27 = W c := h.chain
      trc_ev [high.res,e27,a,W]
      rw [bv_ofNat_sub (by omega) (by omega)]
      have hz : c - foldA l < 3 := by omega
      generalize c - foldA l = z at hz ⊢
      clear * - hz
      interval_cases z <;> decide
    · have e20 : u.getReg .x20 = W (htL l) := h.len
      trc_ev [high.res,e20,if_neg h0]
      clear * - hl
      interval_cases l <;> decide
    · intro j hj
      rw [count,if_neg h0] at hj
      rw [inputs,if_neg h0]
      exact (show PB s tree es j from h.pairs (by omega) j hj).frame fun z _ => (mm _).trans (m _)

abbrev perChain (l tree lf : Nat) (cs : List Nat) (es : List Node) (c : Nat) :=
  traceM (TreeT.runM l tree lf c es) true (htW l - 1) 0 (startOf cs lf c)

/-- Guest budget of one active chain: words 40..64, the zero-step `run_fold`, `SG_trace` entry, the step loop. -/
def Kc (l : Nat) (_c : Nat) : Nat := 2200 + 1600 * (htW l - 1)

/-- One chain of the active leaf, from `ht_leaf` word 40 (after `poly_at` and the header) to word 70: every state is
    saved in row `row l c` of the active area. -/
theorem active_chain (hD : TraceD) (cs : List Nat) (es : List Node) (hl : l < 3) (hc : c < htL l) (hlf : lf < 4096)
    (hp : s.pc = SG_PC_ht_leaf + W (4*40)) (h : TreeT.LeafRegs s F l tree lf (sv l) cb c)
    (h8 : F%8 = 0) (lo : VM_HI + 32 ≤ F) (hi : F+128 ≤ 2^24)
    (node : NodeRegs s .x10 .x11 .x12 (startOf cs lf c)) (hdr : s.getReg .x13 = packHdr0 0 KIND_F_HT l lf c 0 0)
    (pre : TreeT.FoldPre s l tree c es) :
    GuestRun s (perChain l tree lf cs es c) (Kc l c) (htW l - 1) fun t y =>
      t.pc = SG_PC_ht_leaf + W (4*70) ∧ NodeRegs t .x10 .x11 .x12 y.1 ∧ RegsPreserved callerClob s t ∧
      MemEqOutside [(0x1000,0x1060),(0x3600,0x38d0),rowRange l c,(F+104,F+128)] s t ∧
      SavedRow t (row l c) (htW l - 1) y.2 ∧ (foldA l ≤ c → PairBlk t l tree es) ∧ InChain y.1 := by
  obtain ⟨alo,ahi,rlo,rhi,al,ne,lt⟩ := bounds hl hc
  have hw := (TreeT.htL_bd (show l < 4 by omega)).2.2.1
  obtain ⟨v,st2,p2,x1v,r2,m2,g14,g15,g16,g17,g⟩ := pass hp h h8 (by omega) hi
  have V := pre.keep (by omega) (r2 _ (by decide)) m2 (by simp; unfold VM_HI at lo; omega)
  obtain ⟨r,a,b,rt,hr,hb⟩ : ∃ r a b, Rt l c r a b ∧ r ≤ 222 ∧ b ≤ 28 := by
    rcases lt_trichotomy c (foldA l) with q|q|q
    · exact ⟨35,21,23,Or.inl ⟨q,rfl,rfl,rfl⟩,by decide,by decide⟩
    · exact ⟨222,26,28,Or.inr (Or.inl ⟨q,rfl,rfl,rfl⟩),le_rfl,le_rfl⟩
    · exact ⟨47,26,28,Or.inr (Or.inr ⟨q,rfl,rfl,rfl⟩),by decide,le_rfl⟩
  have A : ChainArgs v l tree lf c 0 0 (startOf cs lf c) :=
    ⟨⟨(r2 _ (by decide)).trans node.1,(r2 _ (by decide)).trans node.2.1,(r2 _ (by decide)).trans node.2.2⟩,
     (r2 _ (by decide)).trans hdr,g14,g15,g16,g17⟩
  have z := hyb_run_fold v p2 l tree lf c 0 0 (startOf cs lf c) es rt (by omega) hc (by omega) A V
  have ze : TreeT.runM l tree lf c es 0 0 (startOf cs lf c) = pure (startOf cs lf c) := by
    unfold TreeT.runM; split <;> rfl
  rw [ze] at z
  have Z := ginv z (Q := fun y => y = startOf cs lf c) (by exact rfl)
  have eq : perChain l tree lf cs es c =
      (pure (startOf cs lf c) : OracleComp HashSpec Node) >>= fun _ => perChain l tree lf cs es c := by simp
  rw [eq]
  refine (GuestRun.steps st2 (by decide) (GuestRun.bind Z (K' := 30 * resume.res.cycles + (30 * 17 + (1600 * (htW l - 1) + 300)))
    (B' := htW l - 1) ?_)).mono (by unfold Kc; have : 30 * resume.res.cycles ≤ 900 := by decide
                                    omega) (by omega) fun _ _ h => h
  rintro w _ ⟨⟨p3,n3,⟨_,r3,m3⟩,pairs⟩,rfl⟩
  have p3' : w.pc = atLeaf 46 := p3.trans (by rw [x1v]; decide)
  have R3 : RegsPreserved callerClob s w := r2.trans r3 (by decide) (fun _ z => z)
  have hdr' : w.getMem (W (F+104)) = packHdr0 0 KIND_F_HT l lf c 0 0 := by
    rw [m3 _ (by simp [W]; unfold VM_HI at lo; omega),g,hdr]
  obtain ⟨w1,st4,p4,r4,m4,E⟩ := resumeRun hl hc p3' (h.keep R3) h8 (by omega) hi hdr' n3 pairs
  obtain ⟨w2,j,hj,st5,p5,r5,m5,H⟩ := initRun hD hl hc p4 E
  refine GuestRun.steps st4 (by decide) ?_
  refine (GuestRun.steps st5 le_rfl ((loop hD hl hc _ 0 _ _ w2 (by omega) p5 H ((r5 _ (by decide)).trans E.ptr)
    (by omega) (by omega) al))).mono (by omega) le_rfl ?_
  rintro t y ⟨p6,n6,r6,m6,row6,bank,inc⟩
  refine ⟨p6,n6,((R3.trans r4 (fun _ z => z) (fun _ z => z)).trans r5 (fun _ z => z) (by decide)).trans r6
      (fun _ z => z) (fun _ z => z),fun z hz => ?_,row6,fun hc' => ?_,inc (Or.inl (by omega))⟩
  · simp [rowRange] at hz
    rw [m6 z (by simp [area]; omega),m5 z (by simp [scratch]; omega),m4,m3 z (by simp; omega),m2 z (by simp; omega)]
  · unfold Bank count inputs at bank
    simp only [if_neg (Nat.not_lt.mpr hc')] at bank
    exact bank

/-- Unit D's image (A's layout: `SG_trace` at slot 3891, inside the cold range 3836..4335) discharges the trace facts. -/
theorem traceD : TraceD := ⟨codeAt_SG_trace, by decide⟩

end ShrincsGolfCandidate.S2769.Machine.TreeCold.Trace
