import ShrincsGolfCandidate.S2795.Machine.FtsSignBase
import ShrincsGolfCandidate.S2795.Machine.RepSpecs

/-! # `bgs_sign`: the tree over the round-0 owners, built in place -/

namespace ShrincsGolfCandidate.S2795.Machine.FtsSignP

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs ShrincsGolfCandidate.S2795.Machine.RepSpecs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

shrincs_block bL := symRun {} ((CODE_bgs_sign.drop 66).take 13) 0x25fc#64 40
shrincs_block bS := symRun {} ((CODE_bgs_sign.drop 79).take 2) 0x2630#64 40
shrincs_block bM1 := symRun {} ((CODE_bgs_sign.drop 81).take 14) 0x2638#64 40
shrincs_block bM2 := symRun {} ((CODE_bgs_sign.drop 95).take 1) 0x2670#64 40
shrincs_block bM3 := symRun {} ((CODE_bgs_sign.drop 96).take 7) 0x2674#64 40
shrincs_block bT := symRun {} ((CODE_bgs_sign.drop 103).take 2) 0x2690#64 40

theorem shl_nat (n k : Nat) (hk : k < 64) (h : n * 2 ^ k < 2 ^ 64) : BitVec.ofNat 64 n <<< k = BitVec.ofNat 64 (2 ^ k * n) :=
  (bv_shl_ofNat_eq n k hk h).trans (congrArg _ (Nat.mul_comm _ _))

/-- Three words of a node stored at `a`. -/
theorem node_store {t u : MachineState} {a : Word} {nd : Node} (h0 : t.getMem a = nodeLo0 nd) (h1 : t.getMem (a + 8#64) = nodeLo1 nd)
    (h2 : t.getMem (a + 16#64) = BitVec.ofNat 64 (nodeHiBit nd)) (h : ∀ x, u.getMem x = t.getMem x) : NodeAt u a nd :=
  ⟨(h _).trans h0, (h _).trans h1, (h _).trans h2⟩

/-- Words written at `a`, `a + 8`, `a + 16`, as the symbolic blocks do it. -/
theorem sto3 {s t : MachineState} {a : Nat} {x y z : Word} (ha : a + 24 < 2 ^ 64)
    (h : ∀ b, t.getMem b = if b = BitVec.ofNat 64 a + 16#64 then z else if b = BitVec.ofNat 64 a + 8#64 then y else if b = BitVec.ofNat 64 a then x else s.getMem b) :
    t.getMem (BitVec.ofNat 64 a) = x ∧ t.getMem (BitVec.ofNat 64 a + 8#64) = y ∧ t.getMem (BitVec.ofNat 64 a + 16#64) = z ∧
      MemEqOutside [(a, a + 32)] s t := by
  have e8 : BitVec.ofNat 64 a + 8#64 = BitVec.ofNat 64 (a + 8) := bv_ofNat_add a 8
  have e16 : BitVec.ofNat 64 a + 16#64 = BitVec.ofNat 64 (a + 16) := bv_ofNat_add a 16
  rw [e8, e16] at h ⊢
  have ne : ∀ i j, i < 2 ^ 64 → j < 2 ^ 64 → i ≠ j → BitVec.ofNat 64 i ≠ BitVec.ofNat 64 j := fun i j hi hj hn c => hn (by
    have := congrArg BitVec.toNat c; rwa [bv_ofNat_toNat_of_lt hi, bv_ofNat_toNat_of_lt hj] at this)
  refine ⟨?_, ?_, ?_, fun b hb => ?_⟩
  · rw [h, if_neg (ne _ _ (by omega) (by omega) (by omega)), if_neg (ne _ _ (by omega) (by omega) (by omega)), if_pos rfl]
  · rw [h, if_neg (ne _ _ (by omega) (by omega) (by omega)), if_pos rfl]
  · rw [h, if_pos rfl]
  · have hb := hb _ List.mem_cons_self
    have n0 : b ≠ BitVec.ofNat 64 a := fun c => by
      rw [c, bv_ofNat_toNat_of_lt (by omega)] at hb; simp only at hb; omega
    have ne' : ∀ i, i ≤ 16 → b ≠ BitVec.ofNat 64 (a + i) := fun i hi c => by
      rw [c, bv_ofNat_toNat_of_lt (by omega)] at hb; simp only at hb; omega
    rw [h, if_neg (ne' 16 (by omega)), if_neg (ne' 8 (by omega)), if_neg n0]

theorem hdr_merkle (p k : Nat) (hp : p < 4096) (hk : k < 32) :
    (BitVec.ofNat 64 p <<< 16 ||| 1536#64) ||| BitVec.ofNat 64 k <<< 28 = packHdr0 0 KIND_BGS_MERKLE 0 p k 0 0 := by
  rw [BitVec.or_comm (BitVec.ofNat 64 p <<< 16) 1536#64]
  have h := packHdr0_or_fields 0 KIND_BGS_MERKLE 0 p k 0 (by decide) (by decide) (by decide) hp hk (by decide)
  rw [← h]
  simp [KIND_BGS_MERKLE]

def BufA (fb : Nat) : Prop := fb = 0xa0000 ∨ fb = 0xa8000

/-- One parent: nodes `2 p` and `2 p + 1` of the level go to slot `p`. -/
theorem pairStep (s : MachineState) (hpc : s.pc = 0x2638#64) (fb M k pos p : Nat) (l r : Node) (hfb : BufA fb) (hM : M ≤ 32) (hp : p < M) (hk : k < 32)
    (hpos : pos < 2 ^ 37) (h19 : s.getReg .x19 = BitVec.ofNat 64 p) (h20 : s.getReg .x20 = BitVec.ofNat 64 k) (h21 : s.getReg .x21 = BitVec.ofNat 64 M)
    (h23 : s.getReg .x23 = BitVec.ofNat 64 fb) (h24 : s.getReg .x24 = BitVec.ofNat 64 pos)
    (hl : NodeAt s (BitVec.ofNat 64 (fb + 64 * p)) l) (hr : NodeAt s (BitVec.ofNat 64 (fb + 64 * p + 32)) r) :
    SimRun signImage s (ftsMerkleM pos k p l r) 76 (fun t nd c =>
      t.pc = (if p + 1 < M then 0x2638#64 else 0x2690#64) ∧ t.getReg .x19 = BitVec.ofNat 64 (p + 1) ∧ RegsPreserved (.x19 :: callerClob) s t ∧
      MemEqOutside [(0x1000, 0x1060), (fb + 32 * p, fb + 32 * p + 32)] s t ∧ NodeAt t (BitVec.ofNat 64 (fb + 32 * p)) nd ∧ Cost c 78 2) := by
  have hfb' : fb ≤ 0xa8000 ∧ fb % 8 = 0 ∧ 0xa0000 ≤ fb := by unfold BufA at hfb; omega
  have e : s.getReg .x23 + s.getReg .x19 <<< 6 = BitVec.ofNat 64 (fb + 64 * p) := by
    rw [h23, h19, shl_nat p 6 (by decide) (by omega), bv_ofNat_add]; rfl
  have eo : ∀ j, BitVec.ofNat 64 (fb + 64 * p) + BitVec.ofNat 64 j = BitVec.ofNat 64 (fb + 64 * p + j) := fun j => bv_ofNat_add _ _
  have hb : bM1.res.obligs s := by
    simp only [Result.obligs, bM1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
    change accessValid (s.getReg .x23 + s.getReg .x19 <<< 6 + 48#64) 8 = true ∧ accessValid (s.getReg .x23 + s.getReg .x19 <<< 6 + 40#64) 8 = true ∧
      accessValid (s.getReg .x23 + s.getReg .x19 <<< 6 + 32#64) 8 = true ∧ accessValid (s.getReg .x23 + s.getReg .x19 <<< 6 + 16#64) 8 = true ∧
      accessValid (s.getReg .x23 + s.getReg .x19 <<< 6 + 8#64) 8 = true ∧ accessValid (s.getReg .x23 + s.getReg .x19 <<< 6 + 0#64) 8 = true
    rw [e, eo 48, eo 40, eo 32, eo 16, eo 8, eo 0]
    refine ⟨valid8 ?_ ?_, valid8 ?_ ?_, valid8 ?_ ?_, valid8 ?_ ?_, valid8 ?_ ?_, valid8 ?_ ?_⟩ <;> (try unfold MEMORY_BYTES) <;> omega
  have s1 := symRun_sound bM1 (bsAt 81 14 (by decide)) s hpc hb
  have r1 : RegsPreserved callerClob s (bM1.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : ∀ a, (bM1.res.toState s).getMem a = s.getMem a := fun a => rfl
  have p1 : (bM1.res.toState s).pc = SG_PC_hash_merge_m := rfl
  have a1 : (bM1.res.toState s).getReg .x1 = 0x2670#64 := rfl
  have a10 : (bM1.res.toState s).getReg .x10 = packHdr0 0 KIND_BGS_MERKLE 0 p k 0 0 := by
    rw [← hdr_merkle p k (by omega) hk, ← h19, ← h20]; rfl
  have a11 : (bM1.res.toState s).getReg .x11 = BitVec.ofNat 64 (bgsWord1 pos 0 0) := by
    rw [show bgsWord1 pos 0 0 = pos by unfold bgsWord1; omega]; exact h24
  have ld : ∀ j : Nat, s.getMem (s.getReg .x23 + s.getReg .x19 <<< 6 + BitVec.ofNat 64 j) = s.getMem (BitVec.ofNat 64 (fb + 64 * p + j)) := fun j => by rw [e, eo]
  have a12 : (bM1.res.toState s).getReg .x12 = nodeLo0 l := by
    refine Eq.trans ?_ hl.1; rw [← e]; rfl
  have a13 : (bM1.res.toState s).getReg .x13 = nodeLo1 l := by
    refine Eq.trans ?_ hl.2.1; rw [← e]; rfl
  have a14 : (bM1.res.toState s).getReg .x14 = BitVec.ofNat 64 (nodeHiBit l) := by
    refine Eq.trans ?_ hl.2.2; rw [← e]; rfl
  have a15 : (bM1.res.toState s).getReg .x15 = nodeLo0 r := (ld 32).trans hr.1
  have a16 : (bM1.res.toState s).getReg .x16 = nodeLo1 r := (ld 40).trans (by have := hr.2.1; rw [bv_ofNat_add _ 8] at this; exact this)
  have a17 : (bM1.res.toState s).getReg .x17 = BitVec.ofNat 64 (nodeHiBit r) := (ld 48).trans (by have := hr.2.2; rw [bv_ofNat_add _ 16] at this; exact this)
  generalize bM1.res.toState s = u at *
  have h1 := SimRun.steps_then s1 (hashMergeM_spec_buf codeAt_SG_hash_merge_m u p1 KIND_BGS_MERKLE 0 (bgsWord1 pos 0 0) p k l r a10 a11 a12 a13 a14 a15 a16 a17)
  have ei : ftsMerkleM pos k p l r =
      (hQuery (wireCircuit 1 le_rfl KIND_BGS_MERKLE 0 (bgsWord1 pos 0 0) p k 0 [l, r]) >>=
        fun x => merkleNodeOf 1 <$> hQuery (wireBgsMerkleRep pos k p 0 x)) := by
    rw [ftsMerkleM, repHashM_one, bind_assoc]
    refine bind_congr fun x => ?_
    rw [map_eq_bind_pure_comp]; rfl
  rw [ei]
  have hbind := h1.bind (ideal₂ := fun x => merkleNodeOf 1 <$> hQuery (wireBgsMerkleRep pos k p 0 x))
    (m₂ := bM2.res.steps + 33 + 7)
    (P₂ := fun _ _ _ t nd c =>
      t.pc = (if p + 1 < M then 0x2638#64 else 0x2690#64) ∧ t.getReg .x19 = BitVec.ofNat 64 (p + 1) ∧ RegsPreserved (.x19 :: callerClob) s t ∧
      MemEqOutside [(0x1000, 0x1060), (fb + 32 * p, fb + 32 * p + 32)] s t ∧ NodeAt t (BitVec.ofNat 64 (fb + 32 * p)) nd ∧ Cost c 43 1)
    (fun t x c1 h1' _ => by
      obtain ⟨c1', ⟨pt, o0, o1, o2, o3, rt, mt, t10, t12, tb0, tb8, rfl⟩, _, rfl⟩ := h1'
      have pt' : t.pc = 0x2670#64 := by rw [pt, a1]; rfl
      have s2 := symRun_sound bM2 (bsAt 95 1 (by decide)) t pt' trivial
      have r2 : RegsPreserved [.x1] t (bM2.res.toState t) := SymState.regsPreserved rfl t _
      have m2 : ∀ a, (bM2.res.toState t).getMem a = t.getMem a := fun a => rfl
      have b1 : (bM2.res.toState t).getReg .x1 = 0x2674#64 := rfl
      have wpc : (bM2.res.toState t).pc = SG_PC_rep_nodem := rfl
      generalize bM2.res.toState t = w at *
      have hrep := (SimRun.steps_then s2 (repNodeM_spec (repAt_of_core coreAt_SG) w wpc ADDR_HBUF (Or.inl rfl)
        KIND_BGS_MERKLE 0 (bgsWord1 pos 0 0) p k _ (by decide) x
        ((r2 .x10 (by decide)).trans t10) ((r2 .x12 (by decide)).trans t12)
        ((m2 _).trans tb0) ((m2 _).trans tb8)
        ((m2 _).trans o0) ((m2 _).trans o1) ((m2 _).trans o2) ((m2 _).trans o3))).map (merkleNodeOf 1)
      refine SimRun.then_steps_var (M := 7) hrep ?_
      rintro v nd c2 ⟨ans, ⟨c2', ⟨pv, v10, v11, v12, rv, mv, rfl⟩, _, rfl⟩, rfl⟩ _
      have pv' : v.pc = 0x2674#64 := by rw [pv, b1]; rfl
      have rsv : RegsPreserved callerClob s v :=
        ((r1.trans rt (c := callerClob) (fun _ h => h) (by decide)).trans r2 (fun _ h => h) (by decide)).trans rv (fun _ h => h) (by decide)
      have e' : v.getReg .x23 + v.getReg .x19 <<< 5 = BitVec.ofNat 64 (fb + 32 * p) := by
        rw [rsv .x23 (by decide), rsv .x19 (by decide), h23, h19, shl_nat p 5 (by decide) (by omega), bv_ofNat_add]; rfl
      have hb3 : bM3.res.obligs v := by
        simp only [Result.obligs, bM3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
        change accessValid (v.getReg .x23 + v.getReg .x19 <<< 5 + BitVec.ofNat 64 16) 8 = true ∧ accessValid (v.getReg .x23 + v.getReg .x19 <<< 5 + BitVec.ofNat 64 8) 8 = true ∧
          accessValid (v.getReg .x23 + v.getReg .x19 <<< 5 + BitVec.ofNat 64 0) 8 = true
        rw [e', bv_ofNat_add, bv_ofNat_add, bv_ofNat_add]
        refine ⟨valid8 ?_ ?_, valid8 ?_ ?_, valid8 ?_ ?_⟩ <;> (try unfold MEMORY_BYTES) <;> omega
      have s4 := symRun_sound bM3 (bsAt 96 7 (by decide)) v pv' hb3
      have r4 : RegsPreserved (.x19 :: callerClob) v (bM3.res.toState v) := SymState.regsPreserved rfl v _
      have q4 : ∀ b, (bM3.res.toState v).getMem b = if b = BitVec.ofNat 64 (fb + 32 * p) + 16#64 then v.getReg .x12 else
          if b = BitVec.ofNat 64 (fb + 32 * p) + 8#64 then v.getReg .x11 else if b = BitVec.ofNat 64 (fb + 32 * p) then v.getReg .x10 else v.getMem b := fun b => by
        have e0 : v.getReg .x23 + v.getReg .x19 <<< 5 + 0#64 = BitVec.ofNat 64 (fb + 32 * p) := (BitVec.add_zero _).trans e'
        refine Eq.trans ?_ (congrArg (fun z => if b = BitVec.ofNat 64 (fb + 32 * p) + 16#64 then v.getReg .x12 else
          if b = BitVec.ofNat 64 (fb + 32 * p) + 8#64 then v.getReg .x11 else if b = z then v.getReg .x10 else v.getMem b) e0)
        rw [← e']; rfl
      obtain ⟨n0, n1, n2, f4⟩ := sto3 (by omega) q4
      refine ⟨_, _, _, by decide, s4, ?_, ?_, ?_, ?_, ⟨n0.trans v10, n1.trans v11, n2.trans v12⟩, ?_⟩
      · change (if (v.getReg .x19 + 1#64).ult (v.getReg .x21) then 0x2638#64 else 0x2690#64) = _
        rw [rsv .x19 (by decide), rsv .x21 (by decide), h19, h21, bv_ofNat_add p 1, bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
        simp only [decide_eq_true_eq]
      · change v.getReg .x19 + 1#64 = _
        rw [rsv .x19 (by decide), h19, bv_ofNat_add p 1]
      · exact rsv.trans r4 (fun _ h => List.mem_cons_of_mem _ h) (fun _ h => h)
      · intro a ha
        simp only [List.forall_mem_cons] at ha
        rw [f4 a (by simpa using ha.2.1), mv a (repRange_hbuf (by simpa [hashBufRange] using ha.1)), m2, mt a (by simpa [hashBufRange] using ha.1), m1]
      · simp only [Cost, ExecCost.add, ORACLE_QUERY_RISCV_CYCLES, bM2.res, bM3.res]; omega)
  refine hbind.conseq (by simp only [bM1.res, bM2.res]; omega) ?_
  rintro t nd c ⟨t1, x, c1, c2, ⟨c1', ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩, _, rfl⟩, _, ⟨h1', h2', h3', h4', h5', k2⟩, _, rfl⟩ _
  refine ⟨h1', h2', h3', h4', h5', ?_⟩
  have k1 : Cost ((ExecCost.mk bM1.res.steps bM1.res.cycles 0 0).add ⟨20, 19 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩) 35 1 := by
    simp only [Cost, ExecCost.add, ORACLE_QUERY_RISCV_CYCLES, bM1.res]; omega
  exact cost_mono (cost_add k1 k2) (by omega) (by omega)

/-- One level. -/
theorem pairLoop (fb M k pos : Nat) (cur : List Node) (hfb : BufA fb) (hM : M ≤ 32) (hk : k < 32) (hpos : pos < 2 ^ 37) :
    ∀ (m i : Nat) (s : MachineState), i + (m + 1) = M → s.pc = 0x2638#64 → s.getReg .x19 = BitVec.ofNat 64 i → s.getReg .x20 = BitVec.ofNat 64 k →
    s.getReg .x21 = BitVec.ofNat 64 M → s.getReg .x23 = BitVec.ofNat 64 fb → s.getReg .x24 = BitVec.ofNat 64 pos →
    (∀ j, 2 * i ≤ j → j < 2 * M → NodeAt s (BitVec.ofNat 64 (fb + 32 * j)) (cur.getD j 0)) →
    SimRun signImage s (seqM (fun p => ftsMerkleM pos k p (cur.getD (2 * p) 0) (cur.getD (2 * p + 1) 0)) (m + 1) i) ((m + 1) * 76) (fun t ns c =>
      t.pc = 0x2690#64 ∧ RegsPreserved (.x19 :: callerClob) s t ∧ MemEqOutside [(0x1000, 0x1060), (fb + 32 * i, fb + 32 * M)] s t ∧ ns.length = m + 1 ∧
      (∀ j < m + 1, NodeAt t (BitVec.ofNat 64 (fb + 32 * (i + j))) (ns.getD j 0)) ∧ Cost c ((m + 1) * 78) (2 * (m + 1))) := by
  have hfb' : fb ≤ 0xa8000 ∧ fb % 8 = 0 ∧ 0xa0000 ≤ fb := by unfold BufA at hfb; omega
  have step : ∀ (i : Nat) (s : MachineState), i < M → s.pc = 0x2638#64 → s.getReg .x19 = BitVec.ofNat 64 i → s.getReg .x20 = BitVec.ofNat 64 k →
      s.getReg .x21 = BitVec.ofNat 64 M → s.getReg .x23 = BitVec.ofNat 64 fb → s.getReg .x24 = BitVec.ofNat 64 pos →
      (∀ j, 2 * i ≤ j → j < 2 * M → NodeAt s (BitVec.ofNat 64 (fb + 32 * j)) (cur.getD j 0)) → _ :=
    fun i s hi hpc h19 h20 h21 h23 h24 hn => pairStep s hpc fb M k pos i (cur.getD (2 * i) 0) (cur.getD (2 * i + 1) 0) hfb hM hi hk hpos h19 h20 h21 h23 h24
      (by have := hn (2 * i) le_rfl (by omega); rwa [show fb + 32 * (2 * i) = fb + 64 * i by omega] at this)
      (by have := hn (2 * i + 1) (by omega) (by omega); rwa [show fb + 32 * (2 * i + 1) = fb + 64 * i + 32 by omega] at this)
  intro m
  induction m with
  | zero =>
    intro i s hi hpc h19 h20 h21 h23 h24 hn
    have h1 := (step i s (by omega) hpc h19 h20 h21 h23 h24 hn).map (fun o => [o])
    have e : seqM (fun p => ftsMerkleM pos k p (cur.getD (2 * p) 0) (cur.getD (2 * p + 1) 0)) (0 + 1) i =
        (fun o => [o]) <$> ftsMerkleM pos k i (cur.getD (2 * i) 0) (cur.getD (2 * i + 1) 0) := by
      simp only [seqM, pure_bind, map_eq_bind_pure_comp]; rfl
    rw [e]
    refine h1.conseq (by omega) ?_
    rintro t os c ⟨o, ⟨p1, _, r1, m1, o1, c1⟩, rfl⟩ _
    rw [if_neg (by omega)] at p1
    rw [show fb + 32 * i + 32 = fb + 32 * M by omega] at m1
    refine ⟨p1, r1, m1, rfl, fun j hj => ?_, cost_mono c1 (by omega) (by omega)⟩
    obtain rfl : j = 0 := by omega
    exact o1
  | succ m ih =>
    intro i s hi hpc h19 h20 h21 h23 h24 hn
    have e : seqM (fun p => ftsMerkleM pos k p (cur.getD (2 * p) 0) (cur.getD (2 * p + 1) 0)) (m + 1 + 1) i =
        ftsMerkleM pos k i (cur.getD (2 * i) 0) (cur.getD (2 * i + 1) 0) >>= fun o =>
          (fun os => o :: os) <$> seqM (fun p => ftsMerkleM pos k p (cur.getD (2 * p) 0) (cur.getD (2 * p + 1) 0)) (m + 1) (i + 1) := by
      rw [seqM]; simp only [map_eq_bind_pure_comp]; rfl
    rw [e]
    have h2 := (step i s (by omega) hpc h19 h20 h21 h23 h24 hn).bind
      (ideal₂ := fun o => (fun os => o :: os) <$> seqM (fun p => ftsMerkleM pos k p (cur.getD (2 * p) 0) (cur.getD (2 * p + 1) 0)) (m + 1) (i + 1))
      (m₂ := (m + 1) * 76) (fun t o c ⟨p1, a1, r1, m1, _, _⟩ _ => (ih (i + 1) t (by omega) (p1.trans (if_pos (by omega))) a1
        ((r1 _ (by decide)).trans h20) ((r1 _ (by decide)).trans h21) ((r1 _ (by decide)).trans h23) ((r1 _ (by decide)).trans h24)
        (fun j hj hj' => node_frame m1 (by omega) (by simp only [List.forall_mem_cons]; exact ⟨by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩)
          (hn j (by omega) hj'))).map (fun os => o :: os))
    refine h2.conseq (by omega) ?_
    rintro v l c ⟨t, o, c1, c2, ⟨_, _, r1, m1, o1, k1⟩, _, ⟨os, ⟨p2, r2, m2, l2, o2, k2⟩, rfl⟩, _, rfl⟩ _
    refine ⟨p2, r1.trans r2 (fun _ h => h) (fun _ h => h), ?_, by rw [List.length_cons, l2], fun j hj => ?_,
      cost_mono (cost_add k1 k2) (by omega) (by omega)⟩
    · refine (frame_sub m1 fun n hn => ?_).trans (frame_sub m2 fun n hn => ?_) <;>
      · simp only [List.forall_mem_cons] at hn ⊢
        exact ⟨hn.1, by omega, fun _ h => absurd h List.not_mem_nil⟩
    · rcases j with _ | j
      · exact node_frame m2 (by omega) (by simp only [List.forall_mem_cons]; exact ⟨by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩) o1
      · have := o2 j (by omega)
        rw [show i + (j + 1) = i + 1 + j by omega]; exact this

/-- Steps of the levels above a level with `2 ^ (n + 1)` nodes. -/
def tF : Nat → Nat
  | 0 => 13
  | n + 1 => 17 + 2 ^ (n + 1) * 76 + tF n
def tK : Nat → Nat
  | 0 => 13
  | n + 1 => 17 + 2 ^ (n + 1) * 78 + tK n

/-- Save the sibling of the path at height `k`. -/
theorem runL (s : MachineState) (hpc : s.pc = 0x25fc#64) (fb k h ow : Nat) (nd : Node) (hfb : BufA fb) (hk : k ≤ h) (hh : h < 6) (how : ow < 64)
    (hj : ow / 2 ^ k ^^^ 1 < 64) (h8 : s.getReg .x8 = BitVec.ofNat 64 h) (h18 : s.getReg .x18 = BitVec.ofNat 64 ow) (h20 : s.getReg .x20 = BitVec.ofNat 64 k)
    (h22 : s.getReg .x22 = 0x30a0#64) (h23 : s.getReg .x23 = BitVec.ofNat 64 fb) (hn : NodeAt s (BitVec.ofNat 64 (fb + 32 * (ow / 2 ^ k ^^^ 1))) nd) :
    ∃ t, Steps signImage s 13 13 t ∧ t.pc = (if k = h then 0x2698#64 else 0x2630#64) ∧ RegsPreserved callerClob s t ∧
      MemEqOutside [(mnodeA k, mnodeA k + 32)] s t ∧ NodeAt t (BitVec.ofNat 64 (mnodeA k)) nd := by
  have hfb' : fb ≤ 0xa8000 ∧ fb % 8 = 0 ∧ 0xa0000 ≤ fb := by unfold BufA at hfb; omega
  have e1 : s.getReg .x23 + ((s.getReg .x18 >>> ((s.getReg .x20).toNat % 64)) ^^^ 1#64) <<< 5 = BitVec.ofNat 64 (fb + 32 * (ow / 2 ^ k ^^^ 1)) := by
    rw [h18, h20, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega), bv_shr_ofNat_eq ow k (by omega), show (1#64 : Word) = BitVec.ofNat 64 1 from rfl,
      ← BitVec.ofNat_xor, shl_nat _ 5 (by decide) (by omega), h23, bv_ofNat_add]; rfl
  have e2 : s.getReg .x22 + s.getReg .x20 <<< 5 = BitVec.ofNat 64 (mnodeA k) := by
    rw [h20, h22, shl_nat k 5 (by decide) (by omega), show (0x30a0#64 : Word) = BitVec.ofNat 64 0x30a0 from rfl, bv_ofNat_add]; rfl
  obtain ⟨n0, n1, n2⟩ := hn
  rw [← e1] at n0 n1 n2
  have hb : bL.res.obligs s := by
    simp only [Result.obligs, bL.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
    change accessValid (s.getReg .x22 + s.getReg .x20 <<< 5 + BitVec.ofNat 64 16) 8 = true ∧ accessValid (s.getReg .x22 + s.getReg .x20 <<< 5 + BitVec.ofNat 64 8) 8 = true ∧
      accessValid (s.getReg .x22 + s.getReg .x20 <<< 5 + BitVec.ofNat 64 0) 8 = true ∧
      accessValid (s.getReg .x23 + ((s.getReg .x18 >>> ((s.getReg .x20).toNat % 64)) ^^^ 1#64) <<< 5 + BitVec.ofNat 64 16) 8 = true ∧
      accessValid (s.getReg .x23 + ((s.getReg .x18 >>> ((s.getReg .x20).toNat % 64)) ^^^ 1#64) <<< 5 + BitVec.ofNat 64 8) 8 = true ∧
      accessValid (s.getReg .x23 + ((s.getReg .x18 >>> ((s.getReg .x20).toNat % 64)) ^^^ 1#64) <<< 5 + BitVec.ofNat 64 0) 8 = true
    rw [e1, e2]
    simp only [bv_ofNat_add]
    refine ⟨valid8 ?_ ?_, valid8 ?_ ?_, valid8 ?_ ?_, valid8 ?_ ?_, valid8 ?_ ?_, valid8 ?_ ?_⟩ <;> (try unfold MEMORY_BYTES) <;> (try unfold mnodeA) <;> omega
  have q : ∀ b, (bL.res.toState s).getMem b = if b = BitVec.ofNat 64 (mnodeA k) + 16#64 then BitVec.ofNat 64 (nodeHiBit nd) else
      if b = BitVec.ofNat 64 (mnodeA k) + 8#64 then nodeLo1 nd else if b = BitVec.ofNat 64 (mnodeA k) then nodeLo0 nd else s.getMem b := fun b => by
    have e0 : s.getReg .x22 + s.getReg .x20 <<< 5 + 0#64 = BitVec.ofNat 64 (mnodeA k) := (BitVec.add_zero _).trans e2
    refine Eq.trans ?_ (congrArg (fun z => if b = BitVec.ofNat 64 (mnodeA k) + 16#64 then BitVec.ofNat 64 (nodeHiBit nd) else
      if b = BitVec.ofNat 64 (mnodeA k) + 8#64 then nodeLo1 nd else if b = z then nodeLo0 nd else s.getMem b) e0)
    rw [← e2, ← n0, ← n1, ← n2]; rfl
  obtain ⟨o0, o1, o2, f⟩ := sto3 (by unfold mnodeA; omega) q
  refine ⟨_, symRun_sound bL (bsAt 66 13 (by decide)) s hpc hb, ?_, SymState.regsPreserved rfl s _, f, ⟨o0, o1, o2⟩⟩
  change (if s.getReg .x20 == s.getReg .x8 then 0x2698#64 else 0x2630#64) = _
  rw [h20, h8]
  by_cases c : k = h
  · rw [if_pos c, c, if_pos (by simp)]
  · rw [if_neg c, if_neg]
    rw [beq_iff_eq]; intro e
    have := congrArg BitVec.toNat e
    rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; exact c this

theorem treeLoop (fb h ow pos : Nat) (hfb : BufA fb) (hh : h < 6) (how : ow < 64) (hpos : pos < 2 ^ 37) :
    ∀ (n k : Nat) (cur : List Node) (s : MachineState), k + n = h → cur.length = 2 ^ (n + 1) → ow / 2 ^ k < 2 ^ (n + 1) → s.pc = 0x25fc#64 →
    s.getReg .x8 = BitVec.ofNat 64 h → s.getReg .x18 = BitVec.ofNat 64 ow → s.getReg .x20 = BitVec.ofNat 64 k → s.getReg .x21 = BitVec.ofNat 64 (2 ^ (n + 1)) →
    s.getReg .x22 = 0x30a0#64 → s.getReg .x23 = BitVec.ofNat 64 fb → s.getReg .x24 = BitVec.ofNat 64 pos →
    (∀ j < 2 ^ (n + 1), NodeAt s (BitVec.ofNat 64 (fb + 32 * j)) (cur.getD j 0)) →
    SimRun signImage s (ftsTreeM pos n k (ow / 2 ^ k) cur) (tF n) (fun t o c =>
      t.pc = 0x2698#64 ∧ RegsPreserved (callerClob ++ [.x19, .x20, .x21]) s t ∧
      MemEqOutside [(0x1000, 0x1060), (fb, fb + 0x800), (mnodeA k, mnodeA (h + 1))] s t ∧
      (∀ j < 2, NodeAt t (BitVec.ofNat 64 (fb + 32 * j)) (o.1.getD j 0)) ∧
      (∀ j < n + 1, NodeAt t (BitVec.ofNat 64 (mnodeA (k + j))) (o.2.getD j 0)) ∧ Cost c (tK n) (2 * 2 ^ (n + 1))) := by
  have hfb' : fb ≤ 0xa8000 ∧ fb % 8 = 0 ∧ 0xa0000 ≤ fb := by unfold BufA at hfb; omega
  intro n
  induction n with
  | zero =>
    intro k cur s hkn hlen hidx hpc h8 h18 h20 h21 h22 h23 h24 hn
    have hx : ow / 2 ^ k ^^^ 1 < 2 ^ (0 + 1) := Nat.xor_lt_two_pow hidx (by decide)
    obtain ⟨t, s1, p1, r1, m1, n1⟩ := runL s hpc fb k h ow _ hfb (by omega) hh how (by omega) h8 h18 h20 h22 h23 (hn _ hx)
    rw [if_pos (by omega)] at p1
    rw [ftsTreeM]
    refine (SimRun.of_steps_val _ s1).conseq le_rfl ?_
    rintro t o c ⟨rfl, rfl, rfl⟩ _
    refine ⟨p1, r1.mono (by decide), frame_sub m1 fun n hn => ?_, fun j hj => ?_, fun j hj => ?_, cost_mono (cost_steps (K := 13) le_rfl) le_rfl (by omega)⟩
    · simp only [List.forall_mem_cons] at hn ⊢
      exact ⟨by unfold mnodeA at *; omega, fun _ h => absurd h List.not_mem_nil⟩
    · exact node_frame m1 (by omega) (by simp only [List.forall_mem_cons]; exact ⟨by unfold mnodeA; omega, fun _ h => absurd h List.not_mem_nil⟩) (hn j hj)
    · obtain rfl : j = 0 := by omega
      exact n1
  | succ n ih =>
    intro k cur s hkn hlen hidx hpc h8 h18 h20 h21 h22 h23 h24 hn
    have hp6 : 2 ^ (n + 1) ≤ 32 := (Nat.pow_le_pow_right (n := 2) (by decide) (by omega : n + 1 ≤ 5))
    have hpp : 2 ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) := by rw [pow_succ, Nat.mul_comm]
    have hp0 : 0 < 2 ^ (n + 1) := Nat.two_pow_pos _
    have hx : ow / 2 ^ k ^^^ 1 < 2 ^ (n + 1 + 1) := Nat.xor_lt_two_pow hidx (by rw [hpp]; omega)
    obtain ⟨t, s1, p1, r1, m1, n1⟩ := runL s hpc fb k h ow _ hfb (by omega) hh how (by omega) h8 h18 h20 h22 h23 (hn _ hx)
    rw [if_neg (by omega)] at p1
    have s2 := symRun_sound bS (bsAt 79 2 (by decide)) t p1 trivial
    have r2 : RegsPreserved [.x19, .x21] t (bS.res.toState t) := SymState.regsPreserved rfl t _
    have m2 : ∀ a, (bS.res.toState t).getMem a = t.getMem a := fun a => rfl
    have a19 : (bS.res.toState t).getReg .x19 = BitVec.ofNat 64 0 := rfl
    have a21 : (bS.res.toState t).getReg .x21 = BitVec.ofNat 64 (2 ^ (n + 1)) := by
      change t.getReg .x21 >>> 1 = _
      rw [r1 _ (by decide), h21, bv_shr_ofNat_eq _ 1 (by omega), hpp]; congr 1; omega
    have p2 : (bS.res.toState t).pc = 0x2638#64 := rfl
    generalize bS.res.toState t = u at *
    have rsu : RegsPreserved (callerClob ++ [.x19, .x20, .x21]) s u := r1.trans r2 (by decide) (by decide)
    have msu : MemEqOutside [(mnodeA k, mnodeA k + 32)] s u := fun a ha => (m2 a).trans (m1 a ha)
    have u20 : u.getReg .x20 = BitVec.ofNat 64 k := by rw [r2 _ (by decide), r1 _ (by decide), h20]
    obtain ⟨m, hm⟩ : ∃ m, 2 ^ (n + 1) = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hp0).symm⟩
    have h3 := pairLoop fb (2 ^ (n + 1)) k pos cur hfb hp6 (by omega) hpos m 0 u (by omega) p2 a19 u20 a21
      ((rsu _ (by decide)).trans h23) ((rsu _ (by decide)).trans h24) (fun j _ hj => node_frame msu (by omega)
        (by simp only [List.forall_mem_cons]; exact ⟨by unfold mnodeA; omega, fun _ h => absurd h List.not_mem_nil⟩) (hn j (by omega)))
    rw [← hm] at h3
    have h4 := SimRun.then_steps_var (M := 2) (SimRun.steps_then (s1.trans s2) h3)
      (Q := fun t ns c => t.pc = 0x25fc#64 ∧ t.getReg .x20 = BitVec.ofNat 64 (k + 1) ∧ t.getReg .x21 = BitVec.ofNat 64 (2 ^ (n + 1)) ∧
        RegsPreserved (callerClob ++ [.x19, .x20, .x21]) s t ∧ MemEqOutside [(0x1000, 0x1060), (fb, fb + 32 * 2 ^ (n + 1)), (mnodeA k, mnodeA k + 32)] s t ∧
        ns.length = 2 ^ (n + 1) ∧ (∀ j < 2 ^ (n + 1), NodeAt t (BitVec.ofNat 64 (fb + 32 * j)) (ns.getD j 0)) ∧
        NodeAt t (BitVec.ofNat 64 (mnodeA k)) (cur.getD (ow / 2 ^ k ^^^ 1) 0) ∧ Cost c (17 + 2 ^ (n + 1) * 78) (2 * 2 ^ (n + 1))) (by
      rintro v ns c ⟨c, ⟨pv, rv, mv, lv, nv, kv⟩, _, rfl⟩ _
      refine ⟨2, 2, _, le_rfl, symRun_sound bT (bsAt 103 2 (by decide)) v pv trivial, rfl, ?_, (rv .x21 (by decide)).trans a21, ?_, ?_, lv, fun j hj => ?_, ?_, ?_⟩
      · change v.getReg .x20 + 1#64 = _
        rw [rv _ (by decide), u20, bv_ofNat_add k 1]
      · exact (rsu.trans rv (fun _ h => h) (by decide)).trans (SymState.regsPreserved (clob := callerClob ++ [.x19, .x20, .x21]) rfl v _) (fun _ h => h) (fun _ h => h)
      · refine fun a ha => (frame_sub mv (fun x hx => ?_) a ha).trans (frame_sub msu (fun x hx => ?_) a ha) <;>
        · simp only [List.forall_mem_cons] at hx ⊢
          first
          | exact ⟨hx.1, by omega, fun _ h => absurd h List.not_mem_nil⟩
          | exact ⟨hx.2.2.1, fun _ h => absurd h List.not_mem_nil⟩
      · have := nv j hj; rw [Nat.zero_add] at this; exact this
      · refine node_frame mv (by unfold mnodeA; omega) ?_ (node_store n1.1 n1.2.1 n1.2.2 m2)
        simp only [List.forall_mem_cons]
        exact ⟨by unfold mnodeA; omega, by unfold mnodeA; omega, fun _ h => absurd h List.not_mem_nil⟩
      · exact cost_mono (cost_add (cost_add (cost_steps (K := 15) le_rfl) kv) (cost_steps (K := 2) le_rfl)) (by omega) (by omega))
    have e : ftsTreeM pos (n + 1) k (ow / 2 ^ k) cur = seqM (fun p => ftsMerkleM pos k p (cur.getD (2 * p) 0) (cur.getD (2 * p + 1) 0)) (2 ^ (n + 1)) 0 >>=
        fun nxt => (fun x : List Node × List Node => (x.1, cur.getD (ow / 2 ^ k ^^^ 1) 0 :: x.2)) <$> ftsTreeM pos n (k + 1) (ow / 2 ^ (k + 1)) nxt := by
      rw [ftsTreeM, hlen, hpp, Nat.mul_div_cancel_left _ (by decide : 0 < 2), Nat.div_div_eq_div_mul, ← pow_succ]
      refine bind_congr fun x => ?_
      rw [map_eq_bind_pure_comp]; rfl
    rw [e]
    have hidx' : ow / 2 ^ (k + 1) < 2 ^ (n + 1) := by rw [pow_succ, ← Nat.div_div_eq_div_mul]; omega
    have h5 := h4.bind (ideal₂ := fun nxt => (fun x : List Node × List Node => (x.1, cur.getD (ow / 2 ^ k ^^^ 1) 0 :: x.2)) <$> ftsTreeM pos n (k + 1) (ow / 2 ^ (k + 1)) nxt)
      (m₂ := tF n) (fun v ns c ⟨pv, v20, v21, rv, mv, lv, nv, _, _⟩ _ => (ih (k + 1) ns v (by omega) lv hidx' pv ((rv _ (by decide)).trans h8)
        ((rv _ (by decide)).trans h18) v20 v21 ((rv _ (by decide)).trans h22) ((rv _ (by decide)).trans h23) ((rv _ (by decide)).trans h24) nv).map
          (fun x : List Node × List Node => (x.1, cur.getD (ow / 2 ^ k ^^^ 1) 0 :: x.2)))
    refine h5.conseq (by simp only [tF, bL.res, bS.res]; omega) ?_
    rintro w o c ⟨v, ns, c1, c2, ⟨_, _, _, rv, mv, _, _, nk, kv⟩, _, ⟨x, ⟨pw, rw', mw, n2, n3, kw⟩, rfl⟩, _, rfl⟩ _
    refine ⟨pw, rv.trans rw' (fun _ h => h) (fun _ h => h), ?_, n2, fun j hj => ?_, cost_mono (cost_add kv kw) (by simp only [tK]; omega) (by omega)⟩
    · refine (frame_sub mv fun x hx => ?_).trans (frame_sub mw fun x hx => ?_) <;>
      · simp only [List.forall_mem_cons] at hx ⊢
        exact ⟨hx.1, by omega, by unfold mnodeA at *; omega, fun _ h => absurd h List.not_mem_nil⟩
    · rcases j with _ | j
      · refine node_frame mw (by unfold mnodeA; omega) ?_ nk
        simp only [List.forall_mem_cons]
        exact ⟨by unfold mnodeA; omega, by unfold mnodeA; omega, by unfold mnodeA; omega, fun _ h => absurd h List.not_mem_nil⟩
      · have := n3 j (by omega)
        rw [show k + (j + 1) = k + 1 + j by omega]; exact this

end ShrincsGolfCandidate.S2795.Machine.FtsSignP
