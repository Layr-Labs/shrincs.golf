import ShrincsGolfCandidate.Match.Machine.SgNat
import ShrincsGolfCandidate.Match.Machine.FtsSignAll

section FoldFtsSignTop

/-! # `bgs_sign`: the quarter path in the chosen tree, the copy loop, prologue and epilogue (PR 898, Cold VM `ColdSteps`)
 -/

namespace ShrincsGolfCandidate.S2769.Machine.FtsSignP

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.SgVm ShrincsGolfCandidate.S2769.Machine.SgNat ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.HybridSafe

set_option maxRecDepth 16000

/-! ### Opening a chosen tree in the heap -/

theorem vt_node {s : MachineState} {heap : Word} {x : VT} {i : Nat} (h : VTAt s heap x i) : NodeAt s (heap + BitVec.ofNat 64 (32 * i)) x.val := by
  cases x <;> exact h.1

theorem route_succ (n j : Nat) : route (n + 1) j = j.testBit n :: route n j := by
  unfold route; rw [List.range_succ, List.reverse_append, List.map_append]; rfl

theorem half (j n : Nat) : j / 2 ^ n = 2 * (j / 2 ^ (n + 1)) + (if j.testBit n then 1 else 0) := by
  rw [pow_succ, ← Nat.div_div_eq_div_mul, Nat.testBit_eq_decide_div_mod_eq]
  simp only [decide_eq_true_eq]
  split_ifs <;> omega
theorem flip (m : Nat) : (2 * m) ^^^ 1 = 2 * m + 1 ∧ (2 * m + 1) ^^^ 1 = 2 * m := by
  have a : (2 * m ^^^ 1) / 2 = m := by rw [Nat.xor_div_two]; simp
  have b : ((2 * m + 1) ^^^ 1) / 2 = m := by rw [Nat.xor_div_two]; simp; omega
  have c : (2 * m ^^^ 1) % 2 = 1 := by rw [Nat.xor_mod_two_eq]; omega
  have d : ((2 * m + 1) ^^^ 1) % 2 = 0 := by rw [Nat.xor_mod_two_eq]; omega
  omega

/-- A quarter route ends in two low bits of the heap index. -/
theorem route_tail (n j : Nat) : route (n+1) j = route n (j/2) ++ [j.testBit 0] := by
  unfold route
  rw [List.range_succ_eq_map, List.reverse_cons, List.map_append, ← List.map_reverse, List.map_map, List.map_singleton]
  congr 1
  exact List.map_congr_left fun j _ => by rw [Function.comp_apply, Nat.succ_eq_add_one, Nat.testBit_succ]

theorem quarter_route (u o q : Nat) (hq : q < 4) :
    route (u+2) (4*(2^u+o)+q) = route u o ++ route 2 q := by
  have he : route u (2^u + o) = route u o := by
    unfold route
    apply List.map_congr_left
    intro i hi
    exact Nat.testBit_two_pow_add_gt (List.mem_range.mp (List.mem_reverse.mp hi)) _
  rw [route_tail (n := u+1), route_tail (n := u), route_tail (n := 1), route_tail (n := 0)]
  rw [show (4*(2^u+o)+q)/2/2 = 2^u+o by omega, he]
  simp only [show route 0 (q/2/2) = [] from rfl, List.nil_append, List.append_assoc,
    Nat.testBit_zero, show (4*(2^u+o)+q)%2 = q%2 by omega, show (4*(2^u+o)+q)/2%2 = q/2%2 by omega]

/-- At height 0 or 1 an opening comes from the chosen entry's saved midpoint.
Above that, the ordinary heap value is a Merkle sibling. -/
def siblingAt (s : MachineState) (heap : Word) (k i : Nat) (v m : Node) : Prop :=
  if k < 2 then NodeAt s (BitVec.ofNat 64 (0x730000 + 32*i)) m
  else NodeAt s (heap + BitVec.ofNat 64 (32*i)) v ∧ InMerkle v

theorem merkle_of_fit {t : Tr} {x : VT} {n : Nat} (h : FFit n t x) (hn : 2 ≤ n) : InMerkle x.val := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+1 := ⟨n-1,by omega⟩
  cases t <;> cases x <;> simp only [FFit] at h
  all_goals first | contradiction | exact (if_neg (by omega : ¬ k = 0) ▸ h.1 : InMerkle _)

theorem sibling_at {s : MachineState} {heap : Word} {n i : Nat} {t : Tr} {x : VT}
    (h : FFit n t x) (a : VTAt s heap x i) (m : MidAt s x n i) :
    siblingAt s heap n i x.val x.mid := by
  unfold siblingAt
  split
  · cases x with
    | low => exact m
    | up =>
      apply m.1
      cases n with
      | zero => cases t <;> cases h
      | succ => omega
  · exact ⟨vt_node a,merkle_of_fit h (by omega)⟩

structure Opens (s : MachineState) (heap : Word) (n j : Nat) (o : List Node × Nat) (ms : List Node) : Prop where
  nonce : s.getMem (heap + BitVec.ofNat 64 (32 * j + 24)) = BitVec.ofNat 64 o.2
  pathLen : o.1.length = n
  savedLen : ms.length = n
  sib : ∀ k < n, siblingAt s heap k (j / 2 ^ k ^^^ 1) (o.1.getD k 0) (ms.getD k 0)

theorem Opens.snoc {s : MachineState} {heap : Word} {n j : Nat} {o : List Node × Nat} {ms : List Node} {z m : Node}
    (h : Opens s heap n j o ms) (hz : siblingAt s heap n (j / 2 ^ n ^^^ 1) z m) :
    Opens s heap (n+1) j (o.1 ++ [z],o.2) (ms ++ [m]) := by
  refine ⟨h.nonce,by simp [h.pathLen],by simp [h.savedLen],fun k hk => ?_⟩
  have push (xs : List Node) (a : Node) (hl : xs.length = n) :
      (xs ++ [a]).getD k 0 = if k < n then xs.getD k 0 else a := by
    by_cases h' : k < n
    · rw [if_pos h',List.getD_eq_getElem?_getD,List.getElem?_append_left (by omega)]; rfl
    · rw [if_neg h',List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega),show k-xs.length = 0 by omega]; rfl
  dsimp only
  rw [push _ _ h.pathLen,push _ _ h.savedLen]
  by_cases h' : k < n
  · simpa only [if_pos h'] using h.sib k h'
  · obtain rfl : k = n := by omega
    simpa only [if_neg (lt_irrefl k)] using hz

theorem opens_step {s : MachineState} {heap : Word} {n j : Nat} {a b : Tr} {x y : VT}
    (hx : FFit n a x) (hy : FFit n b y)
    (h1 : VTAt s heap x (2 * (j / 2 ^ (n + 1)))) (h2 : VTAt s heap y (2 * (j / 2 ^ (n + 1)) + 1))
    (m1 : MidAt s x n (2 * (j / 2 ^ (n + 1)))) (m2 : MidAt s y n (2 * (j / 2 ^ (n + 1)) + 1))
    (ix : j / 2 ^ n = 2 * (j / 2 ^ (n + 1)) → Opens s heap n j (x.path (route n j)) (x.openings (route n j)))
    (iy : j / 2 ^ n = 2 * (j / 2 ^ (n + 1)) + 1 → Opens s heap n j (y.path (route n j)) (y.openings (route n j))) :
    let l := if j.testBit n then y else x
    let r := if j.testBit n then x else y
    Opens s heap (n + 1) j ((l.path (route n j)).1 ++ [r.val], (l.path (route n j)).2)
      (l.openings (route n j) ++ [r.mid]) := by
  have e := half j n
  have f := flip (j / 2 ^ (n + 1))
  dsimp only
  by_cases hb : j.testBit n = true
  · rw [if_pos hb] at e
    simp only [if_pos hb]
    exact (iy e).snoc (by rw [e, f.2]; exact sibling_at hx h1 m1)
  · rw [if_neg hb, Nat.add_zero] at e
    simp only [if_neg hb]
    exact (ix e).snoc (by rw [e, f.1]; exact sibling_at hy h2 m2)

theorem opens_vt {s : MachineState} {heap : Word} {j : Nat} :
    ∀ {n : Nat} {t : Tr} {x : VT}, FFit n t x → VTAt s heap x (j / 2 ^ n) → MidAt s x n (j / 2 ^ n) →
      Opens s heap n j (x.path (route n j)) (x.openings (route n j)) := by
  intro n
  induction n with
  | zero =>
    intro t x hx h _
    cases t <;> cases x <;> simp only [FFit] at hx; try contradiction
    exact ⟨by have := h.2; rw [pow_zero,Nat.div_one] at this; exact this, rfl,rfl,fun _ hk => by omega⟩
  | succ n ih =>
    intro t x hx h m
    cases t <;> cases x <;> simp only [FFit] at hx; try contradiction
    rw [route_succ, VT.path, VT.openings]
    exact opens_step hx.2.1 hx.2.2 h.2.1 h.2.2 m.2.1 m.2.2
      (fun e => ih hx.2.1 (by rw [e]; exact h.2.1) (by rw [e]; exact m.2.1))
      (fun e => ih hx.2.2 (by rw [e]; exact h.2.2) (by rw [e]; exact m.2.2))

def quarterIdx (gd : GoodDigest) := 4 * (gd.pos.U + gd.owner 0) + gd.ch.leaf 0 / 4

theorem quarter_bounds (gd : GoodDigest) :
    quarterIdx gd / 4 = gd.pos.U + gd.owner 0 ∧ quarterIdx gd < 512 ∧
    quarterIdx gd / 2 ^ (gd.pos.uLog + 2) = 1 ∧ gd.ch.leaf 0 / 4 < 4 := by
  have ho : gd.owner 0 < gd.pos.U := owner_lt gd (by decide : 0 < 15)
  have hl : gd.ch.leaf 0 < 16 := by rw [CodeW.Choice.leaf,dif_pos (by decide : 0 < 15)]; exact (gd.ch.lf ⟨0,by decide⟩).isLt
  unfold quarterIdx HTPos.U at *
  rcases uLog_mem gd.pos with h | h | h <;> rw [h] at ho ⊢ <;> omega

/-- The selected nonce and the two guard openings precede the ordinary path. -/
theorem opens_pair {s : MachineState} {heap : Word} (gd : GoodDigest) {p : VT × VT}
    (h : PairFAt s heap gd.pos.uLog p) (g : Node) (eds : List Node) :
    let j := quarterIdx gd
    let f := openFts gd p g eds
    s.getMem (heap + BitVec.ofNat 64 (32*j + 24)) = BitVec.ofNat 64 f.nonce ∧
    NodeAt s (BitVec.ofNat 64 (0x730000 + 32*(j / 2 ^^^ 1))) (f.edges.getD 0 0) ∧
    NodeAt s (BitVec.ofNat 64 (0x730000 + 32*(j ^^^ 1))) (f.edges.getD 1 0) ∧
    (∀ k < gd.pos.uLog, NodeAt s (heap + BitVec.ofNat 64 (32*(j/4 / 2^k ^^^ 1))) (f.path.getD k 0) ∧
      InMerkle (f.path.getD k 0)) ∧ InMerkle p.1.val ∧ InMerkle p.2.val := by
  let j := quarterIdx gd
  obtain ⟨_,_,hj,hq⟩ := quarter_bounds gd
  change j / 2 ^ (gd.pos.uLog + 2) = 1 at hj
  have hh := h.fit
  cases ht : ftsShape gd.pos.uLog with
  | tip => rw [ht] at hh; exact hh.elim
  | join _ _ a b =>
    rw [ht] at hh
    have hu := uLog_mem gd.pos
    have hs := opens_step (n := gd.pos.uLog + 1) (j := j) (s := s) (heap := heap)
      (a := a) (b := b) (x := p.1) (y := p.2) hh.1 hh.2
      (by rw [hj]; exact h.left) (by rw [hj]; exact h.right)
      (by rw [hj]; exact h.mids.1) (by rw [hj]; exact h.mids.2)
      (fun e => opens_vt hh.1 (by rw [e,hj]; exact h.left) (by rw [e,hj]; exact h.mids.1))
      (fun e => opens_vt hh.2 (by rw [e,hj]; exact h.right) (by rw [e,hj]; exact h.mids.2))
    dsimp only [openFts]
    rw [← quarter_route _ _ _ hq, show 4*(2^gd.pos.uLog + gd.owner 0) + gd.ch.leaf 0 / 4 = j from rfl,
      route_succ (gd.pos.uLog+1),openPair]
    dsimp only at hs ⊢
    have hl := hs.savedLen
    rw [List.length_append,List.length_singleton] at hl
    have low := hs.sib 0 (by omega)
    have high := hs.sib 1 (by omega)
    simp only [siblingAt, if_pos (by decide : 0 < 2), if_pos (by decide : 1 < 2),pow_zero,Nat.div_one,pow_one,
      List.getD_eq_getElem?_getD] at low high
    rw [List.getElem?_append_left (by omega)] at low high
    refine ⟨hs.nonce,high,low,fun k hk => ?_,merkle_of_fit hh.1 (by omega),merkle_of_fit hh.2 (by omega)⟩
    have he := hs.sib (2+k) (by omega)
    rw [siblingAt,if_neg (by omega),pow_add,← Nat.div_div_eq_div_mul] at he
    simp only [List.getD_eq_getElem?_getD,List.getElem?_drop]
    exact he

/-! ### The copy loop -/

shrincs_block bL := symRun {} ((CODE_bgs_sign.drop 80).take 12) 0x2ff0#64 40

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

theorem hiBit_zero {x : Node} (h : InMerkle x) : nodeHiBit x = 0 := by
  have h' : x.toNat < 2 ^ 128 := lt_of_lt_of_le h (by decide)
  unfold nodeHiBit
  rw [if_neg]
  rw [← BitVec.testBit_toNat, Nat.testBit_lt_two_pow h']; decide

theorem idx_arith : ∀ x < 128, (BitVec.ofNat 64 x ^^^ 1#64) <<< 5 = BitVec.ofNat 64 (32 * (x ^^^ 1)) ∧ BitVec.ofNat 64 x >>> 1 = BitVec.ofNat 64 (x / 2) ∧
    (BitVec.ofNat 64 x >>> 1 != 1#64) = decide (x / 2 ≠ 1) ∧ x ^^^ 1 < 128 := by decide +kernel

theorem pathStep (s : MachineState) (hpc : s.pc = 0x2ff0#64) (hp i k : Nat) (hi : i < 128) (hk : k < 37) (h8 : hp % 8 = 0) (hh : hp + 0x1000 ≤ MS_STATE) (nd : Node)
    (h18 : s.getReg .x18 = BitVec.ofNat 64 i) (h23 : s.getReg .x23 = BitVec.ofNat 64 hp) (h30 : s.getReg .x30 = BitVec.ofNat 64 (mnodeA k))
    (hn : NodeAt s (BitVec.ofNat 64 hp + BitVec.ofNat 64 (32 * (i ^^^ 1))) nd) (hm : InMerkle nd) :
    ∃ t, ColdSteps s 12 12 t ∧ t.pc = (if i / 2 ≠ 1 then 0x2ff0#64 else 0x3020#64) ∧ t.getReg .x18 = BitVec.ofNat 64 (i / 2) ∧
      t.getReg .x30 = BitVec.ofNat 64 (mnodeA (k + 1)) ∧ RegsPreserved [.x5, .x6, .x7, .x18, .x30] s t ∧ MemEqOutside [(mnodeA k, mnodeA k + 32)] s t ∧
      NodeAt t (BitVec.ofNat 64 (mnodeA k)) nd := by
  obtain ⟨a1, a2, a3, a4⟩ := idx_arith i hi
  have hM : mnodeA k + 32 ≤ 0x4000 ∧ mnodeA k % 8 = 0 := by unfold mnodeA; omega
  have hb : bL.res.obligsSafe s := by
    simp only [Result.obligsSafe, bL.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, h18, h23, h30]
    change safeAccessValid (BitVec.ofNat 64 (mnodeA k) + BitVec.ofNat 64 16) 8 = true ∧ safeAccessValid (BitVec.ofNat 64 (mnodeA k) + BitVec.ofNat 64 8) 8 = true ∧
      safeAccessValid (BitVec.ofNat 64 (mnodeA k) + BitVec.ofNat 64 0) 8 = true ∧ safeAccessValid (BitVec.ofNat 64 hp + (BitVec.ofNat 64 i ^^^ 1#64) <<< 5 + BitVec.ofNat 64 8) 8 = true ∧
      safeAccessValid (BitVec.ofNat 64 hp + (BitVec.ofNat 64 i ^^^ 1#64) <<< 5 + BitVec.ofNat 64 0) 8 = true
    rw [a1]; simp only [bv_ofNat_add]
    simp only [MS_STATE] at hh
    refine ⟨valid8Safe ?_ ?_ (Or.inl (by unfold VM_LO; omega)), valid8Safe ?_ ?_ (Or.inl (by unfold VM_LO; omega)),
      valid8Safe ?_ ?_ (Or.inl (by unfold VM_LO; omega)), valid8Safe ?_ ?_ (Or.inl (by unfold VM_LO; omega)),
      valid8Safe ?_ ?_ (Or.inl (by unfold VM_LO; omega))⟩ <;> (try unfold MEMORY_BYTES) <;> omega
  have e0 : s.getReg .x23 + (s.getReg .x18 ^^^ 1#64) <<< 5 = BitVec.ofNat 64 hp + BitVec.ofNat 64 (32 * (i ^^^ 1)) := by rw [h23, h18, a1]
  have hst := sto3 (s := s) (t := bL.res.toState s) (a := mnodeA k) (x := nodeLo0 nd) (y := nodeLo1 nd) (z := 0#64) (by omega) (fun b => by
    have z : s.getReg .x30 + 0#64 = BitVec.ofNat 64 (mnodeA k) := (BitVec.add_zero _).trans h30
    refine Eq.trans ?_ (congrArg (fun z => if b = BitVec.ofNat 64 (mnodeA k) + 16#64 then 0#64 else
      if b = BitVec.ofNat 64 (mnodeA k) + 8#64 then nodeLo1 nd else if b = z then nodeLo0 nd else s.getMem b) z)
    rw [← h30, ← hn.1, ← hn.2.1, ← e0]; rfl)
  refine ⟨_, bgs_steps_cold 80 12 bL (by decide) s hpc hb, ?_, ?_, ?_, SymState.regsPreserved rfl s _, hst.2.2.2, hst.1, hst.2.1, ?_⟩
  · change (if s.getReg .x18 >>> 1 != 1#64 then 0x2ff0#64 else 0x3020#64) = _
    rw [h18, a3]; simp only [decide_eq_true_eq]
  · change s.getReg .x18 >>> 1 = _
    rw [h18, a2]
  · change s.getReg .x30 + 32#64 = _
    rw [h30, bv_ofNat_add _ 32]; unfold mnodeA; congr 1
  · rw [hst.2.2.1, hiBit_zero hm]

theorem pathLoop {hp j u : Nat} (hj : j / 2 ^ u = 1) (hu : u ≤ 6) (h8 : hp % 8 = 0) (hh : hp + 0x1000 ≤ MS_STATE) (h5 : 0x5000 ≤ hp) (P : Nat → Node) (hP : ∀ k < u, InMerkle (P k)) :
    ∀ (m k : Nat) (s : MachineState), k + (m + 1) = u → s.pc = 0x2ff0#64 → s.getReg .x18 = BitVec.ofNat 64 (j / 2 ^ k) → s.getReg .x23 = BitVec.ofNat 64 hp →
      s.getReg .x30 = BitVec.ofNat 64 (mnodeA k) → (∀ i < u, NodeAt s (BitVec.ofNat 64 hp + BitVec.ofNat 64 (32 * (j / 2 ^ i ^^^ 1))) (P i)) →
      ∃ t, ColdSteps s (12 * (m + 1)) (12 * (m + 1)) t ∧ t.pc = 0x3020#64 ∧ RegsPreserved [.x5, .x6, .x7, .x18, .x30] s t ∧
        MemEqOutside [(mnodeA k, mnodeA u)] s t ∧ ∀ i, k ≤ i → i < u → NodeAt t (BitVec.ofNat 64 (mnodeA i)) (P i) := by
  have hj2 : j < 128 := by
    have h := Nat.lt_mul_div_succ j (Nat.two_pow_pos u)
    rw [hj] at h
    have := Nat.pow_le_pow_right (n := 2) (by decide) hu
    omega
  have hlt : ∀ k, j / 2 ^ k < 128 := fun k => (Nat.div_le_self _ _).trans_lt hj2
  have hdiv : ∀ k, j / 2 ^ k / 2 = j / 2 ^ (k + 1) := fun k => by rw [Nat.div_div_eq_div_mul, ← pow_succ]
  intro m
  induction m with
  | zero =>
    intro k s hk hpc h18 h23 h30 hn
    obtain ⟨t, s1, p1, _, _, r1, m1, n1⟩ := pathStep s hpc hp _ k (hlt k) (by omega) h8 hh (P k) h18 h23 h30 (hn k (by omega)) (hP k (by omega))
    obtain rfl : u = k + 1 := by omega
    rw [hdiv, hj, if_neg (by simp)] at p1
    refine ⟨t, s1, p1, r1, m1, fun i h1 h2 => ?_⟩
    obtain rfl : i = k := by omega
    exact n1
  | succ m ih =>
    intro k s hk hpc h18 h23 h30 hn
    obtain ⟨t, s1, p1, a18, a30, r1, m1, n1⟩ := pathStep s hpc hp _ k (hlt k) (by omega) h8 hh (P k) h18 h23 h30 (hn k (by omega)) (hP k (by omega))
    have hne : j / 2 ^ k / 2 ≠ 1 := by
      rw [hdiv]
      intro h
      have e : j / 2 ^ u = j / 2 ^ (k + 1) / 2 ^ (m + 1) := by rw [Nat.div_div_eq_div_mul, ← pow_add]; congr 2; omega
      rw [h, hj, Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega))] at e
      exact absurd e (by decide)
    rw [if_pos hne] at p1
    rw [hdiv] at a18
    have keep : ∀ i < u, NodeAt t (BitVec.ofNat 64 hp + BitVec.ofNat 64 (32 * (j / 2 ^ i ^^^ 1))) (P i) := fun i hi => by
      have := (idx_arith _ (hlt i)).2.2.2
      have h0 := hn i hi
      rw [bv_ofNat_add] at h0 ⊢
      simp only [MS_STATE] at hh
      exact node_frame m1 (by omega) (by simp only [List.forall_mem_singleton]; unfold mnodeA; omega) h0
    obtain ⟨v, s2, p2, r2, m2, n2⟩ := ih (k + 1) t (by omega) p1 a18 ((r1 _ (by decide)).trans h23) a30 keep
    refine ⟨v, by rw [show 12 * (m + 1 + 1) = 12 + 12 * (m + 1) by omega]; exact s1.trans s2, p2, r1.trans r2 (fun _ h => h) (fun _ h => h), ?_, fun i h1 h2 => ?_⟩
    · refine (frame_sub m1 fun n hn => ?_).trans (frame_sub m2 fun n hn => ?_) <;>
      · simp only [List.forall_mem_singleton] at hn ⊢
        unfold mnodeA at *; omega
    · by_cases c : i = k
      · subst c
        exact node_frame m2 (by unfold mnodeA; omega) (by simp only [List.forall_mem_singleton]; unfold mnodeA; omega) n1
      · exact n2 i (by omega) h2

theorem restore_cold3 : ∀ i < 12, ColdPC (0x3140#64 + BitVec.ofNat 64 (4 * i)) :=
  coldRangeBool_spec (pc := 0x3140#64) (n := 12) (by decide +kernel)

/-- `SG_quarter` (signCode 3836..3862) runs cold. -/
theorem quarter_cold : ∀ i < 27, ColdPC (0x4bf0#64 + BitVec.ofNat 64 (4 * i)) :=
  coldRangeBool_spec (pc := 0x4bf0#64) (n := 27) (by decide +kernel)

theorem quarter_steps_cold (i n : Nat) {r : Result}
    (h : symRun {} ((CODE_SG_quarter.drop i).take n) (0x4bf0#64 + BitVec.ofNat 64 (4 * i)) 40 = some r)
    (hin : i + n ≤ CODE_SG_quarter.length) (s : MachineState) (hpc : s.pc = 0x4bf0#64 + BitVec.ofNat 64 (4 * i))
    (ho : r.obligsSafe s)
    (hcs : symRunConstSafe {} ((CODE_SG_quarter.drop i).take n) (0x4bf0#64 + BitVec.ofNat 64 (4 * i)) 40 SymState.init = true := by decide) :
    ColdSteps s r.steps r.cycles (r.toState s) :=
  symRun_psteps_sound h (CodeAt.sub codeAt_SG_quarter i n hin)
    (by have hlen : ((CODE_SG_quarter.drop i).take n).length = n := by simp only [List.length_take, List.length_drop]; omega
        rw [hlen]; exact fun j hj => by
          have hc_len : CODE_SG_quarter.length = 27 := rfl
          rw [BitVec.add_assoc, bv_ofNat_add, show 4 * i + 4 * j = 4 * (i + j) by omega]
          exact quarter_cold (i + j) (by omega))
    s hpc ho hcs

shrincs_block bP := symRun {} ((CODE_bgs_sign.drop 0).take 14) SG_PC_bgs_sign 40
shrincs_block bQ := symRun {} ((CODE_bgs_sign.drop 71).take 2) 0x2fcc#64 40
shrincs_block bE := symRun {} ((CODE_bgs_sign.drop 92).take 9) 0x3020#64 40
shrincs_block bF := symRun {} ((CODE_bgs_sign.drop 99).take 2) 0x303c#64 40
shrincs_block bX := symRun {} ((CODE_restore.drop 3).take 11) 0x3140#64 40

/-! ### Saved registers -/

/-- Writes at number addresses, the last one first. -/
def chain (d : Word) (b : Word) : List (Nat × Word) → Word
  | [] => d
  | (a, v) :: l => if b = BitVec.ofNat 64 a then v else chain d b l

theorem chain_out {d b : Word} : ∀ {l : List (Nat × Word)}, (∀ x ∈ l, b ≠ BitVec.ofNat 64 x.1) → chain d b l = d
  | [], _ => rfl
  | (a, v) :: l, h => by rw [chain, if_neg (h _ List.mem_cons_self)]; exact chain_out fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem chain_get {d : Word} {a : Nat} {v : Word} (ha : a < 2 ^ 64) : ∀ {l : List (Nat × Word)}, (∀ x ∈ l, x.1 < 2 ^ 64 ∧ (x.1 = a → x.2 = v)) →
    (a, v) ∈ l → chain d (BitVec.ofNat 64 a) l = v
  | (a', v') :: l, h, hm => by
    have h0 := h _ List.mem_cons_self
    rw [chain]
    by_cases c : a' = a
    · rw [if_pos (by rw [c])]; exact h0.2 c
    · rw [if_neg]
      · refine chain_get ha (fun x hx => h x (List.mem_cons_of_mem _ hx)) ?_
        rcases List.mem_cons.1 hm with e | e
        · exact absurd (congrArg Prod.fst e).symm c
        · exact e
      · intro e; have := congrArg BitVec.toNat e
        rw [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt h0.1] at this; exact c this.symm

theorem sub_imm (x : Word) (j : Nat) (hj : 0 < j) (h : j ≤ x.toNat) : x + BitVec.ofNat 64 (2 ^ 64 - j) = BitVec.ofNat 64 (x.toNat - j) := by
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega

/-- The frame at `q` and the registers it keeps. -/
def saves (q : Nat) (s : MachineState) : List (Nat × Word) :=
  [(q + 72, s.getReg .x24), (q + 64, s.getReg .x23), (q + 56, s.getReg .x22), (q + 48, s.getReg .x21), (q + 40, s.getReg .x20), (q + 32, s.getReg .x19),
    (q + 24, s.getReg .x18), (q + 16, s.getReg .x9), (q + 8, s.getReg .x8), (q, s.getReg .x1)]

theorem runP (s : MachineState) (hpc : s.pc = SG_PC_bgs_sign) (hsp : StackOK s 224) (hvm : VM_HI + 80 ≤ (s.getReg .x2).toNat) :
    ∃ t, ColdSteps s 14 14 t ∧ t.pc = 0x2ee8#64 ∧ t.getReg .x2 = BitVec.ofNat 64 ((s.getReg .x2).toNat - 80) ∧ t.getReg .x8 = BitVec.ofNat 64 0xa0000 ∧
      t.getReg .x9 = BitVec.ofNat 64 0xa8000 ∧ t.getReg .x22 = BitVec.ofNat 64 14 ∧ RegsPreserved [.x2, .x5, .x8, .x9, .x22] s t ∧
      MemEqOutside [((s.getReg .x2).toNat - 80, (s.getReg .x2).toNat)] s t ∧
      ∀ x ∈ saves ((s.getReg .x2).toNat - 80) s, t.getMem (BitVec.ofNat 64 x.1) = x.2 := by
  obtain ⟨h1, h2, h3⟩ := hsp
  have hM : MEMORY_BYTES < 2 ^ 64 := by decide
  obtain ⟨q, hq⟩ : ∃ q, q + 80 = (s.getReg .x2).toNat := ⟨_, Nat.sub_add_cancel (by omega)⟩
  have eq : (s.getReg .x2).toNat - 80 = q := by omega
  have e : ∀ j, 0 < j → j ≤ 80 → s.getReg .x2 + BitVec.ofNat 64 (2 ^ 64 - j) = BitVec.ofNat 64 (q + (80 - j)) := fun j h0 hj => by
    rw [sub_imm _ j h0 (by omega)]; congr 1; omega
  have ea0  : s.getReg .x2 + 18446744073709551536#64 = BitVec.ofNat 64 q        := e 80 (by decide) (by decide)
  have ea8  : s.getReg .x2 + 18446744073709551544#64 = BitVec.ofNat 64 (q + 8)  := e 72 (by decide) (by decide)
  have ea16 : s.getReg .x2 + 18446744073709551552#64 = BitVec.ofNat 64 (q + 16) := e 64 (by decide) (by decide)
  have ea24 : s.getReg .x2 + 18446744073709551560#64 = BitVec.ofNat 64 (q + 24) := e 56 (by decide) (by decide)
  have ea32 : s.getReg .x2 + 18446744073709551568#64 = BitVec.ofNat 64 (q + 32) := e 48 (by decide) (by decide)
  have ea40 : s.getReg .x2 + 18446744073709551576#64 = BitVec.ofNat 64 (q + 40) := e 40 (by decide) (by decide)
  have ea48 : s.getReg .x2 + 18446744073709551584#64 = BitVec.ofNat 64 (q + 48) := e 32 (by decide) (by decide)
  have ea56 : s.getReg .x2 + 18446744073709551592#64 = BitVec.ofNat 64 (q + 56) := e 24 (by decide) (by decide)
  have ea64 : s.getReg .x2 + 18446744073709551600#64 = BitVec.ofNat 64 (q + 64) := e 16 (by decide) (by decide)
  have ea72 : s.getReg .x2 + 18446744073709551608#64 = BitVec.ofNat 64 (q + 72) := e 8  (by decide) (by decide)
  have hb : bP.res.obligsSafe s := by
    simp only [Result.obligsSafe, bP.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval,
      ea0, ea8, ea16, ea24, ea32, ea40, ea48, ea56, ea64, ea72]
    repeat' apply And.intro
    all_goals exact valid8Safe (by omega) (by omega) (Or.inr (by unfold VM_HI at *; omega))
  have sa := bgs_steps_cold 0 14 bP (by decide) s hpc hb
  set u := bP.res.toState s with hu
  have hm : ∀ b, u.getMem b = chain (s.getMem b) b (saves q s) := fun b => by
    simp only [hu, Result.toState_getMem, bP.res, memEval, Addr.eval, E.eval,
      ea0, ea8, ea16, ea24, ea32, ea40, ea48, ea56, ea64, ea72, saves, chain]
  refine ⟨u, sa, rfl, ?_, rfl, rfl, rfl, SymState.regsPreserved rfl s _, fun b hb => ?_, fun x hx => ?_⟩
  · rw [eq]; exact ea0
  · rw [hm]
    have hb := hb _ List.mem_cons_self
    simp only [eq] at hb
    refine chain_out fun x hx c => ?_
    have hx' : q ≤ x.1 ∧ x.1 < q + 80 := by
      simp only [saves, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega
    rw [c, bv_ofNat_toNat_of_lt (by omega)] at hb; omega
  · rw [eq] at hx
    rw [hm]
    have hr : ∀ y ∈ saves q s, q ≤ y.1 ∧ y.1 < q + 80 := fun y hy => by
      simp only [saves, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega
    refine chain_get (by have := hr x hx; omega) (fun y hy => ⟨by have := hr y hy; omega, fun c => ?_⟩) hx
    simp only [saves, List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | (simp only at c; omega)

/-- Registers that `restore_s8` loads. -/
def backR : List Reg := .x5 :: .x1 :: .x2 :: [.x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24]

theorem runX (u : MachineState) (hpc : u.pc = 0x3140#64) (q : Nat) (s : MachineState) (hq : q + 80 = (s.getReg .x2).toNat)
    (stk80 : StackOK s 80) (hvm : VM_HI + 80 ≤ (s.getReg .x2).toNat)
    (u2 : u.getReg .x2 = BitVec.ofNat 64 q) (u5 : u.getReg .x5 = BitVec.ofNat 64 (q + 80))
    (hs : ∀ x ∈ saves q s, u.getMem (BitVec.ofNat 64 x.1) = x.2) (hk : RegsPreserved (.x2 :: rdClob ++ [.x24]) s u) :
    ∃ v, ColdSteps u 12 12 v ∧ v.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved callerClob s v ∧ (∀ x, v.getMem x = u.getMem x) ∧ RegsPreserved backR u v := by
  obtain ⟨_, h2, h3⟩ := stk80
  have hM : MEMORY_BYTES < 2 ^ 64 := by decide
  have hb : bX.res.obligsSafe u := by
    simp only [Result.obligsSafe, bX.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, u2, bv_ofNat_add]
    repeat' apply And.intro
    all_goals exact valid8Safe (by omega) (by omega) (Or.inr (by unfold VM_HI at *; omega))
  have st1 : ColdSteps u 11 11 (bX.res.toState u) := symRun_psteps_sound bX (CodeAt.sub codeAt_SG_restore 3 11 (by decide))
    (fun j hj => by
      have hlen : ((CODE_restore.drop 3).take 11).length = 11 := by decide
      exact restore_cold3 j (by omega))
    u hpc hb
  set w := bX.res.toState u with hw
  have wp : w.pc = SG_PC_restore + BitVec.ofNat 64 (4 * 14) := rfl
  have st2 := PSteps.of_ret (P := ColdPC) codeAt_SG_restore 14 rfl w wp (by
    rw [wp]; exact restore_cold3 11 (by decide))
  set v := w.setPC (w.getReg .x1 &&& ~~~1#64) with hv
  have mem : ∀ x, v.getMem x = u.getMem x := fun _ => rfl
  have km : ∀ j r, (q + j, s.getReg r) ∈ saves q s → u.getMem (BitVec.ofNat 64 (q + j)) = s.getReg r := fun j r hj => hs _ hj
  have w1 : w.getReg .x1 = s.getReg .x1 := by
    simp only [hw, Result.toState_getReg, RegFile.get, E.eval, bX.res, Addr.eval, memEval, u2]
    exact km 0 .x1 (by simp [saves])
  have w2 : w.getReg .x2 = s.getReg .x2 := by
    simp only [hw, Result.toState_getReg, RegFile.get, E.eval, bX.res]; rw [u5, hq]
    exact BitVec.eq_of_toNat_eq (bv_ofNat_toNat_of_lt (by omega))
  have w8 : w.getReg .x8 = s.getReg .x8 := by
    simp only [hw, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, bX.res, Addr.eval, memEval, u2, bv_ofNat_add]
    exact km 8 .x8 (by simp [saves])
  have w9 : w.getReg .x9 = s.getReg .x9 := by
    simp only [hw, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, bX.res, Addr.eval, memEval, u2, bv_ofNat_add]
    exact km 16 .x9 (by simp [saves])
  have w18 : w.getReg .x18 = s.getReg .x18 := by
    simp only [hw, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, bX.res, Addr.eval, memEval, u2, bv_ofNat_add]
    exact km 24 .x18 (by simp [saves])
  have w19 : w.getReg .x19 = s.getReg .x19 := by
    simp only [hw, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, bX.res, Addr.eval, memEval, u2, bv_ofNat_add]
    exact km 32 .x19 (by simp [saves])
  have w20 : w.getReg .x20 = s.getReg .x20 := by
    simp only [hw, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, bX.res, Addr.eval, memEval, u2, bv_ofNat_add]
    exact km 40 .x20 (by simp [saves])
  have w21 : w.getReg .x21 = s.getReg .x21 := by
    simp only [hw, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, bX.res, Addr.eval, memEval, u2, bv_ofNat_add]
    exact km 48 .x21 (by simp [saves])
  have w22 : w.getReg .x22 = s.getReg .x22 := by
    simp only [hw, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, bX.res, Addr.eval, memEval, u2, bv_ofNat_add]
    exact km 56 .x22 (by simp [saves])
  have w23 : w.getReg .x23 = s.getReg .x23 := by
    simp only [hw, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, bX.res, Addr.eval, memEval, u2, bv_ofNat_add]
    exact km 64 .x23 (by simp [saves])
  have w24 : w.getReg .x24 = s.getReg .x24 := by
    simp only [hw, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, bX.res, Addr.eval, memEval, u2, bv_ofNat_add]
    exact km 72 .x24 (by simp [saves])
  have rw_pre : RegsPreserved [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24] u w :=
    SymState.regsPreserved rfl u _
  have rv_other : ∀ r, r ∉ [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24] → v.getReg r = u.getReg r := fun r hr => by
    change w.getReg r = u.getReg r
    exact rw_pre r hr
  refine ⟨v, st1.trans st2, by change w.getReg .x1 &&& ~~~1#64 = _; rw [w1], fun r hr => ?_, mem, fun r hr => rv_other r ?_⟩
  · by_cases h : r ∈ [Reg.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      change w.getReg r = s.getReg r
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · rw [rv_other r h, hk r] <;> (revert hr h; cases r <;> decide)
  · revert hr; cases r <;> decide

/-! ### A found tree -/

shrincs_block bN := symRun {} ((CODE_bgs_sign.drop 73).take 6) 0x2fd4#64 40
shrincs_block bJ := symRun {} ((CODE_bgs_sign.drop 79).take 1) 0x2fec#64 40
shrincs_block bA := symRun {} ((CODE_SG_quarter.drop 10).take 3) 0x4c18#64 40
shrincs_block bG := symRun {} ((CODE_SG_quarter.drop 13).take 12) 0x4c24#64 40
shrincs_block bZ := symRun {} ((CODE_SG_quarter.drop 25).take 2) 0x4c54#64 40

theorem opening_index (i : Nat) (hi : i < 512) :
    (BitVec.ofNat 64 i ^^^ 1#64) <<< 5 = BitVec.ofNat 64 (32 * (i ^^^ 1)) ∧
    BitVec.ofNat 64 i >>> 1 = BitVec.ofNat 64 (i/2) ∧ i ^^^ 1 < 512 := by
  have b : i ^^^ 1 < 512 := by
    have : (i ^^^ 1) / 2 = i / 2 ^^^ 1 / 2 := Nat.xor_div_two
    simp only [show 1/2 = (0:Nat) from rfl, Nat.xor_zero] at this
    omega
  refine ⟨?_,?_,b⟩
  · rw [show (BitVec.ofNat 64 i ^^^ 1#64) = BitVec.ofNat 64 (i ^^^ 1) from by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_xor,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega)],
        bv_shl_ofNat_eq _ 5 (by decide) (by omega),Nat.mul_comm]; rfl
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega),Nat.shiftRight_eq_div_pow]

theorem copyOpening {s : MachineState} {i a : Nat} {nd : Node}
    (hi : i < 512) (ha : a = 0x2040 ∨ a = 0x2020) (pc : s.pc = 0x4c24#64)
    (x18 : s.getReg .x18 = BitVec.ofNat 64 i) (x28 : s.getReg .x28 = 0x730000#64)
    (x29 : s.getReg .x29 = BitVec.ofNat 64 a) (x31 : s.getReg .x31 = 0x2000#64)
    (h : NodeAt s (BitVec.ofNat 64 (0x730000 + 32*(i ^^^ 1))) nd) :
    ∃ t, ColdSteps s 12 12 t ∧ t.pc = (if a = 0x2040 then 0x4c24#64 else 0x4c54#64) ∧
      t.getReg .x18 = BitVec.ofNat 64 (i/2) ∧ t.getReg .x29 = BitVec.ofNat 64 (a-32) ∧
      RegsPreserved [.x5,.x6,.x7,.x10,.x18,.x29] s t ∧ MemEqOutside [(a,a+32)] s t ∧
      NodeAt t (BitVec.ofNat 64 a) nd := by
  obtain ⟨e,g,b⟩ := opening_index i hi
  have src : s.getReg .x28 + (s.getReg .x18 ^^^ 1#64) <<< 5 = BitVec.ofNat 64 (0x730000 + 32*(i ^^^ 1)) := by
    rw [x28,x18,e]; exact bv_ofNat_add 0x730000 _
  have ok : bG.res.obligsSafe s := by
    simp only [Result.obligsSafe,bG.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,BinOp.eval]
    change safeAccessValid (s.getReg .x29 + 16#64) 8 = true ∧ safeAccessValid (s.getReg .x29 + 8#64) 8 = true ∧
      safeAccessValid (s.getReg .x29 + 0#64) 8 = true ∧
      safeAccessValid (s.getReg .x28 + (s.getReg .x18 ^^^ 1#64) <<< 5 + 16#64) 8 = true ∧
      safeAccessValid (s.getReg .x28 + (s.getReg .x18 ^^^ 1#64) <<< 5 + 8#64) 8 = true ∧
      safeAccessValid (s.getReg .x28 + (s.getReg .x18 ^^^ 1#64) <<< 5 + 0#64) 8 = true
    rw [src,x29]; simp only [bv_ofNat_add _ 16,bv_ofNat_add _ 8,BitVec.add_zero]
    refine ⟨valid8Safe ?_ ?_ (Or.inl ?_),valid8Safe ?_ ?_ (Or.inl ?_),valid8Safe ?_ ?_ (Or.inl ?_),
      valid8Safe ?_ ?_ (Or.inl ?_),valid8Safe ?_ ?_ (Or.inl ?_),valid8Safe ?_ ?_ (Or.inl ?_)⟩ <;>
      (try unfold MEMORY_BYTES) <;> (try unfold VM_LO) <;> omega
  have st := sto3 (s := s) (t := bG.res.toState s) (a := a) (x := nodeLo0 nd) (y := nodeLo1 nd)
    (z := BitVec.ofNat 64 (nodeHiBit nd)) (by omega) (fun w => by
      have z : s.getReg .x29 + 0#64 = BitVec.ofNat 64 a := (BitVec.add_zero _).trans x29
      refine Eq.trans ?_ (congrArg (fun q => if w = BitVec.ofNat 64 a + 16#64 then BitVec.ofNat 64 (nodeHiBit nd) else
        if w = BitVec.ofNat 64 a + 8#64 then nodeLo1 nd else if w = q then nodeLo0 nd else s.getMem w) z)
      rw [← x29,← h.1,← h.2.1,← h.2.2,← src]; rfl)
  refine ⟨_,quarter_steps_cold 13 12 bG (by decide) s pc ok,?_,?_,?_,
    SymState.regsPreserved rfl s _,st.2.2.2,st.1,st.2.1,st.2.2.1⟩
  · simp only [Result.toState,SymState.toState,bG.res,E.eval,BinOp.eval,x29,x31]
    rcases ha with rfl | rfl <;> decide
  · change s.getReg .x18 >>> 1 = _
    rw [x18,g]
  · change s.getReg .x29 + 0xffffffffffffffe0#64 = _
    rw [x29]; rcases ha with rfl | rfl <;> decide

theorem runGuards (s : MachineState) (hpc : s.pc = 0x2fd4#64) {j n : Nat} {lo hi : Node}
    (hj : j < 512) (h18 : s.getReg .x18 = BitVec.ofNat 64 j) (h23 : s.getReg .x23 = 0xb0000#64)
    (nc : s.getMem (0xb0000#64 + BitVec.ofNat 64 (32*j+24)) = BitVec.ofNat 64 n)
    (high : NodeAt s (BitVec.ofNat 64 (0x730000 + 32*(j/2 ^^^ 1))) hi)
    (low : NodeAt s (BitVec.ofNat 64 (0x730000 + 32*(j ^^^ 1))) lo) :
    ∃ t, ColdSteps s (6+1+3+12+12+2) (6+1+3+12+12+2) t ∧ t.pc = 0x2ff0#64 ∧
      t.getReg .x18 = BitVec.ofNat 64 (j/4) ∧ t.getReg .x30 = BitVec.ofNat 64 (mnodeA 0) ∧
      RegsPreserved (.x18 :: callerClob) s t ∧ MemEqOutside [(0x1a40,0x1a48),(0x2020,0x2060)] s t ∧
      NonceAt t 4 n ∧ NodeAt t 0x2020#64 hi ∧ NodeAt t 0x2040#64 lo := by
  have ea : s.getReg .x23 + s.getReg .x18 <<< 5 + 24#64 = 0xb0000#64 + BitVec.ofNat 64 (32*j+24) := by
    rw [h23,h18,bv_shl_ofNat_eq j 5 (by decide) (by omega),BitVec.add_assoc,bv_ofNat_add _ 24,Nat.mul_comm]; rfl
  have ok : bN.res.obligsSafe s := by
    simp only [Result.obligsSafe,bN.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,BinOp.eval]
    change safeAccessValid (s.getReg .x23 + s.getReg .x18 <<< 5 + 24#64) 8 = true
    rw [ea,bv_ofNat_add 0xb0000]; refine valid8Safe ?_ ?_ (Or.inl ?_) <;> (try unfold MEMORY_BYTES) <;> (try unfold VM_LO) <;> omega
  have sn := bgs_steps_cold 73 6 bN (by decide) s hpc ok
  have sj := bgs_steps_cold 79 1 bJ (by decide) (bN.res.toState s) rfl trivial
  have sa := quarter_steps_cold 10 3 bA (by decide) (bJ.res.toState (bN.res.toState s)) rfl trivial
  let u := bA.res.toState (bJ.res.toState (bN.res.toState s))
  have s1 : ColdSteps s (6+1+3) (6+1+3) u := (sn.trans sj).trans sa
  have r1 : RegsPreserved callerClob s u := by
    have r : RegsPreserved callerClob s (bN.res.toState s) := SymState.regsPreserved rfl s _
    have rj : RegsPreserved callerClob (bN.res.toState s) (bJ.res.toState (bN.res.toState s)) := SymState.regsPreserved rfl _ _
    exact (r.trans rj (c := callerClob) (fun _ h => h) (fun _ h => h)).trans (SymState.regsPreserved rfl (bJ.res.toState (bN.res.toState s)) _ :
      RegsPreserved callerClob (bJ.res.toState (bN.res.toState s)) u) (fun _ h => h) (fun _ h => h)
  have f1 : ∀ a, u.getMem a = if a = 0x1a40#64 then BitVec.ofNat 64 n else s.getMem a := fun a => by
    rw [← nc,← ea]; rfl
  have f : MemEqOutside [(0x1a40,0x1a48)] s u := fun a ha => by
    rw [f1,if_neg]; rintro rfl; have := ha _ List.mem_cons_self; simp at this
  have un : u.getMem 0x1a40#64 = BitVec.ofNat 64 n := by rw [f1,if_pos rfl]
  have pc : u.pc = 0x4c24#64 := rfl
  have b : u.getReg .x28 = 0x730000#64 := rfl
  have d : u.getReg .x29 = 0x2040#64 := rfl
  have e : u.getReg .x30 = 0x3000#64 := rfl
  have g : u.getReg .x31 = 0x2000#64 := rfl
  clear sn sj sa f1
  generalize hu : u = v at s1 r1 f un pc b d e g
  have b0 := (opening_index j hj).2.2
  have b1 := (opening_index (j/2) (by omega)).2.2
  obtain ⟨w,sw,pw,w18,w29,rw',fw,low'⟩ := copyOpening (a := 0x2040) hj (.inl rfl) pc
    ((r1 _ (by decide)).trans h18) b d g (node_frame f (by omega) (by simp only [List.forall_mem_singleton]; omega) low)
  obtain ⟨z,sz,pz,z18,_,rz,fz,high'⟩ := copyOpening (a := 0x2020) (by omega) (.inr rfl) pw w18
    ((rw' _ (by decide)).trans b) w29 ((rw' _ (by decide)).trans g)
    (node_frame fw (by omega) (by simp only [List.forall_mem_singleton]; omega)
      (node_frame f (by omega) (by simp only [List.forall_mem_singleton]; omega) high))
  have endpc : z.pc = 0x4c54#64 := pz
  have last := quarter_steps_cold 25 2 bZ (by decide) z endpc trivial
  have r : RegsPreserved [.x30] z (bZ.res.toState z) := SymState.regsPreserved rfl z _
  have mem : ∀ a, (bZ.res.toState z).getMem a = z.getMem a := fun _ => rfl
  rw [Nat.div_div_eq_div_mul] at z18
  refine ⟨_,((s1.trans sw).trans sz).trans last,rfl,(r _ (by decide)).trans z18,?_,?_,?_,?_,
    NodeAt.same mem high',NodeAt.same mem (node_frame fz (by decide) (by simp) low')⟩
  · change z.getReg .x30 + 160#64 = _
    rw [rz _ (by decide),rw' _ (by decide),e]; rfl
  · exact ((r1.trans rw' (c := .x18 :: callerClob) (by decide) (by decide)).trans rz (fun _ h => h) (by decide)).trans r (fun _ h => h) (by decide)
  · intro a ha
    simp only [List.forall_mem_cons] at ha
    rw [mem,fz a (by simp only [List.forall_mem_singleton];omega),fw a (by simp only [List.forall_mem_singleton];omega)]
    exact f a (by simpa using ha.1)
  · exact (mem _).trans ((getMem_frame (n := 0x1a40) fz (by decide) (by simp)).trans
      ((getMem_frame (n := 0x1a40) fw (by decide) (by simp)).trans un))

/-- The nonce is indexed by the quarter. The ordinary path starts two levels higher. -/
theorem runFound (s : MachineState) (hpc : s.pc = 0x2fd4#64) {q : Nat} {gd : GoodDigest} {p : VT × VT}
    (h : PairFAt s 0xb0000#64 gd.pos.uLog p) (g : Node) (eds : List Node)
    (h2 : s.getReg .x2 = BitVec.ofNat 64 q) (h18 : s.getReg .x18 = BitVec.ofNat 64 (quarterIdx gd))
    (h23 : s.getReg .x23 = 0xb0000#64) :
    let f := openFts gd p g eds
    let k := 36 + 12 * gd.pos.uLog + 9
    ∃ v, ColdSteps s k k v ∧ v.pc = 0x3140#64 ∧ v.getReg .x5 = BitVec.ofNat 64 (q + 80) ∧ v.getReg .x16 = 1#64 ∧
      NodeRegs v .x10 .x11 .x12 p.1.val ∧ NodeRegs v .x13 .x14 .x15 p.2.val ∧ RegsPreserved (.x18 :: callerClob) s v ∧
      MemEqOutside [(0x1a40,0x1a48),(0x2020,0x2060),(mnodeA 0,mnodeA gd.pos.uLog)] s v ∧ NonceAt v 4 f.nonce ∧
      NodeAt v 0x2020#64 (f.edges.getD 0 0) ∧ NodeAt v 0x2040#64 (f.edges.getD 1 0) ∧
      (∀ k < gd.pos.uLog, NodeAt v (BitVec.ofNat 64 (mnodeA k)) (f.path.getD k 0)) ∧
      InMerkle p.1.val ∧ InMerkle p.2.val := by
  let f := openFts gd p g eds
  obtain ⟨_,hj,hdiv,_⟩ := quarter_bounds gd
  obtain ⟨nc,high,low,paths,i1⟩ := opens_pair gd h g eds
  obtain ⟨u,s1,p1,a18,a30,r1,f1,nu,hu,lu⟩ := runGuards s hpc hj h18 h23 nc high low
  have hU := uLog_mem gd.pos
  have hj' : quarterIdx gd / 4 / 2 ^ gd.pos.uLog = 1 := by
    rw [Nat.div_div_eq_div_mul,Nat.mul_comm,← show (2:Nat)^2 = 4 from rfl,← pow_add]; exact hdiv
  have kp : ∀ {k : Nat} {z : Node}, k < 128 → NodeAt s (0xb0000#64 + BitVec.ofNat 64 (32*k)) z →
      NodeAt u (0xb0000#64 + BitVec.ofNat 64 (32*k)) z := fun hk h => by
    rw [bv_ofNat_add 0xb0000] at h ⊢
    exact node_frame f1 (by omega) (by simp only [List.forall_mem_cons]; exact ⟨by omega, by omega, by simp⟩) h
  obtain ⟨n,hn⟩ : ∃ n, n+1 = gd.pos.uLog := ⟨gd.pos.uLog-1,by omega⟩
  obtain ⟨v,s2,p2,r2,m2,n2⟩ := pathLoop (hp := 0xb0000) hj' (by omega) rfl (by decide) (by decide)
    (fun k => f.path.getD k 0) (fun k hk => (paths k hk).2) n 0 u (by omega) p1
    (by rw [pow_zero,Nat.div_one]; exact a18) ((r1 _ (by decide)).trans h23) a30
    fun i hi => kp (idx_arith _ ((Nat.div_le_self _ _).trans_lt (by omega))).2.2.2 (paths i hi).1
  rw [hn] at s2
  have v23 : v.getReg .x23 = BitVec.ofNat 64 0xb0000 := (r2 _ (by decide)).trans ((r1 _ (by decide)).trans h23)
  have v2 : v.getReg .x2 = BitVec.ofNat 64 q := (r2 _ (by decide)).trans ((r1 _ (by decide)).trans h2)
  have top : ∀ k z, k < 128 → NodeAt s (0xb0000#64 + BitVec.ofNat 64 (32*k)) z → NodeAt v (BitVec.ofNat 64 (0xb0000+32*k)) z := fun k z hk a => by
    have := kp hk a
    rw [bv_ofNat_add 0xb0000] at this
    exact node_frame m2 (by omega) (by simp only [List.forall_mem_singleton]; unfold mnodeA; omega) this
  have t1 := top 2 _ (by decide) (vt_node h.left)
  have t2 := top 3 _ (by decide) (vt_node h.right)
  have o3 : bE.res.obligsSafe v := by
    simp only [Result.obligsSafe, bE.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval]
    have w : ∀ j, j % 8 = 0 → j ≤ 104 → safeAccessValid (v.getReg .x23 + BitVec.ofNat 64 j) 8 = true := fun j a b => by
      rw [v23, bv_ofNat_add]; exact valid8Safe (by omega) (by unfold MEMORY_BYTES; omega) (Or.inl (by unfold VM_LO; omega))
    exact ⟨w 104 rfl (by decide), w 96 rfl (by decide), w 72 rfl (by decide), w 64 rfl (by decide)⟩
  have e : ∀ j, v.getMem (v.getReg .x23 + BitVec.ofNat 64 j) = v.getMem (BitVec.ofNat 64 (0xb0000 + j)) := fun j => by rw [v23, bv_ofNat_add]
  have b1 := t1.2.1
  have b2 := t2.2.1
  rw [bv_ofNat_add _ 8] at b1 b2
  refine ⟨_, (s1.trans s2).trans (bgs_steps_cold 92 9 bE (by decide) v p2 o3), rfl, (congrArg (· + 80#64) v2).trans (bv_ofNat_add q 80), rfl,
    ⟨(e 64).trans t1.1, (e 72).trans b1, ?_⟩, ⟨(e 96).trans t2.1, (e 104).trans b2, ?_⟩, ?_, ?_, ?_, ?_,?_,fun k hk => NodeAt.same (fun _ => rfl) (n2 k (Nat.zero_le _) hk),i1⟩
  · rw [hiBit_zero i1.1]; rfl
  · rw [hiBit_zero i1.2]; rfl
  · exact (r1.trans r2 (c := .x18 :: callerClob) (by decide) (by decide)).trans (SymState.regsPreserved rfl v _ : RegsPreserved callerClob v _) (fun _ h => h) (by decide)
  · intro b hb
    simp only [List.forall_mem_cons] at hb
    exact (m2 b (by simpa using hb.2.2.1)).trans (f1 b (by simp only [List.forall_mem_cons]; exact ⟨hb.1,hb.2.1,by simp⟩))
  · exact (getMem_frame (n := 0x1a40) m2 (by decide) (by simp only [List.forall_mem_singleton]; unfold mnodeA; omega)).trans nu
  · exact NodeAt.same (fun _ => rfl) (node_frame (n := 0x2020) m2 (by decide) (by simp [mnodeA]) hu)
  · exact NodeAt.same (fun _ => rfl) (node_frame (n := 0x2040) m2 (by decide) (by simp [mnodeA]) lu)

end ShrincsGolfCandidate.S2769.Machine.FtsSignP
end FoldFtsSignTop

section FoldFtsSignMain

/-! # `bgs_sign`: the whole routine

`bgsSign_hyb`: `BgsSpecHyb` from the hybrid specs of `ms_search` (`MsUFSpecHyb`: the few-time top offers its pairs to layer 0),
`bgs_build_owner` (`OwnerSpecHyb`), the row pass (`PassSpecHyb`) and `unrank_cw` (`UnrankSpecHyb`). PR 898: round 0 keeps four
pairs per owner, the quarter nonce selects two guard openings (`SG_quarter`).
 -/

namespace ShrincsGolfCandidate.S2769.Machine.FtsSignP

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.SgVm ShrincsGolfCandidate.S2769.Machine.SgNat ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.HybridSafe

set_option maxRecDepth 16000

theorem eEnd15 : eEnd 15 = 46 := by decide
/-- All that the routine writes (guest memory view). -/
abbrev outR (s : MachineState) (gd : GoodDigest) : List (Nat × Nat) :=
  [(0x1000, 0x1060), (0x1240, 0x1310), (0x1a40, 0x1a48), (slotA 0, slotA 47), (mnodeA 0, mnodeA gd.pos.uLog), (0x4500, 0x4540),
    (ADDR_UB, ADDR_UB + 0xb8), (0x5c200, 0x5c600), (0xa0000,0xf0000), (MS_STATE,0x620000), (0x640000,0x740000), stk s 272]
/-- What it returns. -/
abbrev outV (t : MachineState) (gd : GoodDigest) (r : Option (FtsOut × List Nat)) : Prop :=
  match r with
  | none => t.getReg .x16 = 0#64
  | some (f, d0) => t.getReg .x16 = 1#64 ∧ NodeRegs t .x10 .x11 .x12 f.top.1 ∧ NodeRegs t .x13 .x14 .x15 f.top.2 ∧ FtsInMem t gd f ∧ WDigs t d0 (htL 0) ∧
      InMerkle f.top.1 ∧ InMerkle f.top.2

/-! ### What the search of the top reads besides its table and heap -/

theorem up0_frame {rs : List (Nat × Nat)} {s t : MachineState} {m : Word} (h : Up0At s m) (hm : MemEqOutside rs s t) (h2 : (t.getReg .x2).toNat ≤ m.toNat)
    (hd : ∀ n, m.toNat ≤ n ∨ 0x28000 ≤ n ∧ n < 0x40000 → ∀ r ∈ rs, n < r.1 ∨ r.2 ≤ n) : Up0At t m := by
  have hM : MEMORY_BYTES < 2 ^ 64 := by decide
  have hi := h.hi
  refine ⟨fun i hi' => ?_, h.al, h2, h.hi, fun k hk x hx => ?_⟩
  · have e : (m + BitVec.ofNat 64 (8 * i)).toNat = m.toNat + 8 * i := by
      rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; exact Nat.mod_eq_of_lt (by omega)
    rw [← h.row i hi']
    exact hm _ (by rw [e]; exact hd _ (Or.inl (by omega)))
  · have hV : htV 0 ≤ 441 := by decide
    have hA : dpA 0 = 0x28000 := rfl
    rw [← h.dp k hk x hx]
    rw [hA] at *
    exact getMem_frame hm (by omega) (hd _ (Or.inr ⟨by omega, by omega⟩))

theorem ubf_frame {rs : List (Nat × Nat)} {s t : MachineState} {tr lf cr : Nat} {m : Word} (h : UBFAt s tr lf cr m) (hm : MemEqOutside rs s t)
    (hd : ∀ n, 0x4900 ≤ n → n < 0x4998 → ∀ r ∈ rs, n < r.1 ∨ r.2 ≤ n) : UBFAt t tr lf cr m := by
  have hA : ADDR_UB = 0x4900 := rfl
  have q : ∀ k, k < 0x98 → t.getMem (ubA k) = s.getMem (ubA k) := fun k hk => getMem_frame hm (by omega) (hd _ (by omega) (by omega))
  exact ⟨(q 0 (by decide)).trans h.hdr, (q 8 (by decide)).trans h.tree, (q 48 (by decide)).trans h.z0, (q 56 (by decide)).trans h.z1,
    (q 96 (by decide)).trans h.carry, (q 104 (by decide)).trans h.row, (q 112 (by decide)).trans h.offers, (q 120 (by decide)).trans h.refused,
    (q 144 (by decide)).trans h.state⟩

theorem wdigs_frame {rs : List (Nat × Nat)} {s t : MachineState} {ds : List Nat} (h : WDigs s ds (htL 0)) (hm : MemEqOutside rs s t)
    (hd : ∀ n, 0x1260 ≤ n → n < 0x1310 → ∀ r ∈ rs, n < r.1 ∨ r.2 ≤ n) : WDigs t ds (htL 0) := fun c hc => by
  have hL : htL 0 ≤ 22 := by decide
  rw [← h c hc, show ADDR_WOTS_DIGS = BitVec.ofNat 64 0x1260 from rfl, bv_ofNat_add]
  exact getMem_frame hm (by omega) (hd _ (by omega) (by omega))

shrincs_block bI := symRun {} ((CODE_bgs_sign.drop 55).take 4) 0x2f8c#64 40
shrincs_block bH := symRun {} ((CODE_bgs_sign.drop 59).take 3) 0x2f9c#64 40
shrincs_block bS := symRun {} (CODE_SG_quarter.take 10) 0x4bf0#64 40
shrincs_block bT := symRun {} ((CODE_bgs_sign.drop 62).take 4) 0x2fa8#64 40
shrincs_block bU := symRun {} ((CODE_bgs_sign.drop 66).take 1) 0x2fb8#64 40
shrincs_block bV := symRun {} ((CODE_bgs_sign.drop 67).take 1) 0x2fbc#64 40
shrincs_block bW := symRun {} ((CODE_bgs_sign.drop 68).take 1) 0x2fc0#64 40
shrincs_block bY := symRun {} ((CODE_bgs_sign.drop 69).take 2) 0x2fc4#64 40

theorem table (t : MachineState) (pc : t.pc = 0x2fa8#64) {L : Nat} (h : L = 4 ∨ L = 5 ∨ L = 6)
    (tx : t.getReg .x24 = BitVec.ofNat 64 L) :
    ∃ w k, k ≤ 9 ∧ ColdSteps t k k w ∧ w.pc = SG_PC_ms_search ∧ w.getReg .x1 = 0x2fcc#64 ∧
      w.getReg .x10 = BitVec.ofNat 64 (RO_MS + 8 * msOffset L) ∧ w.getReg .x11 = t.getReg .x23 ∧
      RegsPreserved [.x1,.x6,.x10,.x11] t w ∧ ∀ a, w.getMem a = t.getMem a := by
  let C := [Reg.x1,.x6,.x10,.x11]
  have tr : ∀ {a b c}, RegsPreserved C a b → RegsPreserved C b c → RegsPreserved C a c :=
    fun r s => r.trans s (fun _ h => h) (fun _ h => h)
  have f : ∀ (u : MachineState) k, k ≤ 7 → ColdSteps t k k u → u.pc = 0x2fc4#64 →
      u.getReg .x10 = BitVec.ofNat 64 (RO_MS + 8 * msOffset L) →
      RegsPreserved C t u → (∀ a, u.getMem a = t.getMem a) →
      ∃ w k, k ≤ 9 ∧ ColdSteps t k k w ∧ w.pc = SG_PC_ms_search ∧ w.getReg .x1 = 0x2fcc#64 ∧
        w.getReg .x10 = BitVec.ofNat 64 (RO_MS + 8 * msOffset L) ∧ w.getReg .x11 = t.getReg .x23 ∧
        RegsPreserved C t w ∧ ∀ a, w.getMem a = t.getMem a := fun u k hk su pu x r m =>
    ⟨_,k+2,by omega,su.trans (bgs_steps_cold 69 2 bY (by decide) u pu trivial),rfl,rfl,x,
      r .x23 (by decide),tr r (SymState.regsPreserved rfl _ _),m⟩
  have st := bgs_steps_cold 62 4 bT (by decide) t pc trivial
  have rt : RegsPreserved C t (bT.res.toState t) := SymState.regsPreserved rfl _ _
  have pt : (bT.res.toState t).pc = if L = 4 then 0x2fc4#64 else 0x2fb8#64 := by
    simp only [Result.toState,SymState.toState,bT.res,E.eval,BinOp.eval,tx]
    rcases h with rfl | rfl | rfl <;> decide
  by_cases a : L = 4
  · subst L; exact f _ 4 (by decide) st pt rfl rt (fun _ => rfl)
  rw [if_neg a] at pt
  have su := bgs_steps_cold 66 1 bU (by decide) _ pt trivial
  let v := bU.res.toState (bT.res.toState t)
  have ru : RegsPreserved C t v := tr rt (SymState.regsPreserved rfl _ _)
  have pu : v.pc = if L = 5 then 0x2fc0#64 else 0x2fbc#64 := by
    have tt : (bT.res.toState t).getReg .x6 = t.getReg .x24 + 0xfffffffffffffffb#64 := rfl
    have pu' : ∀ s : MachineState, (bU.res.toState s).pc = if CmpOp.eq.eval (s.getReg .x6) 0#64 then 0x2fc0#64 else 0x2fbc#64 := fun _ => rfl
    unfold v; rw [pu',tt,tx]
    rcases (show L = 5 ∨ L = 6 by omega) with rfl | rfl <;> decide
  by_cases b : L = 5
  · subst L
    exact f _ 6 (by decide) ((st.trans su).trans (bgs_steps_cold 68 1 bW (by decide) v pu trivial))
      rfl rfl (tr ru (SymState.regsPreserved rfl _ _)) (fun _ => rfl)
  obtain rfl : L = 6 := by omega
  have sv := bgs_steps_cold 67 1 bV (by decide) v pu trivial
  have sw := bgs_steps_cold 68 1 bW (by decide) (bV.res.toState v) rfl trivial
  refine f _ 7 (by decide) (((st.trans su).trans sv).trans sw) rfl ?_
    (tr (tr ru (SymState.regsPreserved rfl _ _)) (SymState.regsPreserved rfl _ _)) (fun _ => rfl)
  change 0xfff1f0#64 + 0xfffffffffffff8c0#64 + 640#64 = _
  decide

theorem digits_zero (gd : GoodDigest) (d : Nat) (hd : d < 2) :
    (gd.ch.digits 0).getD d 0 ≤ CodeW.cap 0 d := by
  rw [CodeW.Choice.digits, dif_pos (by decide : 0 < 15)]
  have hk : (gd.ch.wd ⟨0, by decide⟩).val < (CodeW.words 0).length := by
    rw [CodeW.words_length 0 (by decide)]; exact (gd.ch.wd ⟨0, by decide⟩).isLt
  obtain ⟨hl, _, h⟩ := CodeW.words_spec 0 (by decide) (CodeW.digitsOf 0 (gd.ch.wd ⟨0,by decide⟩).val)
    (by rw [CodeW.digitsOf,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk]; exact List.getElem_mem hk)
  exact h d (by rw [hl]; exact lt_of_lt_of_le hd (by decide))

/-- Select the quarter, stage the first two digits and call the F table. -/
theorem runI (u : MachineState) (hpc : u.pc = 0x2f8c#64) (gd : GoodDigest)
    (h18 : u.getReg .x18 = BitVec.ofNat 64 (gd.owner 0))
    (h21 : u.getReg .x21 = BitVec.ofNat 64 gd.pos.U) (hL : u.getMem 0x1118#64 = BitVec.ofNat 64 gd.pos.uLog)
    (hp : u.getMem 0x10e0#64 = BitVec.ofNat 64 gd.pos.nat)
    (lf : u.getMem 0x1400#64 = BitVec.ofNat 64 (gd.ch.leaf 0)) (fd : FDigs u 0 (gd.ch.digits 0)) :
    ∃ w k, k ≤ 26 ∧ ColdSteps u k k w ∧ w.pc = SG_PC_ms_search ∧ w.getReg .x1 = 0x2fcc#64 ∧
      w.getReg .x10 = BitVec.ofNat 64 (RO_MS + 8 * msOffset gd.pos.uLog) ∧
      w.getReg .x11 = 0xb0000#64 ∧ w.getReg .x23 = 0xb0000#64 ∧
      w.getReg .x12 = BitVec.ofNat 64 gd.pos.nat ∧ w.getReg .x18 = BitVec.ofNat 64 (quarterIdx gd) ∧
      RegsPreserved (.x18 :: .x23 :: .x24 :: callerClob) u w ∧ MemEqOutside [(0x4998,0x49a8)] u w ∧
      ∀ d < 2, (gd.ch.digits 0).getD d 0 ≤ CodeW.cap 0 d ∧
        w.getMem (ubA (152+8*d)) = BitVec.ofNat 64 ((gd.ch.digits 0).getD d 0) := by
  have si := bgs_steps_cold 55 4 bI (by decide) u hpc trivial
  have sh := bgs_steps_cold 59 3 bH (by decide) (bI.res.toState u) rfl trivial
  let v := bH.res.toState (bI.res.toState u)
  have ss := quarter_steps_cold 0 10 bS (by decide) v rfl (by
    simp only [Result.obligsSafe,bS.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,show v.getReg .x5 = 0x10e0#64 from rfl]
    decide)
  let t := bS.res.toState v
  let C := Reg.x18 :: .x23 :: .x24 :: callerClob
  have ri : RegsPreserved C u (bI.res.toState u) := SymState.regsPreserved rfl _ _
  have rh : RegsPreserved C (bI.res.toState u) v := SymState.regsPreserved rfl _ _
  have rs : RegsPreserved C v t := SymState.regsPreserved rfl _ _
  have tx : t.getReg .x24 = BitVec.ofNat 64 gd.pos.uLog := hL
  have mt : ∀ a, t.getMem a =
      if a = 0x49a0#64 then u.getMem 0x1248#64 else if a = 0x4998#64 then u.getMem 0x1240#64 else u.getMem a := fun _ => rfl
  obtain ⟨w,k,hk,st,pw,w1,w10,w11,rt,mw⟩ := table t rfl (uLog_mem gd.pos) tx
  refine ⟨w,17+k,by omega,((si.trans sh).trans ss).trans st,pw,w1,w10,w11,rt _ (by decide),
    (rt _ (by decide)).trans hp,(rt _ (by decide)).trans ?_,
    ((ri.trans rh (c := C) (fun _ h => h) (fun _ h => h)).trans rs (c := C) (fun _ h => h) (fun _ h => h)).trans rt (fun _ h => h) (by decide),?_,fun d hd => ⟨digits_zero gd d hd,?_⟩⟩
  · change ((u.getReg .x18 + u.getReg .x21) <<< 2) + (u.getMem 0x1400#64 >>> 2) = _
    have hl : gd.ch.leaf 0 < 16 := by rw [CodeW.Choice.leaf,dif_pos (by decide : 0 < 15)]; exact (gd.ch.lf ⟨0,by decide⟩).isLt
    have e : BitVec.ofNat 64 (gd.ch.leaf 0) >>> 2 = BitVec.ofNat 64 (gd.ch.leaf 0 / 4) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega),Nat.shiftRight_eq_div_pow]
    have h := (quarter_bounds gd).2.1
    unfold quarterIdx at *
    rw [h18,h21,lf,e,bv_ofNat_add,bv_shl_ofNat_eq _ 2 (by decide) (by omega),bv_ofNat_add]; congr 1; omega
  · intro a ha
    rw [mw,mt,if_neg,if_neg] <;> rintro rfl <;> have := ha _ List.mem_cons_self <;> simp at this
  · rw [mw]
    rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
    · exact fd 0 (by decide)
    · exact fd 1 (by decide)

theorem pos_nat_lt (p : HTPos) : p.nat < 2 ^ 40 := by
  have h0 : p.lf0.val < 512 := p.lf0.isLt
  have h1 : p.lf1.val < 992 := p.lf1.isLt
  have h2 : p.lf2.val < 512 := p.lf2.isLt
  have h3 : p.lf3.val < 412 := p.lf3.isLt
  unfold HTPos.nat; omega

theorem pair_same {s t : MachineState} {heap : Word} {u : Nat} {p : VT × VT}
    (m : ∀ a, t.getMem a = s.getMem a) (h : PairFAt s heap u p) : PairFAt t heap u p := by
  have v : ∀ (x : VT) (i : Nat), VTAt s heap x i → VTAt t heap x i := by
    intro x
    induction x with
    | low => exact fun i h => ⟨NodeAt.same m h.1, (m _).trans h.2⟩
    | up _ _ _ _ l r => exact fun i h => ⟨NodeAt.same m h.1,l _ h.2.1,r _ h.2.2⟩
  have a : ∀ (x : VT) (k i : Nat), MidAt s x k i → MidAt t x k i := by
    intro x
    induction x with
    | low => exact fun k i h => NodeAt.same m h
    | up _ _ _ _ l r => exact fun k i h => ⟨fun e => NodeAt.same m (h.1 e),l _ _ h.2.1,r _ _ h.2.2⟩
  exact ⟨h.fit,v _ _ h.left,v _ _ h.right,a _ _ _ h.mids.1,a _ _ _ h.mids.2⟩

/-- Abstract `HybRun` specification of `ms_search` on the few-time top (`SG_PC_ms_search`, hot slot 222); PR 898's `MsUFSpec`
with the VM costs of `SgNat.MsUFSpecNat`. -/
def MsUFSpecHyb : Prop :=
  ∀ (s : MachineState) (pos tr lf cr u : Nat) (tops : List (Node × Node)) (ds : List Nat) (m tab heap : Word), s.pc = SG_PC_ms_search → 4 ≤ u → u ≤ 6 → pos < 2 ^ 40 → tr < 2 ^ 64 →
    lf < htN 0 → cr < htCarryT 0 → UBFAt s tr lf cr m → Up0At s m →
    MsTabAt s tab u → tab.toNat % 8 = 0 → (s.getReg .x2).toNat ≤ tab.toNat → tab.toNat + 8 * msCount u ≤ MEMORY_BYTES →
    heap = 0xb0000#64 →
    (∀ d < 2, ds.getD d 0 ≤ cap 0 d ∧ s.getMem (ubA (152 + 8 * d)) = BitVec.ofNat 64 (ds.getD d 0)) →
    (∀ i < tip0 u, NodeAt s (BitVec.ofNat 64 (0xc0000 + 64 * i)) (tops.getD i 0).1 ∧
      NodeAt s (BitVec.ofNat 64 (0xc0020 + 64 * i)) (tops.getD i 0).2) →
    StackMS s 192 → s.getReg .x10 = tab → s.getReg .x11 = heap → s.getReg .x12 = BitVec.ofNat 64 pos →
    HybRun s (fullUP (upCtx (ftsCtx pos tops ds) (u + 2) 0 tr lf) (accU (skipOK 0) 0 cr) (ftsShape u) (u + 2))
      (42 + (fOwnNat + fCost u) + 18) (fun t r cst =>
      Ret s t callerClob (uMem ++ [(heap.toNat + 64, heap.toNat + 64 * tip0 u), (MS_STATE, RETRY_END), (0x640000, 0x740000), stk s 192]) ∧
      Cost cst (fOwnNat + 60) (fCost u) ∧
      match r with
      | none => t.getReg .x10 = 0#64
      | some (p, a) => t.getReg .x10 = 1#64 ∧ PairFAt t heap u p ∧ WDigs t ((decodeHWotsTarget 0 cr a).getD []) (htL 0))

/-- Own cycles of `bgs_sign` in the VM (rounds with the 11400-cycle owner wrap, the native row pass and the few-time search). -/
def BG_OWN_H : Nat := 92000000 + SG_D + fOwnNat

theorem rounds_cyc : rK 15 + 6000 ≤ 92000000 + SG_D := by decide +kernel

theorem sums (L : Nat) (lo : 4 ≤ L) (hi : L ≤ 6) :
    29 * 14 + rF 11060 15 + (29 * 26 + (42 + (fOwnNat + fCost L) + 18) + 29 * 140) ≤ BG_OWN_H + BG_BL ∧
    30 * 14 + rK 15 + (30 * 26 + (fOwnNat + 60) + 30 * 140) ≤ BG_OWN_H ∧ 0 + rB ownB 15 + fCost L ≤ BG_BL := by
  obtain ⟨a, b⟩ := rounds_bound
  have c := rounds_cyc
  have h := bg_bl L lo hi
  unfold BG_OWN_H; omega

/-- `bgs_sign` in the VM (PR 898's `BgsSpec` with `HybRun` and the VM budget `BG_OWN_H`). -/
def BgsSpecHyb : Prop :=
  ∀ (s : MachineState) (seed : BitVec 128) (gd : GoodDigest) (sib : Node) (m : Word),
    s.pc = SG_PC_bgs_sign → RodataAt s → MsTabs s → DigestInMem s gd → SkSeedInMem s seed →
    UBFAt s (htTree 0 gd.pos.nat) (gd.pos.leafAt 0) (auth0Strip 0 sib).2 m → Up0At s m →
    StackMS s 272 → (s.getReg .x2).toNat ≤ RO_MS →
    HybRun s (ftsOfferU fullUP seed gd sib) (BG_OWN_H + BG_BL) (fun t r c =>
      Ret s t callerClob (outR s gd) ∧ Cost c BG_OWN_H BG_BL ∧ outV t gd r)

attribute [local irreducible] rF rK rB fOwnNat fCost

set_option maxHeartbeats 1000000 in
theorem bgsSign_hyb (hM : MsUFSpecHyb) (hO : OwnerSpecHyb 11060 ownB) (hP : PassSpecHyb) (hU : UnrankSpecHyb) : BgsSpecHyb := by
  intro s seed gd sib m hpc hro htab hgd hseed hub hup hsp hhi
  have hB : MS_TAB_END = 14495744 := rfl
  obtain ⟨e1, e2, e3⟩ : StackOK s 224 := ⟨hsp.1, by have := hsp.2.1; omega, hsp.2.2⟩
  have e4 : 0xfe0000 + 272 ≤ (s.getReg .x2).toNat := hsp.2.1
  have e5 : (s.getReg .x2).toNat ≤ 0xffe7f0 := hhi
  have hM64 : MEMORY_BYTES < 2 ^ 64 := by decide
  have hMB : 0xfffa70 ≤ MEMORY_BYTES := by decide
  have hmlo := hup.lo
  have hmhi := hup.hi
  obtain ⟨t1, s1, p1, a2, a8, a9, a22, r1, m1, v1⟩ := runP s hpc ⟨e1, e2, e3⟩ (by unfold VM_HI; omega)
  obtain ⟨q, hq⟩ : ∃ q, q + 80 = (s.getReg .x2).toNat := ⟨_, Nat.sub_add_cancel (by omega)⟩
  have eqq : (s.getReg .x2).toNat - 80 = q := by omega
  rw [eqq] at a2 m1 v1
  rw [← hq] at m1
  have a2n : (t1.getReg .x2).toNat = q := by rw [a2]; exact bv_ofNat_toNat_of_lt (by omega)
  have near : ∀ n w, n + w < q ∨ q + 80 ≤ n → ∀ x ∈ [(q, q + 80)], n + w < x.1 ∨ x.2 ≤ n := fun n w h => by simpa using h
  have hlo : (0xffe7f0 : Nat) ≤ RODATA_LO := by decide
  have hR := allRounds hU hP hO (seed := seed) (gd := gd) 14 (by decide)
  simp only [Nat.reduceAdd] at hR
  have h2 := hsrun s1 (Q := fun u x c => ∃ c0 c_r : ExecCost, c = c0.add c_r ∧
      (RdOut t1 u gd 0xc0000 15 x ∧ Cost c_r (rK 15) (rB ownB 15)) ∧ c0.cycles ≤ 30 * 14 ∧ c0.blocks = 0)
    (hR t1 0xa0000 0xa8000 [] ⟨p1,
      ro_frame m1 (fun n hn => near n 0 (by omega)) hro, dig_frame m1 (fun n a b c => near n 0 (by omega)) hgd, seed_frame m1 (near 0x10 8 (by omega)) hseed, Or.inl rfl,
      ⟨by rw [a2n]; omega, by rw [a2n]; change 0xfe0000 + 160 ≤ _; omega, by rw [a2n]; omega⟩, by rw [a2n]; omega, a8, a9, a22⟩ (Or.inl ⟨rfl, rfl⟩)
      |>.conseq le_rfl fun _ _ c_r h _ => fun c0 _ hc0c hc0b _ => ⟨c0, c_r, rfl, h, hc0c, hc0b⟩) le_rfl
  obtain ⟨cr, hcr⟩ : ∃ cr, cr = (auth0Strip 0 sib).2 := ⟨_, rfl⟩
  rw [← hcr] at hub
  let fin := fun (x : List (Node × Node) × Node × List Node) (y : Option ((VT × VT) × BitVec 256)) =>
    y.map fun z => (openFts gd z.1 x.2.1 x.2.2, (decodeHWotsTarget 0 cr z.2).getD [])
  have e : ftsOfferU fullUP seed gd sib = ftsRoundsM seed gd 15 [] >>= fun x => fin x <$> fullUP (upCtx (ftsCtx gd.pos.nat x.1 (gd.ch.digits 0)) (gd.pos.uLog+2) 0 (htTree 0 gd.pos.nat)
      (gd.pos.leafAt 0)) (accU (skipOK 0) 0 cr) (ftsShape gd.pos.uLog) (gd.pos.uLog+2) := by
    subst hcr
    rw [ftsOfferU]
    refine bind_congr fun x => ?_
    rcases x with ⟨tops, g, eds⟩
    rw [map_eq_bind_pure_comp]; rfl
  rw [e]
  have hU := uLog_mem gd.pos
  have hpos : gd.pos.nat < 2 ^ 40 := pos_nat_lt gd.pos
  have htr : htTree 0 gd.pos.nat < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  have hlf : gd.pos.leafAt 0 < htN 0 := gd.pos.lf0.isLt
  have hcrT : cr < htCarryT 0 := by rw [hcr]; exact Nat.mod_lt _ (by decide)
  have total := sums gd.pos.uLog (by omega) (by omega)
  have htip : tip0 gd.pos.uLog = 4 * gd.pos.U := if_neg (by omega)
  have h64 : gd.pos.U ≤ 64 := by unfold HTPos.U; rcases hU with h | h | h <;> rw [h] <;> decide
  refine hsbind h2 (m₂ := 29 * 26 + (42 + (fOwnNat + fCost gd.pos.uLog) + 18) + 29 * 140)
    (f := fun x => fin x <$> fullUP (upCtx (ftsCtx gd.pos.nat x.1 (gd.ch.digits 0)) (gd.pos.uLog+2) 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0)) (accU (skipOK 0) 0 cr)
      (ftsShape gd.pos.uLog) (gd.pos.uLog+2))
    (Q := fun t o c => Ret s t callerClob (outR s gd) ∧ Cost c BG_OWN_H BG_BL ∧ outV t gd o) ?_ total.1
  rintro u x c ⟨c0, c_r, hceq, ⟨⟨pu, _, nu, lu, u18, u21, ru, mu, gu, fd, _, du⟩, k1⟩, hc0c, hc0b⟩
  rw [a2n, eEnd15, show gSlot (14 + 1 - 1) = 1 from rfl] at mu
  have hsa : slotA 0 = 0x2000 ∧ slotA 47 = 0x25e0 ∧ slotA (1 + 0) = 0x2020 ∧ slotA (1 + 46) = 0x25e0 ∧ slotA 1 = 0x2020 := by decide
  have mm : ∀ n, n < 2 ^ 64 → n + 0 < 0x1000 ∨ 0x1060 ≤ n → n + 0 < 0x1240 ∨ 0x1260 ≤ n → n < 0x2000 ∨ q + 80 ≤ n →
      u.getMem (BitVec.ofNat 64 n) = s.getMem (BitVec.ofNat 64 n) := fun n h a b c =>
    (getMem_frame mu h (rdR_out (w := 0) a b (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))).trans (getMem_frame m1 h (near n 0 (by omega)))
  -- what the rounds keep: the block `UB`, row 0 and the counting table of layer 0
  have mU : MemEqOutside (rdR 0 46 1 q ++ [(q, q + 80)]) s u := fun a ha => by
    simp only [List.forall_mem_append, List.forall_mem_singleton] at ha
    exact (mu a ha.1).trans (m1 a (by simpa using ha.2))
  have ubU : UBFAt u (htTree 0 gd.pos.nat) (gd.pos.leafAt 0) cr m := ubf_frame hub mU fun n h1 h2 => by
    simp only [List.forall_mem_append, List.forall_mem_singleton]
    exact ⟨rdR_out (w := 0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by unfold slotA; omega) (by unfold slotA; omega), by omega⟩
  have upU : Up0At u m := up0_frame hup mU (by rw [ru _ (by decide), a2n]; omega) fun n hn => by
    simp only [List.forall_mem_append, List.forall_mem_singleton]
    exact ⟨rdR_out (w := 0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by unfold slotA; omega) (by unfold slotA; omega), by omega⟩
  obtain ⟨w, k, hk, s2, pw, w1, w10, w11, w23, w12, w18, r2, m2, wd⟩ := runI u pu gd u18 u21
    ((mm 0x1118 (by decide) (by decide) (by decide) (Or.inl (by decide))).trans hgd.uLog)
    ((mm 0x10e0 (by decide) (by decide) (by decide) (Or.inl (by decide))).trans hgd.pos)
    ((mm 0x1400 (by decide) (by decide) (by decide) (Or.inl (by decide))).trans (hgd.leaves 0 (by decide))) fd
  have w2 : w.getReg .x2 = BitVec.ofNat 64 q := by rw [r2 _ (by decide), ru _ (by decide)]; exact a2
  have w2n : (w.getReg .x2).toNat = q := by rw [w2]; exact bv_ofNat_toNat_of_lt (by omega)
  have tb : msOffset gd.pos.uLog + msCount gd.pos.uLog ≤ 560 := (ms_room.1 _ (by omega)).1
  have tbn : (BitVec.ofNat 64 (RO_MS + 8 * msOffset gd.pos.uLog)).toNat = 0xffe7f0 + 8 * msOffset gd.pos.uLog :=
    bv_ofNat_toNat_of_lt (by simp only [RO_MS]; omega)
  have ubW := ubf_frame ubU m2 fun n h1 h2 => by simp only [List.forall_mem_singleton]; omega
  have upW := up0_frame upU m2 (by rw [w2n];omega) fun n hn => by simp only [List.forall_mem_singleton]; omega
  have h4 := hM w gd.pos.nat (htTree 0 gd.pos.nat) (gd.pos.leafAt 0) cr gd.pos.uLog x.1 (gd.ch.digits 0) m
    (BitVec.ofNat 64 (RO_MS + 8 * msOffset gd.pos.uLog)) 0xb0000#64 pw
    (by omega) (by omega) hpos htr hlf hcrT ubW upW
    (fun i hi => by
      rw [← htab _ (by omega : gd.pos.uLog < 7) i hi,bv_ofNat_add]
      simp only [RO_MS]
      exact (getMem_frame m2 (by omega) (by simp only [List.forall_mem_singleton]; omega)).trans
        (mm _ (by omega) (by omega) (by omega) (by omega)))
    (by rw [tbn]; omega) (by rw [tbn, w2n]; omega) (by rw [tbn]; omega) rfl wd
    (fun i hi => by
      rw [htip] at hi
      have h := nu i (by omega)
      rw [show 0xc0020 + 64*i = 0xc0000 + 64*i + 32 by omega]
      exact ⟨node_frame m2 (by omega) (by simp only [List.forall_mem_singleton]; omega) h.1,
        node_frame m2 (by omega) (by simp only [List.forall_mem_singleton]; omega) h.2⟩)
    ⟨by rw [w2n]; omega, by rw [w2n]; change 0xfe0000 + 192 ≤ q; omega, by rw [w2n]; omega⟩ w10 w11 w12
  have h4s : HybRun w (fin x <$> fullUP (upCtx (ftsCtx gd.pos.nat x.1 (gd.ch.digits 0)) (gd.pos.uLog+2) 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0)) (accU (skipOK 0) 0 cr)
        (ftsShape gd.pos.uLog) (gd.pos.uLog+2))
      ((42 + (fOwnNat + fCost gd.pos.uLog) + 18) + 29 * 140)
      (fun t o c_tail => Ret s t callerClob (outR s gd) ∧ Cost c_tail ((fOwnNat + 60) + 30 * 140) (fCost gd.pos.uLog) ∧ outV t gd o) := by
    refine (h4.map (fin x)).then_steps_var (M := 140) ?_
    rintro v o cv ⟨y, ⟨⟨pv, rv, mv⟩, kv, hy⟩, rfl⟩ _
    rw [htip] at mv
    simp only [uMem,stk,w2n,MS_STATE,RETRY_END,List.cons_append,List.nil_append,
      show (0xb0000#64).toNat = 0xb0000 from rfl] at mv
    rw [w1] at pv
    have pv : v.pc = 0x2fcc#64 := pv
    have out : ∀ n w, n + w < 0x1000 ∨ 0x1060 ≤ n → n + w < 0x1260 ∨ 0x1310 ≤ n → n + w < 0x4900 ∨ 0x49b8 ≤ n →
        n + w < 0xa0000 ∨ 0xf0000 ≤ n → n + w < 0x110000 ∨ 0x620000 ≤ n → n + w < 0x640000 ∨ 0x740000 ≤ n →
        n + w < q - 192 ∨ q ≤ n →
        ∀ x ∈ [((0x1000 : Nat), (0x1060 : Nat)), (0x1260, 0x1310), (ADDR_UB, ADDR_UB + 0xb8),
          (0xb0000 + 64, 0xb0000 + 64 * (4 * gd.pos.U)), (0x110000, 0x610000), (0x640000,0x740000), (q - 192, q)],
          n + w < x.1 ∨ x.2 ≤ n := fun n w a b c d e f g => by
      simp only [List.forall_mem_cons, ADDR_UB]
      exact ⟨a,b,c,by omega,by omega,f,g,by simp⟩
    have mwv : MemEqOutside _ u v := fun a ha => (mv a ha).trans
      (m2 a (by simp only [List.forall_mem_singleton]; have := ha (ADDR_UB,ADDR_UB+0xb8) (by simp); unfold ADDR_UB at this; omega))
    have s3 := bgs_steps_cold 71 2 bQ (by decide) v pv trivial
    have r3 : RegsPreserved callerClob v (bQ.res.toState v) := SymState.regsPreserved rfl v _
    have m3 : ∀ a, (bQ.res.toState v).getMem a = v.getMem a := fun _ => rfl
    have p3 : (bQ.res.toState v).pc = if v.getReg .x10 == 0#64 then 0x303c#64 else 0x2fd4#64 := rfl
    have a16 : (bQ.res.toState v).getReg .x16 = v.getReg .x10 := rfl
    generalize bQ.res.toState v = v' at *
    have rsw : RegsPreserved (.x2 :: rdClob ++ [.x24]) s v' := (((r1.trans ru (c := .x2 :: rdClob ++ [.x24]) (by decide) (by decide)).trans r2 (fun _ h => h) (by decide)).trans rv
      (fun _ h => h) (by decide)).trans r3 (fun _ h => h) (by decide)
    have muv : MemEqOutside _ u v' := fun a ha => (m3 a).trans (mwv a ha)
    have v2 : v'.getReg .x2 = BitVec.ofNat 64 q := by rw [r3 _ (by decide), rv _ (by decide)]; exact w2
    -- the saved registers
    have keep : ∀ x ∈ saves q s, v'.getMem (BitVec.ofNat 64 x.1) = x.2 ∧ q ≤ x.1 ∧ x.1 < q + 80 := fun x hx => by
      have hx' : q ≤ x.1 ∧ x.1 < q + 80 := by
        simp only [saves, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega
      refine ⟨Eq.trans ?_ (v1 x hx), hx'⟩
      exact (getMem_frame muv (by omega) (out x.1 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))).trans
        (getMem_frame mu (by omega) (rdR_out (w := 0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))
    have frame : ∀ {z : MachineState}, MemEqOutside [(0x1a40,0x1a48),(0x2020,0x2060),(mnodeA 0,mnodeA gd.pos.uLog)] v' z →
        MemEqOutside (outR s gd) s z := fun {z} hz a ha => by
      simp only [List.forall_mem_cons, stk, MS_STATE, ADDR_UB] at ha
      obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,_⟩ := ha
      rw [hz a (by simp only [List.forall_mem_cons]; exact ⟨b3,by omega,b5,by simp⟩),
        muv a (out a.toNat 0 b1 (by omega) b7 b9 b10 b11 (by omega)),mu a,m1 a (near a.toNat 0 (by omega))]
      exact rdR_out (n := a.toNat) (w := 0) b1 (by omega) b6 b8 b9 (by omega) (by omega)
        (by unfold slotA at *;omega) (by unfold slotA at *;omega)
    cases y with
    | none =>
      have hy : v.getReg .x10 = 0#64 := hy
      rw [hy] at p3 a16
      have s4 := bgs_steps_cold 99 2 bF (by decide) v' p3 trivial
      have r4 : RegsPreserved callerClob v' (bF.res.toState v') := SymState.regsPreserved rfl v' _
      have m4 : ∀ a, (bF.res.toState v').getMem a = v'.getMem a := fun _ => rfl
      have a5 : (bF.res.toState v').getReg .x5 = BitVec.ofNat 64 (q + 80) := (congrArg (· + 80#64) v2).trans (bv_ofNat_add q 80)
      have p4 : (bF.res.toState v').pc = 0x3140#64 := rfl
      have b16 : (bF.res.toState v').getReg .x16 = 0#64 := a16
      generalize bF.res.toState v' = z at *
      obtain ⟨z', s5, p5, r5, m5, k5⟩ := runX z p4 q s hq ⟨e1, by omega, e3⟩ (by unfold VM_HI; omega) ((r4 _ (by decide)).trans v2) a5 (fun x hx => (m4 _).trans (keep x hx).1)
        (rsw.trans r4 (fun _ h => h) (by decide))
      refine ⟨2 + 2 + 12, 2 + 2 + 12, z', by decide, (s3.trans s4).trans s5, fun hk' hc' _ hcle => ?_⟩
      exact ⟨⟨p5, r5, frame fun a _ => (m5 a).trans (m4 a)⟩,
        cost_mono (cost_add kv (cost_steps (K := 30 * 140) (by omega))) (by omega) (by omega), (k5 _ (by decide)).trans b16⟩
    | some pa =>
      obtain ⟨p, a⟩ := pa
      obtain ⟨hy,hP,hW⟩ : v.getReg .x10 = 1#64 ∧ PairFAt v 0xb0000#64 gd.pos.uLog p ∧ WDigs v ((decodeHWotsTarget 0 cr a).getD []) (htL 0) := hy
      rw [hy] at p3
      obtain ⟨z,s4,p4,a5,b16,n1,n2,r4,m4,nc,hi,lo,np,im1,im2⟩ := runFound v' p3 (gd := gd)
        (pair_same m3 hP) x.2.1 x.2.2 v2
        (by rw [r3 _ (by decide), rv _ (by decide)]; exact w18) (by rw [r3 _ (by decide), rv _ (by decide)]; exact w23)
      have far : ∀ n w, n + w < 0x1a40 ∨ 0x1a48 ≤ n → n + w < 0x2020 ∨ 0x2060 ≤ n → n + w < 0x30a0 ∨ 0x3160 ≤ n →
          ∀ x ∈ [((0x1a40 : Nat),(0x1a48 : Nat)),(0x2020,0x2060),(mnodeA 0,mnodeA gd.pos.uLog)], n+w < x.1 ∨ x.2 ≤ n :=
        fun n w a b c => by simp only [List.forall_mem_cons,mnodeA]; exact ⟨a,b,by omega,by simp⟩
      obtain ⟨z', s5, p5, r5, m5, k5⟩ := runX z p4 q s hq ⟨e1, by omega, e3⟩ (by unfold VM_HI; omega) ((r4 _ (by decide)).trans v2) a5
        (fun x hx => by
          obtain ⟨g1, g2, g3⟩ := keep x hx
          exact (getMem_frame m4 (by omega) (far x.1 0 (by omega) (by omega) (by omega))).trans g1)
        (rsw.trans r4 (fun _ h => h) (by decide))
      have sl : ∀ i < 47, i = 0 ∨ 3 ≤ i → ∀ nd, NodeAt u (BitVec.ofNat 64 (slotA i)) nd → NodeAt z' (BitVec.ofNat 64 (slotA i)) nd := fun i hi hslt nd h => by
        have hs : slotA i = 0x2000 + 32 * i := rfl
        exact NodeAt.same m5 (node_frame m4 (by omega) (far _ 16 (by omega) (by omega) (by omega))
          (node_frame muv (by omega) (out _ 16 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) h))
      have wz : WDigs z' ((decodeHWotsTarget 0 cr a).getD []) (htL 0) :=
        wdigs_frame (rs := []) (wdigs_frame (wdigs_frame (rs := []) hW (fun a _ => m3 a) fun _ _ _ => by simp) m4 fun n h1 h2 => far n 0 (by omega) (by omega) (by omega))
          (fun a _ => m5 a) fun _ _ _ => by simp
      have hk2 : 2 + (36 + 12*gd.pos.uLog + 9) + 12 ≤ 140 := by omega
      refine ⟨_,_,z', hk2,(s3.trans s4).trans s5, fun hk' hc' _ hcle => ?_⟩
      refine ⟨⟨p5,r5,frame fun a ha => (m5 a).trans (m4 a ha)⟩,
        cost_mono (cost_add kv (cost_steps (K := 30 * 140) (by omega))) (by omega) (by omega),
        (k5 _ (by decide)).trans b16,
        ⟨(k5 _ (by decide)).trans n1.1,(k5 _ (by decide)).trans n1.2.1,(k5 _ (by decide)).trans n1.2.2⟩,
        ⟨(k5 _ (by decide)).trans n2.1,(k5 _ (by decide)).trans n2.2.1,(k5 _ (by decide)).trans n2.2.2⟩,?_,wz,im1,im2⟩
      refine ⟨sl 0 (by decide) (.inl rfl) _ (gu rfl),fun i hi' => ?_,fun k hk => NodeAt.same m5 (np k hk),(m5 _).trans nc⟩
      match i with
      | 0 => exact NodeAt.same m5 hi
      | 1 => exact NodeAt.same m5 lo
      | i+2 =>
        rw [show 1+(i+2) = 3+i by omega]
        exact sl (3+i) (by omega) (.inr (by omega)) _ (du i (by rw [eEnd15];omega))
  have h4r : HybRun u (fin x <$> fullUP (upCtx (ftsCtx gd.pos.nat x.1 (gd.ch.digits 0)) (gd.pos.uLog+2) 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0)) (accU (skipOK 0) 0 cr)
        (ftsShape gd.pos.uLog) (gd.pos.uLog+2))
      (29 * 26 + (42 + (fOwnNat + fCost gd.pos.uLog) + 18) + 29 * 140)
      (fun t o c_tail => Ret s t callerClob (outR s gd) ∧ Cost c_tail (30 * 26 + (fOwnNat + 60) + 30 * 140) (fCost gd.pos.uLog) ∧ outV t gd o) :=
    hsrun s2 (m := 42 + (fOwnNat + fCost gd.pos.uLog) + 18 + 29 * 140)
      (h4s.conseq le_rfl fun _ _ _ ⟨hret, hcost, hout⟩ _ => fun c2 _ hc2c hc2b _ =>
        ⟨hret, cost_mono (cost_add (⟨by clear * - hc2c hc2b hk; simp only [Cost, hc2b]; omega, hc2b.le⟩ : Cost c2 (30 * 26) 0) hcost)
          (by clear * -; omega) (Nat.zero_add _).le, hout⟩)
      (by clear * - hk; omega)
  refine h4r.conseq le_rfl fun t o c' ⟨hret, hcost, hout⟩ _ => ?_
  subst hceq
  have k0 : Cost c0 (30 * 14) 0 := ⟨by clear * - hc0c hc0b; simp only [Cost, hc0b]; omega, by clear * - hc0b; omega⟩
  have kk := cost_add (cost_add k0 k1) hcost
  exact ⟨hret, cost_mono kk total.2.1 total.2.2, hout⟩

end ShrincsGolfCandidate.S2769.Machine.FtsSignP
end FoldFtsSignMain
