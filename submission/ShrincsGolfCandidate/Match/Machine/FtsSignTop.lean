-- PiHiker, modified 2026-12-15. Prove the same stack accesses in the order of the new restore code.
-- Based on @abhay, Layr-Labs/shrincs.golf PR 925,
-- 649d9f9df4ce746c269b46f653a196a5ae3f8326 (Apache-2.0).
import ShrincsGolfCandidate.Match.Machine.FtsSignAll

/-! # `bgs_sign`: prologue, rounds, the search of the top, both outcomes
 -/

namespace ShrincsGolfCandidate.S2769.Machine.FtsSignP

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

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
    ∃ t, Steps signImage s 12 12 t ∧ t.pc = (if i / 2 ≠ 1 then 0x2ff0#64 else 0x3020#64) ∧ t.getReg .x18 = BitVec.ofNat 64 (i / 2) ∧
      t.getReg .x30 = BitVec.ofNat 64 (mnodeA (k + 1)) ∧ RegsPreserved [.x5, .x6, .x7, .x18, .x30] s t ∧ MemEqOutside [(mnodeA k, mnodeA k + 32)] s t ∧
      NodeAt t (BitVec.ofNat 64 (mnodeA k)) nd := by
  obtain ⟨a1, a2, a3, a4⟩ := idx_arith i hi
  have hM : mnodeA k + 32 ≤ 0x4000 ∧ mnodeA k % 8 = 0 := by unfold mnodeA; omega
  have hb : bL.res.obligs s := by
    simp only [Result.obligs, bL.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h18, h23, h30]
    change accessValid (BitVec.ofNat 64 (mnodeA k) + BitVec.ofNat 64 16) 8 = true ∧ accessValid (BitVec.ofNat 64 (mnodeA k) + BitVec.ofNat 64 8) 8 = true ∧
      accessValid (BitVec.ofNat 64 (mnodeA k) + BitVec.ofNat 64 0) 8 = true ∧ accessValid (BitVec.ofNat 64 hp + (BitVec.ofNat 64 i ^^^ 1#64) <<< 5 + BitVec.ofNat 64 8) 8 = true ∧
      accessValid (BitVec.ofNat 64 hp + (BitVec.ofNat 64 i ^^^ 1#64) <<< 5 + BitVec.ofNat 64 0) 8 = true
    rw [a1]; simp only [bv_ofNat_add]
    simp only [MS_STATE] at hh
    refine ⟨valid8 ?_ ?_, valid8 ?_ ?_, valid8 ?_ ?_, valid8 ?_ ?_, valid8 ?_ ?_⟩ <;> (try unfold MEMORY_BYTES) <;> omega
  have e0 : s.getReg .x23 + (s.getReg .x18 ^^^ 1#64) <<< 5 = BitVec.ofNat 64 hp + BitVec.ofNat 64 (32 * (i ^^^ 1)) := by rw [h23, h18, a1]
  have hst := sto3 (s := s) (t := bL.res.toState s) (a := mnodeA k) (x := nodeLo0 nd) (y := nodeLo1 nd) (z := 0#64) (by omega) (fun b => by
    have z : s.getReg .x30 + 0#64 = BitVec.ofNat 64 (mnodeA k) := (BitVec.add_zero _).trans h30
    refine Eq.trans ?_ (congrArg (fun z => if b = BitVec.ofNat 64 (mnodeA k) + 16#64 then 0#64 else
      if b = BitVec.ofNat 64 (mnodeA k) + 8#64 then nodeLo1 nd else if b = z then nodeLo0 nd else s.getMem b) z)
    rw [← h30, ← hn.1, ← hn.2.1, ← e0]; rfl)
  refine ⟨_, symRun_sound bL (bsAt 80 12 (by decide)) s hpc hb, ?_, ?_, ?_, SymState.regsPreserved rfl s _, hst.2.2.2, hst.1, hst.2.1, ?_⟩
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
      ∃ t, Steps signImage s (12 * (m + 1)) (12 * (m + 1)) t ∧ t.pc = 0x3020#64 ∧ RegsPreserved [.x5, .x6, .x7, .x18, .x30] s t ∧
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

shrincs_block bP := symRun {} ((CODE_bgs_sign.drop 0).take 14) 0x2eb0#64 40
shrincs_block bQ := symRun {} ((CODE_bgs_sign.drop 71).take 2) 0x2fcc#64 40
shrincs_block bE := symRun {} ((CODE_bgs_sign.drop 92).take 9) 0x3020#64 40
shrincs_block bF := symRun {} ((CODE_bgs_sign.drop 99).take 2) 0x303c#64 40
shrincs_block bX := symRun {} ((CODE_restore.drop 3).take 12) 0x3140#64 40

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

theorem runP (s : MachineState) (hpc : s.pc = SG_PC_bgs_sign) (hsp : StackOK s 224) :
    ∃ t, Steps signImage s 14 14 t ∧ t.pc = 0x2ee8#64 ∧ t.getReg .x2 = BitVec.ofNat 64 ((s.getReg .x2).toNat - 80) ∧ t.getReg .x8 = BitVec.ofNat 64 0xa0000 ∧
      t.getReg .x9 = BitVec.ofNat 64 0xa8000 ∧ t.getReg .x22 = BitVec.ofNat 64 14 ∧ RegsPreserved [.x2, .x8, .x9, .x22] s t ∧
      MemEqOutside [((s.getReg .x2).toNat - 80, (s.getReg .x2).toNat)] s t ∧
      ∀ x ∈ saves ((s.getReg .x2).toNat - 80) s, t.getMem (BitVec.ofNat 64 x.1) = x.2 := by
  obtain ⟨h1, h2, h3⟩ := hsp
  have hM : MEMORY_BYTES < 2 ^ 64 := by decide
  obtain ⟨q, hq⟩ : ∃ q, q + 80 = (s.getReg .x2).toNat := ⟨_, Nat.sub_add_cancel (by omega)⟩
  have eq : (s.getReg .x2).toNat - 80 = q := by omega
  have e : ∀ j, 0 < j → j ≤ 80 → s.getReg .x2 + BitVec.ofNat 64 (2 ^ 64 - j) = BitVec.ofNat 64 (q + (80 - j)) := fun j h0 hj => by
    rw [sub_imm _ j h0 (by omega)]; congr 1; omega
  have hb : bP.res.obligs s := by
    simp only [Result.obligs, bP.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    have v : ∀ j, 0 < j → j ≤ 80 → j % 8 = 0 → accessValid (s.getReg .x2 + BitVec.ofNat 64 (2 ^ 64 - j)) 8 = true := fun j h0 hj h8 => by
      rw [e j h0 hj]; exact valid8 (by omega) (by omega)
    exact ⟨v 8 (by decide) (by decide) rfl, v 16 (by decide) (by decide) rfl, v 24 (by decide) (by decide) rfl, v 32 (by decide) (by decide) rfl,
      v 40 (by decide) (by decide) rfl, v 48 (by decide) (by decide) rfl, v 56 (by decide) (by decide) rfl, v 64 (by decide) (by decide) rfl,
      v 72 (by decide) (by decide) rfl, v 80 (by decide) (by decide) rfl⟩
  have hm : ∀ b, (bP.res.toState s).getMem b = chain (s.getMem b) b (saves q s) := fun b => by
    simp only [saves, chain]
    rw [← e 8 (by decide) (by decide), ← e 16 (by decide) (by decide), ← e 24 (by decide) (by decide), ← e 32 (by decide) (by decide), ← e 40 (by decide) (by decide),
      ← e 48 (by decide) (by decide), ← e 56 (by decide) (by decide), ← e 64 (by decide) (by decide), ← e 72 (by decide) (by decide),
      show BitVec.ofNat 64 q = _ from (e 80 (by decide) (by decide)).symm]
    rfl
  refine ⟨_, symRun_sound bP (bsAt 0 14 (by decide)) s hpc hb, rfl, ?_, rfl, rfl, rfl, SymState.regsPreserved rfl s _, fun b hb => ?_, fun x hx => ?_⟩
  · rw [eq]; exact e 80 (by decide) (by decide)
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
def backR : List Reg := .x1 :: .x2 :: [.x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24]

theorem runX (u : MachineState) (hpc : u.pc = 0x3140#64) (q : Nat) (s : MachineState) (hq : q + 80 = (s.getReg .x2).toNat)
    (hq8 : q % 8 = 0) (hqM : q + 80 ≤ MEMORY_BYTES) (u2 : u.getReg .x2 = BitVec.ofNat 64 q) (a5 : u.getReg .x5 = BitVec.ofNat 64 (q + 80))
    (hs : ∀ x ∈ saves q s, u.getMem (BitVec.ofNat 64 x.1) = x.2) (hk : RegsPreserved (.x2 :: rdClob ++ [.x24]) s u) :
    ∃ v, Steps signImage u 12 12 v ∧ v.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved callerClob s v ∧ (∀ x, v.getMem x = u.getMem x) ∧ RegsPreserved backR u v := by
  have hM : MEMORY_BYTES < 2 ^ 64 := by decide
  have o2 : bX.res.obligs u := by
    have v : ∀ j, j % 8 = 0 → j ≤ 72 → accessValid (u.getReg .x2 + BitVec.ofNat 64 j) 8 = true := fun j h8 hj => by
      rw [u2, bv_ofNat_add]; exact valid8 (by omega) (by omega)
    simp only [Result.obligs, bX.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    exact ⟨v 64 rfl (by decide), v 56 rfl (by decide), v 48 rfl (by decide), v 40 rfl (by decide), v 32 rfl (by decide), v 24 rfl (by decide), v 16 rfl (by decide),
      v 8 rfl (by decide), v 0 rfl (by decide), v 72 rfl (by decide)⟩
  have s2 := symRun_sound bX (CodeAt.sub codeAt_SG_restore 3 12 (by decide)) u hpc o2
  have r2 : RegsPreserved backR u (bX.res.toState u) := SymState.regsPreserved rfl u _
  have ld : ∀ j w, (q + j, w) ∈ saves q s → u.getMem (u.getReg .x2 + BitVec.ofNat 64 j) = w := fun j w h => by
    rw [u2, bv_ofNat_add]; exact hs _ h
  have ra : u.getMem (u.getReg .x2) = s.getReg .x1 := by rw [u2]; exact hs (q, s.getReg .x1) (by simp [saves])
  refine ⟨_, s2, ?_, fun r hr => ?_, fun x => rfl, r2⟩
  · change u.getMem (u.getReg .x2) &&& _ = _
    rw [ra]; rfl
  · by_cases c : r ∈ Reg.x2 :: [.x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at c
      rcases c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · change u.getReg .x5 = _
        rw [a5, hq]; exact BitVec.eq_of_toNat_eq (bv_ofNat_toNat_of_lt (s.getReg .x2).isLt)
      · exact ld 8 _ (by simp [saves])
      · exact ld 16 _ (by simp [saves])
      · exact ld 24 _ (by simp [saves])
      · exact ld 32 _ (by simp [saves])
      · exact ld 40 _ (by simp [saves])
      · exact ld 48 _ (by simp [saves])
      · exact ld 56 _ (by simp [saves])
      · exact ld 64 _ (by simp [saves])
      · exact ld 72 _ (by simp [saves])
    · rw [r2 r (fun h => (List.mem_cons.1 h).elim (fun h => hr (by rw [h]; decide)) c), hk r]
      intro h
      have key : ∀ x ∈ Reg.x2 :: rdClob ++ [Reg.x24], x ∈ callerClob ∨ x ∈ Reg.x2 :: [.x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24] := by decide
      exact (key r h).elim hr c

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
    ∃ t, Steps signImage s 12 12 t ∧ t.pc = (if a = 0x2040 then 0x4c24#64 else 0x4c54#64) ∧
      t.getReg .x18 = BitVec.ofNat 64 (i/2) ∧ t.getReg .x29 = BitVec.ofNat 64 (a-32) ∧
      RegsPreserved [.x5,.x6,.x7,.x10,.x18,.x29] s t ∧ MemEqOutside [(a,a+32)] s t ∧
      NodeAt t (BitVec.ofNat 64 a) nd := by
  obtain ⟨e,g,b⟩ := opening_index i hi
  have src : s.getReg .x28 + (s.getReg .x18 ^^^ 1#64) <<< 5 = BitVec.ofNat 64 (0x730000 + 32*(i ^^^ 1)) := by
    rw [x28,x18,e]; exact bv_ofNat_add 0x730000 _
  have ok : bG.res.obligs s := by
    simp only [Result.obligs,bG.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval]
    change accessValid (s.getReg .x29 + 16#64) 8 = true ∧ accessValid (s.getReg .x29 + 8#64) 8 = true ∧
      accessValid (s.getReg .x29 + 0#64) 8 = true ∧
      accessValid (s.getReg .x28 + (s.getReg .x18 ^^^ 1#64) <<< 5 + 16#64) 8 = true ∧
      accessValid (s.getReg .x28 + (s.getReg .x18 ^^^ 1#64) <<< 5 + 8#64) 8 = true ∧
      accessValid (s.getReg .x28 + (s.getReg .x18 ^^^ 1#64) <<< 5 + 0#64) 8 = true
    rw [src,x29]; simp only [bv_ofNat_add _ 16,bv_ofNat_add _ 8,BitVec.add_zero]
    refine ⟨valid8 ?_ ?_,valid8 ?_ ?_,valid8 ?_ ?_,valid8 ?_ ?_,valid8 ?_ ?_,valid8 ?_ ?_⟩ <;> (try unfold MEMORY_BYTES) <;> omega
  have st := sto3 (s := s) (t := bG.res.toState s) (a := a) (x := nodeLo0 nd) (y := nodeLo1 nd)
    (z := BitVec.ofNat 64 (nodeHiBit nd)) (by omega) (fun w => by
      have z : s.getReg .x29 + 0#64 = BitVec.ofNat 64 a := (BitVec.add_zero _).trans x29
      refine Eq.trans ?_ (congrArg (fun q => if w = BitVec.ofNat 64 a + 16#64 then BitVec.ofNat 64 (nodeHiBit nd) else
        if w = BitVec.ofNat 64 a + 8#64 then nodeLo1 nd else if w = q then nodeLo0 nd else s.getMem w) z)
      rw [← x29,← h.1,← h.2.1,← h.2.2,← src]; rfl)
  refine ⟨_,symRun_sound bG (CodeAt.sub codeAt_SG_quarter 13 12 (by decide)) s pc ok,?_,?_,?_,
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
    ∃ t, Steps signImage s (6+1+3+12+12+2) (6+1+3+12+12+2) t ∧ t.pc = 0x2ff0#64 ∧
      t.getReg .x18 = BitVec.ofNat 64 (j/4) ∧ t.getReg .x30 = BitVec.ofNat 64 (mnodeA 0) ∧
      RegsPreserved (.x18 :: callerClob) s t ∧ MemEqOutside [(0x1a40,0x1a48),(0x2020,0x2060)] s t ∧
      NonceAt t 4 n ∧ NodeAt t 0x2020#64 hi ∧ NodeAt t 0x2040#64 lo := by
  have ea : s.getReg .x23 + s.getReg .x18 <<< 5 + 24#64 = 0xb0000#64 + BitVec.ofNat 64 (32*j+24) := by
    rw [h23,h18,bv_shl_ofNat_eq j 5 (by decide) (by omega),BitVec.add_assoc,bv_ofNat_add _ 24,Nat.mul_comm]; rfl
  have ok : bN.res.obligs s := by
    simp only [Result.obligs,bN.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval]
    change accessValid (s.getReg .x23 + s.getReg .x18 <<< 5 + 24#64) 8 = true
    rw [ea,bv_ofNat_add 0xb0000]; refine valid8 ?_ ?_ <;> (try unfold MEMORY_BYTES) <;> omega
  have sn := symRun_sound bN (bsAt 73 6 (by decide)) s hpc ok
  have sj := symRun_sound bJ (bsAt 79 1 (by decide)) (bN.res.toState s) rfl trivial
  have sa := symRun_sound bA (CodeAt.sub codeAt_SG_quarter 10 3 (by decide)) (bJ.res.toState (bN.res.toState s)) rfl trivial
  let u := bA.res.toState (bJ.res.toState (bN.res.toState s))
  have s1 : Steps signImage s (6+1+3) (6+1+3) u := (sn.trans sj).trans sa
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
  have last := symRun_sound bZ (CodeAt.sub codeAt_SG_quarter 25 2 (by decide)) z endpc trivial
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
    ∃ v, Steps signImage s k k v ∧ v.pc = 0x3140#64 ∧ v.getReg .x5 = BitVec.ofNat 64 (q + 80) ∧ v.getReg .x16 = 1#64 ∧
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
  have o3 : bE.res.obligs v := by
    simp only [Result.obligs, bE.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    have w : ∀ j, j % 8 = 0 → j ≤ 104 → accessValid (v.getReg .x23 + BitVec.ofNat 64 j) 8 = true := fun j a b => by
      rw [v23, bv_ofNat_add]; refine valid8 ?_ ?_ <;> (try unfold MEMORY_BYTES) <;> omega
    exact ⟨w 104 rfl (by decide), w 96 rfl (by decide), w 72 rfl (by decide), w 64 rfl (by decide)⟩
  have e : ∀ j, v.getMem (v.getReg .x23 + BitVec.ofNat 64 j) = v.getMem (BitVec.ofNat 64 (0xb0000 + j)) := fun j => by rw [v23, bv_ofNat_add]
  have b1 := t1.2.1
  have b2 := t2.2.1
  rw [bv_ofNat_add _ 8] at b1 b2
  refine ⟨_, (s1.trans s2).trans (symRun_sound bE (bsAt 92 9 (by decide)) v p2 o3), rfl, (congrArg (· + 80#64) v2).trans (bv_ofNat_add q 80), rfl,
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

/-! ### Hybrid VM (`ColdSteps`) lift -/

section Hyb

open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm
open ShrincsGolfCandidate.S2769.Machine.HybridSafe

theorem pathStep_cold (s : MachineState) (hpc : s.pc = 0x2ff0#64) (hp i k : Nat) (hi : i < 128) (hk : k < 37) (h8 : hp % 8 = 0) (hh : hp + 0x1000 ≤ MS_STATE) (nd : Node)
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
    refine ⟨FtsOwn.sav8Lo ?_ ?_, FtsOwn.sav8Lo ?_ ?_, FtsOwn.sav8Lo ?_ ?_, FtsOwn.sav8Lo ?_ ?_, FtsOwn.sav8Lo ?_ ?_⟩ <;> omega
  have e0 : s.getReg .x23 + (s.getReg .x18 ^^^ 1#64) <<< 5 = BitVec.ofNat 64 hp + BitVec.ofNat 64 (32 * (i ^^^ 1)) := by rw [h23, h18, a1]
  have hst := sto3 (s := s) (t := bL.res.toState s) (a := mnodeA k) (x := nodeLo0 nd) (y := nodeLo1 nd) (z := 0#64) (by omega) (fun b => by
    have z : s.getReg .x30 + 0#64 = BitVec.ofNat 64 (mnodeA k) := (BitVec.add_zero _).trans h30
    refine Eq.trans ?_ (congrArg (fun z => if b = BitVec.ofNat 64 (mnodeA k) + 16#64 then 0#64 else
      if b = BitVec.ofNat 64 (mnodeA k) + 8#64 then nodeLo1 nd else if b = z then nodeLo0 nd else s.getMem b) z)
    rw [← h30, ← hn.1, ← hn.2.1, ← e0]; rfl)
  refine ⟨_, symRun_cold_sound bL (bsAt 80 12 (by decide)) s hpc hb, ?_, ?_, ?_, SymState.regsPreserved rfl s _, hst.2.2.2, hst.1, hst.2.1, ?_⟩
  · change (if s.getReg .x18 >>> 1 != 1#64 then 0x2ff0#64 else 0x3020#64) = _
    rw [h18, a3]; simp only [decide_eq_true_eq]
  · change s.getReg .x18 >>> 1 = _
    rw [h18, a2]
  · change s.getReg .x30 + 32#64 = _
    rw [h30, bv_ofNat_add _ 32]; unfold mnodeA; congr 1
  · rw [hst.2.2.1, hiBit_zero hm]

theorem pathLoop_cold {hp j u : Nat} (hj : j / 2 ^ u = 1) (hu : u ≤ 6) (h8 : hp % 8 = 0) (hh : hp + 0x1000 ≤ MS_STATE) (h5 : 0x5000 ≤ hp) (P : Nat → Node) (hP : ∀ k < u, InMerkle (P k)) :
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
    obtain ⟨t, s1, p1, _, _, r1, m1, n1⟩ := pathStep_cold s hpc hp _ k (hlt k) (by omega) h8 hh (P k) h18 h23 h30 (hn k (by omega)) (hP k (by omega))
    obtain rfl : u = k + 1 := by omega
    rw [hdiv, hj, if_neg (by simp)] at p1
    refine ⟨t, s1, p1, r1, m1, fun i h1 h2 => ?_⟩
    obtain rfl : i = k := by omega
    exact n1
  | succ m ih =>
    intro k s hk hpc h18 h23 h30 hn
    obtain ⟨t, s1, p1, a18, a30, r1, m1, n1⟩ := pathStep_cold s hpc hp _ k (hlt k) (by omega) h8 hh (P k) h18 h23 h30 (hn k (by omega)) (hP k (by omega))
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

theorem runP_cold (s : MachineState) (hpc : s.pc = SG_PC_bgs_sign) (hsp : StackSignSafe s 224) :
    ∃ t, ColdSteps s 14 14 t ∧ t.pc = 0x2ee8#64 ∧ t.getReg .x2 = BitVec.ofNat 64 ((s.getReg .x2).toNat - 80) ∧ t.getReg .x8 = BitVec.ofNat 64 0xa0000 ∧
      t.getReg .x9 = BitVec.ofNat 64 0xa8000 ∧ t.getReg .x22 = BitVec.ofNat 64 14 ∧ RegsPreserved [.x2, .x8, .x9, .x22] s t ∧
      MemEqOutside [((s.getReg .x2).toNat - 80, (s.getReg .x2).toNat)] s t ∧
      ∀ x ∈ saves ((s.getReg .x2).toNat - 80) s, t.getMem (BitVec.ofNat 64 x.1) = x.2 := by
  obtain ⟨h1, h2, h3⟩ := hsp.stackMS.ok
  have hvm := hsp.2
  have hM : MEMORY_BYTES < 2 ^ 64 := by decide
  obtain ⟨q, hq⟩ : ∃ q, q + 80 = (s.getReg .x2).toNat := ⟨_, Nat.sub_add_cancel (by omega)⟩
  have eq : (s.getReg .x2).toNat - 80 = q := by omega
  have e : ∀ j, 0 < j → j ≤ 80 → s.getReg .x2 + BitVec.ofNat 64 (2 ^ 64 - j) = BitVec.ofNat 64 (q + (80 - j)) := fun j h0 hj => by
    rw [sub_imm _ j h0 (by omega)]; congr 1; omega
  have hb : bP.res.obligsSafe s := by
    simp only [Result.obligsSafe, bP.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval]
    have v : ∀ j, 0 < j → j ≤ 80 → j % 8 = 0 → safeAccessValid (s.getReg .x2 + BitVec.ofNat 64 (2 ^ 64 - j)) 8 = true := fun j h0 hj h8 => by
      rw [e j h0 hj]; exact FtsOwn.sav8Hi (by omega) (by unfold VM_HI at hvm; omega) (by unfold MEMORY_BYTES at h3; omega)
    exact ⟨v 8 (by decide) (by decide) rfl, v 16 (by decide) (by decide) rfl, v 24 (by decide) (by decide) rfl, v 32 (by decide) (by decide) rfl,
      v 40 (by decide) (by decide) rfl, v 48 (by decide) (by decide) rfl, v 56 (by decide) (by decide) rfl, v 64 (by decide) (by decide) rfl,
      v 72 (by decide) (by decide) rfl, v 80 (by decide) (by decide) rfl⟩
  have hm : ∀ b, (bP.res.toState s).getMem b = chain (s.getMem b) b (saves q s) := fun b => by
    simp only [saves, chain]
    rw [← e 8 (by decide) (by decide), ← e 16 (by decide) (by decide), ← e 24 (by decide) (by decide), ← e 32 (by decide) (by decide), ← e 40 (by decide) (by decide),
      ← e 48 (by decide) (by decide), ← e 56 (by decide) (by decide), ← e 64 (by decide) (by decide), ← e 72 (by decide) (by decide),
      show BitVec.ofNat 64 q = _ from (e 80 (by decide) (by decide)).symm]
    rfl
  refine ⟨_, symRun_cold_sound bP (bsAt 0 14 (by decide)) s hpc hb, rfl, ?_, rfl, rfl, rfl, SymState.regsPreserved rfl s _, fun b hb => ?_, fun x hx => ?_⟩
  · rw [eq]; exact e 80 (by decide) (by decide)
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

theorem runX_cold (u : MachineState) (hpc : u.pc = 0x3140#64) (q : Nat) (s : MachineState) (hq : q + 80 = (s.getReg .x2).toNat)
    (hq8 : q % 8 = 0) (hqhi : VM_HI ≤ q) (hqM : q + 80 ≤ MEMORY_BYTES) (u2 : u.getReg .x2 = BitVec.ofNat 64 q) (a5 : u.getReg .x5 = BitVec.ofNat 64 (q + 80))
    (hs : ∀ x ∈ saves q s, u.getMem (BitVec.ofNat 64 x.1) = x.2) (hk : RegsPreserved (.x2 :: rdClob ++ [.x24]) s u) :
    ∃ v, ColdSteps u 12 12 v ∧ v.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved callerClob s v ∧ (∀ x, v.getMem x = u.getMem x) ∧ RegsPreserved backR u v := by
  have hM : MEMORY_BYTES < 2 ^ 64 := by decide
  have o2 : bX.res.obligsSafe u := by
    have v : ∀ j, j % 8 = 0 → j ≤ 72 → safeAccessValid (u.getReg .x2 + BitVec.ofNat 64 j) 8 = true := fun j h8 hj => by
      rw [u2, bv_ofNat_add]; exact FtsOwn.sav8Hi (by omega) (by unfold VM_HI at hqhi; omega) (by unfold MEMORY_BYTES at hqM; omega)
    simp only [Result.obligsSafe, bX.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval]
    exact ⟨v 64 rfl (by decide), v 56 rfl (by decide), v 48 rfl (by decide), v 40 rfl (by decide), v 32 rfl (by decide), v 24 rfl (by decide), v 16 rfl (by decide),
      v 8 rfl (by decide), v 0 rfl (by decide), v 72 rfl (by decide)⟩
  have s2 := symRun_cold_sound bX (CodeAt.sub codeAt_SG_restore 3 12 (by decide)) u hpc o2
  have r2 : RegsPreserved backR u (bX.res.toState u) := SymState.regsPreserved rfl u _
  have ld : ∀ j w, (q + j, w) ∈ saves q s → u.getMem (u.getReg .x2 + BitVec.ofNat 64 j) = w := fun j w h => by
    rw [u2, bv_ofNat_add]; exact hs _ h
  have ra : u.getMem (u.getReg .x2) = s.getReg .x1 := by rw [u2]; exact hs (q, s.getReg .x1) (by simp [saves])
  refine ⟨_, s2, ?_, fun r hr => ?_, fun _ => rfl, r2⟩
  · change u.getMem (u.getReg .x2) &&& _ = _
    rw [ra]; rfl
  · by_cases c : r ∈ Reg.x2 :: [.x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at c
      rcases c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · change u.getReg .x5 = _
        rw [a5, hq]; exact BitVec.eq_of_toNat_eq (bv_ofNat_toNat_of_lt (s.getReg .x2).isLt)
      · exact ld 8 _ (by simp [saves])
      · exact ld 16 _ (by simp [saves])
      · exact ld 24 _ (by simp [saves])
      · exact ld 32 _ (by simp [saves])
      · exact ld 40 _ (by simp [saves])
      · exact ld 48 _ (by simp [saves])
      · exact ld 56 _ (by simp [saves])
      · exact ld 64 _ (by simp [saves])
      · exact ld 72 _ (by simp [saves])
    · rw [r2 r (fun h => (List.mem_cons.1 h).elim (fun h => hr (by rw [h]; decide)) c), hk r]
      intro h
      have key : ∀ x ∈ Reg.x2 :: rdClob ++ [Reg.x24], x ∈ callerClob ∨ x ∈ Reg.x2 :: [.x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24] := by decide
      exact (key r h).elim hr c

theorem copyOpening_cold {s : MachineState} {i a : Nat} {nd : Node}
    (hi : i < 512) (ha : a = 0x2040 ∨ a = 0x2020) (pc : s.pc = 0x4c24#64)
    (x18 : s.getReg .x18 = BitVec.ofNat 64 i) (x28 : s.getReg .x28 = 0x730000#64)
    (x29 : s.getReg .x29 = BitVec.ofNat 64 a) (x31 : s.getReg .x31 = 0x2000#64)
    (h : NodeAt s (BitVec.ofNat 64 (0x730000 + 32 * (i ^^^ 1))) nd) :
    ∃ t, ColdSteps s 12 12 t ∧ t.pc = (if a = 0x2040 then 0x4c24#64 else 0x4c54#64) ∧
      t.getReg .x18 = BitVec.ofNat 64 (i / 2) ∧ t.getReg .x29 = BitVec.ofNat 64 (a - 32) ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x18, .x29] s t ∧ MemEqOutside [(a, a + 32)] s t ∧
      NodeAt t (BitVec.ofNat 64 a) nd := by
  obtain ⟨e, g, b⟩ := opening_index i hi
  have src : s.getReg .x28 + (s.getReg .x18 ^^^ 1#64) <<< 5 = BitVec.ofNat 64 (0x730000 + 32 * (i ^^^ 1)) := by
    rw [x28, x18, e]; exact bv_ofNat_add 0x730000 _
  have ok : bG.res.obligsSafe s := by
    simp only [Result.obligsSafe, bG.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval]
    change safeAccessValid (s.getReg .x29 + 16#64) 8 = true ∧ safeAccessValid (s.getReg .x29 + 8#64) 8 = true ∧
      safeAccessValid (s.getReg .x29 + 0#64) 8 = true ∧
      safeAccessValid (s.getReg .x28 + (s.getReg .x18 ^^^ 1#64) <<< 5 + 16#64) 8 = true ∧
      safeAccessValid (s.getReg .x28 + (s.getReg .x18 ^^^ 1#64) <<< 5 + 8#64) 8 = true ∧
      safeAccessValid (s.getReg .x28 + (s.getReg .x18 ^^^ 1#64) <<< 5 + 0#64) 8 = true
    rw [src, x29]; simp only [bv_ofNat_add _ 16, bv_ofNat_add _ 8, BitVec.add_zero]
    refine ⟨FtsOwn.sav8Lo ?_ ?_, FtsOwn.sav8Lo ?_ ?_, FtsOwn.sav8Lo ?_ ?_, FtsOwn.sav8Lo ?_ ?_, FtsOwn.sav8Lo ?_ ?_, FtsOwn.sav8Lo ?_ ?_⟩ <;> omega
  have st := sto3 (s := s) (t := bG.res.toState s) (a := a) (x := nodeLo0 nd) (y := nodeLo1 nd)
    (z := BitVec.ofNat 64 (nodeHiBit nd)) (by omega) (fun w => by
      have z : s.getReg .x29 + 0#64 = BitVec.ofNat 64 a := (BitVec.add_zero _).trans x29
      refine Eq.trans ?_ (congrArg (fun q => if w = BitVec.ofNat 64 a + 16#64 then BitVec.ofNat 64 (nodeHiBit nd) else
        if w = BitVec.ofNat 64 a + 8#64 then nodeLo1 nd else if w = q then nodeLo0 nd else s.getMem w) z)
      rw [← x29, ← h.1, ← h.2.1, ← h.2.2, ← src]; rfl)
  refine ⟨_, symRun_cold_sound bG (CodeAt.sub codeAt_SG_quarter 13 12 (by decide)) s pc ok, ?_, ?_, ?_,
    SymState.regsPreserved rfl s _, st.2.2.2, st.1, st.2.1, st.2.2.1⟩
  · simp only [Result.toState, SymState.toState, bG.res, E.eval, BinOp.eval, x29, x31]
    rcases ha with rfl | rfl <;> decide
  · change s.getReg .x18 >>> 1 = _
    rw [x18, g]
  · change s.getReg .x29 + 0xffffffffffffffe0#64 = _
    rw [x29]; rcases ha with rfl | rfl <;> decide

theorem runGuards_cold (s : MachineState) (hpc : s.pc = 0x2fd4#64) {j n : Nat} {lo hi : Node}
    (hj : j < 512) (h18 : s.getReg .x18 = BitVec.ofNat 64 j) (h23 : s.getReg .x23 = 0xb0000#64)
    (nc : s.getMem (0xb0000#64 + BitVec.ofNat 64 (32 * j + 24)) = BitVec.ofNat 64 n)
    (high : NodeAt s (BitVec.ofNat 64 (0x730000 + 32 * (j / 2 ^^^ 1))) hi)
    (low : NodeAt s (BitVec.ofNat 64 (0x730000 + 32 * (j ^^^ 1))) lo) :
    ∃ t, ColdSteps s (6 + 1 + 3 + 12 + 12 + 2) (6 + 1 + 3 + 12 + 12 + 2) t ∧ t.pc = 0x2ff0#64 ∧
      t.getReg .x18 = BitVec.ofNat 64 (j / 4) ∧ t.getReg .x30 = BitVec.ofNat 64 (mnodeA 0) ∧
      RegsPreserved (.x18 :: callerClob) s t ∧ MemEqOutside [(0x1a40, 0x1a48), (0x2020, 0x2060)] s t ∧
      NonceAt t 4 n ∧ NodeAt t 0x2020#64 hi ∧ NodeAt t 0x2040#64 lo := by
  have ea : s.getReg .x23 + s.getReg .x18 <<< 5 + 24#64 = 0xb0000#64 + BitVec.ofNat 64 (32 * j + 24) := by
    rw [h23, h18, bv_shl_ofNat_eq j 5 (by decide) (by omega), BitVec.add_assoc, bv_ofNat_add _ 24, Nat.mul_comm]; rfl
  have ok : bN.res.obligsSafe s := by
    simp only [Result.obligsSafe, bN.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval]
    change safeAccessValid (s.getReg .x23 + s.getReg .x18 <<< 5 + 24#64) 8 = true
    rw [ea, bv_ofNat_add 0xb0000]; exact FtsOwn.sav8Lo (by omega) (by omega)
  have sn := symRun_cold_sound bN (bsAt 73 6 (by decide)) s hpc ok
  have sj := symRun_cold_sound bJ (bsAt 79 1 (by decide)) (bN.res.toState s) rfl trivial
  have sa := symRun_cold_sound bA (CodeAt.sub codeAt_SG_quarter 10 3 (by decide)) (bJ.res.toState (bN.res.toState s)) rfl trivial
  let u := bA.res.toState (bJ.res.toState (bN.res.toState s))
  have s1 : ColdSteps s (6 + 1 + 3) (6 + 1 + 3) u := (sn.trans sj).trans sa
  have r1 : RegsPreserved callerClob s u := by
    have r : RegsPreserved callerClob s (bN.res.toState s) := SymState.regsPreserved rfl s _
    have rj : RegsPreserved callerClob (bN.res.toState s) (bJ.res.toState (bN.res.toState s)) := SymState.regsPreserved rfl _ _
    exact (r.trans rj (c := callerClob) (fun _ h => h) (fun _ h => h)).trans (SymState.regsPreserved rfl (bJ.res.toState (bN.res.toState s)) _ :
      RegsPreserved callerClob (bJ.res.toState (bN.res.toState s)) u) (fun _ h => h) (fun _ h => h)
  have f1 : ∀ a, u.getMem a = if a = 0x1a40#64 then BitVec.ofNat 64 n else s.getMem a := fun a => by
    rw [← nc, ← ea]; rfl
  have f : MemEqOutside [(0x1a40, 0x1a48)] s u := fun a ha => by
    rw [f1, if_neg]; rintro rfl; have := ha _ List.mem_cons_self; simp at this
  have un : u.getMem 0x1a40#64 = BitVec.ofNat 64 n := by rw [f1, if_pos rfl]
  have pc : u.pc = 0x4c24#64 := rfl
  have b : u.getReg .x28 = 0x730000#64 := rfl
  have d : u.getReg .x29 = 0x2040#64 := rfl
  have e : u.getReg .x30 = 0x3000#64 := rfl
  have g : u.getReg .x31 = 0x2000#64 := rfl
  clear sn sj sa f1
  generalize hu : u = v at s1 r1 f un pc b d e g
  have b0 := (opening_index j hj).2.2
  have b1 := (opening_index (j / 2) (by omega)).2.2
  obtain ⟨w, sw, pw, w18, w29, rw', fw, low'⟩ := copyOpening_cold (a := 0x2040) hj (.inl rfl) pc
    ((r1 _ (by decide)).trans h18) b d g (node_frame f (by omega) (by simp only [List.forall_mem_singleton]; omega) low)
  obtain ⟨z, sz, pz, z18, _, rz, fz, high'⟩ := copyOpening_cold (a := 0x2020) (by omega) (.inr rfl) pw w18
    ((rw' _ (by decide)).trans b) w29 ((rw' _ (by decide)).trans g)
    (node_frame fw (by omega) (by simp only [List.forall_mem_singleton]; omega)
      (node_frame f (by omega) (by simp only [List.forall_mem_singleton]; omega) high))
  have endpc : z.pc = 0x4c54#64 := pz
  have last := symRun_cold_sound bZ (CodeAt.sub codeAt_SG_quarter 25 2 (by decide)) z endpc trivial
  have r : RegsPreserved [.x30] z (bZ.res.toState z) := SymState.regsPreserved rfl z _
  have mem : ∀ a, (bZ.res.toState z).getMem a = z.getMem a := fun _ => rfl
  rw [Nat.div_div_eq_div_mul] at z18
  refine ⟨_, ((s1.trans sw).trans sz).trans last, rfl, (r _ (by decide)).trans z18, ?_, ?_, ?_, ?_,
    NodeAt.same mem high', NodeAt.same mem (node_frame fz (by decide) (by simp) low')⟩
  · change z.getReg .x30 + 160#64 = _
    rw [rz _ (by decide), rw' _ (by decide), e]; rfl
  · exact ((r1.trans rw' (c := .x18 :: callerClob) (by decide) (by decide)).trans rz (fun _ h => h) (by decide)).trans r (fun _ h => h) (by decide)
  · intro a ha
    simp only [List.forall_mem_cons] at ha
    rw [mem, fz a (by simp only [List.forall_mem_singleton]; omega), fw a (by simp only [List.forall_mem_singleton]; omega)]
    exact f a (by simpa using ha.1)
  · exact (mem _).trans ((getMem_frame (n := 0x1a40) fz (by decide) (by simp)).trans
      ((getMem_frame (n := 0x1a40) fw (by decide) (by simp)).trans un))

theorem runFound_cold (s : MachineState) (hpc : s.pc = 0x2fd4#64) {q : Nat} {gd : GoodDigest} {p : VT × VT}
    (h : PairFAt s 0xb0000#64 gd.pos.uLog p) (g : Node) (eds : List Node)
    (h2 : s.getReg .x2 = BitVec.ofNat 64 q) (h18 : s.getReg .x18 = BitVec.ofNat 64 (quarterIdx gd))
    (h23 : s.getReg .x23 = 0xb0000#64) :
    let f := openFts gd p g eds
    let k := 36 + 12 * gd.pos.uLog + 9
    ∃ v, ColdSteps s k k v ∧ v.pc = 0x3140#64 ∧ v.getReg .x5 = BitVec.ofNat 64 (q + 80) ∧ v.getReg .x16 = 1#64 ∧
      NodeRegs v .x10 .x11 .x12 p.1.val ∧ NodeRegs v .x13 .x14 .x15 p.2.val ∧ RegsPreserved (.x18 :: callerClob) s v ∧
      MemEqOutside [(0x1a40, 0x1a48), (0x2020, 0x2060), (mnodeA 0, mnodeA gd.pos.uLog)] s v ∧ NonceAt v 4 f.nonce ∧
      NodeAt v 0x2020#64 (f.edges.getD 0 0) ∧ NodeAt v 0x2040#64 (f.edges.getD 1 0) ∧
      (∀ k < gd.pos.uLog, NodeAt v (BitVec.ofNat 64 (mnodeA k)) (f.path.getD k 0)) ∧
      InMerkle p.1.val ∧ InMerkle p.2.val := by
  let f := openFts gd p g eds
  obtain ⟨_, hj, hdiv, _⟩ := quarter_bounds gd
  obtain ⟨nc, high, low, paths, i1⟩ := opens_pair gd h g eds
  obtain ⟨u, s1, p1, a18, a30, r1, f1, nu, hu, lu⟩ := runGuards_cold s hpc hj h18 h23 nc high low
  have hU := uLog_mem gd.pos
  have hj' : quarterIdx gd / 4 / 2 ^ gd.pos.uLog = 1 := by
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm, ← show (2 : Nat) ^ 2 = 4 from rfl, ← pow_add]; exact hdiv
  have kp : ∀ {k : Nat} {z : Node}, k < 128 → NodeAt s (0xb0000#64 + BitVec.ofNat 64 (32 * k)) z →
      NodeAt u (0xb0000#64 + BitVec.ofNat 64 (32 * k)) z := fun hk h => by
    rw [bv_ofNat_add 0xb0000] at h ⊢
    exact node_frame f1 (by omega) (by simp only [List.forall_mem_cons]; exact ⟨by omega, by omega, by simp⟩) h
  obtain ⟨n, hn⟩ : ∃ n, n + 1 = gd.pos.uLog := ⟨gd.pos.uLog - 1, by omega⟩
  obtain ⟨v, s2, p2, r2, m2, n2⟩ := pathLoop_cold (hp := 0xb0000) hj' (by omega) rfl (by decide) (by decide)
    (fun k => f.path.getD k 0) (fun k hk => (paths k hk).2) n 0 u (by omega) p1
    (by rw [pow_zero, Nat.div_one]; exact a18) ((r1 _ (by decide)).trans h23) a30
    fun i hi => kp (idx_arith _ ((Nat.div_le_self _ _).trans_lt (by omega))).2.2.2 (paths i hi).1
  rw [hn] at s2
  have v23 : v.getReg .x23 = BitVec.ofNat 64 0xb0000 := (r2 _ (by decide)).trans ((r1 _ (by decide)).trans h23)
  have v2 : v.getReg .x2 = BitVec.ofNat 64 q := (r2 _ (by decide)).trans ((r1 _ (by decide)).trans h2)
  have top : ∀ k z, k < 128 → NodeAt s (0xb0000#64 + BitVec.ofNat 64 (32 * k)) z → NodeAt v (BitVec.ofNat 64 (0xb0000 + 32 * k)) z := fun k z hk a => by
    have := kp hk a
    rw [bv_ofNat_add 0xb0000] at this
    exact node_frame m2 (by omega) (by simp only [List.forall_mem_singleton]; unfold mnodeA; omega) this
  have t1 := top 2 _ (by decide) (vt_node h.left)
  have t2 := top 3 _ (by decide) (vt_node h.right)
  have o3 : bE.res.obligsSafe v := by
    simp only [Result.obligsSafe, bE.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval]
    have w : ∀ j, j % 8 = 0 → j ≤ 104 → safeAccessValid (v.getReg .x23 + BitVec.ofNat 64 j) 8 = true := fun j a b => by
      rw [v23, bv_ofNat_add]; exact FtsOwn.sav8Lo (by omega) (by omega)
    exact ⟨w 104 rfl (by decide), w 96 rfl (by decide), w 72 rfl (by decide), w 64 rfl (by decide)⟩
  have e : ∀ j, v.getMem (v.getReg .x23 + BitVec.ofNat 64 j) = v.getMem (BitVec.ofNat 64 (0xb0000 + j)) := fun j => by rw [v23, bv_ofNat_add]
  have b1 := t1.2.1
  have b2 := t2.2.1
  rw [bv_ofNat_add _ 8] at b1 b2
  refine ⟨_, (s1.trans s2).trans (symRun_cold_sound bE (bsAt 92 9 (by decide)) v p2 o3), rfl, (congrArg (· + 80#64) v2).trans (bv_ofNat_add q 80), rfl,
    ⟨(e 64).trans t1.1, (e 72).trans b1, ?_⟩, ⟨(e 96).trans t2.1, (e 104).trans b2, ?_⟩, ?_, ?_, ?_, ?_, ?_, fun k hk => NodeAt.same (fun _ => rfl) (n2 k (Nat.zero_le _) hk), i1⟩
  · rw [hiBit_zero i1.1]; rfl
  · rw [hiBit_zero i1.2]; rfl
  · exact (r1.trans r2 (c := .x18 :: callerClob) (by decide) (by decide)).trans (SymState.regsPreserved rfl v _ : RegsPreserved callerClob v _) (fun _ h => h) (by decide)
  · intro b hb
    simp only [List.forall_mem_cons] at hb
    exact (m2 b (by simpa using hb.2.2.1)).trans (f1 b (by simp only [List.forall_mem_cons]; exact ⟨hb.1, hb.2.1, by simp⟩))
  · exact (getMem_frame (n := 0x1a40) m2 (by decide) (by simp only [List.forall_mem_singleton]; unfold mnodeA; omega)).trans nu
  · exact NodeAt.same (fun _ => rfl) (node_frame (n := 0x2020) m2 (by decide) (by simp [mnodeA]) hu)
  · exact NodeAt.same (fun _ => rfl) (node_frame (n := 0x2040) m2 (by decide) (by simp [mnodeA]) lu)

end Hyb

end ShrincsGolfCandidate.S2769.Machine.FtsSignP
