-- Modified 2026-12-22 (Yukon, P6d: fOpenCode calls shared sibCopySub @ 0x1ac8 twice; embeds sibStubWords (4w @ 0x1cc0) and prepH2 (11w @ 0x1cd0); ours).
-- Modified 2026-12-20 (Yukon, R3B: site 1's unrolled init calls the shared init; the shared init's stores as a loop; the signer relinked -116 B; ours)
-- Modified 2026-12-19 (Yukon, R-s: the top search's program copy jumps to the shared one; the paths head moves into its words; idea: Yukon K5): the last word jumps to the paths head at 0x319c.
-- Modified 2026-12-16 (Yukon, link P1): never-executed sign nops filled with relocated code; base PiHiker PR 984 (3a035605), itself from matejbester PR 974.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- Modified 2026-12-16 by PiHiker. Share two chain call streams and relocate the signer after 0x3010.
-- Modified 2026-12-16 by PiHiker. Pack signer rounds contiguously and relink their callers.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
-- Link the signer tail contiguously from reread through pack and prove the relocated transitions. Tighten the window after the twins routine and relink the out-of-line blocks. Update the two loop target annotations.
import ShrincsGolfCandidate.Match.Machine.SignTop


namespace ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795 (Node nodeLo0 nodeLo1 nodeHiBit)
open Sr Sr.Packed Sr.UO Sr.UO.Guard.Grid
open Ntt.Pass (w)
open Starts (Parts)

set_option maxRecDepth 8000

def sibStubWords : List (BitVec 32) := [
  0x00048693#32, 0x02000793#32, 0x000a8093#32, 0xdfdff06f#32]

def prepH2 : List (BitVec 32) := [
  0x01769813#32, 0x00885813#32, 0x01076733#32, 0x03165813#32, 0x01076733#32,
  0x02775833#32, 0x02777733#32, 0x03871713#32, 0x00f61893#32, 0x0088d893#32, 0x3ec0006f#32]

def fOpenCode : List (BitVec 32) := [
  0x000012b7#32, 0x1102b303#32, 0x1182b383#32, 0x4002b503#32, 0x00100593#32,
  0x007595b3#32, 0x006585b3#32, 0x00359593#32, 0x00155513#32, 0x00a58933#32,
  0x000609b7#32, 0x00591293#32, 0x005982b3#32, 0x0182b503#32, 0x00002ab7#32,
  0xa4aab023#32, 0x00070a37#32,
  -- 17..29 (0x1c8c..0x1cc0): two calls to sibCopySub @ 0x1ac8 + exit to 0x3140
  0x000a0693#32, 0x00098713#32, 0x060a8993#32, 0xfe000793#32, 0x00395813#32, 0xe29ff0ef#32,
  0x00070693#32, 0x000039b7#32, 0x0a098993#32, 0x02000793#32, 0x00100813#32, 0xe11ff0ef#32,
  0x4840106f#32] ++ sibStubWords ++ prepH2 ++ [0x4440106f#32]

theorem fOpen_fits : fOpenCode.length ≤ 46 := by decide

namespace RvsFOpenP


private theorem vt_node {s : MachineState} {heap : Word} {x : VT} {i : Nat}
    (h : VTAt s heap x i) : NodeAt s (heap + w (32 * i)) x.val := by
  cases x <;> exact h.1

private theorem route_succ (n j : Nat) : route (n + 1) j = j.testBit n :: route n j := by
  unfold route; rw [List.range_succ, List.reverse_append, List.map_append]; rfl

private theorem route_tail (n j : Nat) : route (n + 1) j = route n (j / 2) ++ [j.testBit 0] := by
  unfold route
  rw [List.range_succ_eq_map, List.reverse_cons, List.map_append, ← List.map_reverse,
    List.map_map, List.map_singleton]
  congr 1
  exact List.map_congr_left fun i _ => by
    rw [Function.comp_apply, Nat.succ_eq_add_one, Nat.testBit_succ]

private theorem half (j n : Nat) :
    j / 2 ^ n = 2 * (j / 2 ^ (n + 1)) + (if j.testBit n then 1 else 0) := by
  rw [pow_succ, ← Nat.div_div_eq_div_mul, Nat.testBit_eq_decide_div_mod_eq]
  simp only [decide_eq_true_eq]
  split_ifs <;> omega

private theorem flip (m : Nat) : (2 * m) ^^^ 1 = 2 * m + 1 ∧ (2 * m + 1) ^^^ 1 = 2 * m := by
  have a : (2 * m ^^^ 1) / 2 = m := by rw [Nat.xor_div_two]; simp
  have b : ((2 * m + 1) ^^^ 1) / 2 = m := by rw [Nat.xor_div_two]; simp; omega
  have c : (2 * m ^^^ 1) % 2 = 1 := by rw [Nat.xor_mod_two_eq]; omega
  have d : ((2 * m + 1) ^^^ 1) % 2 = 0 := by rw [Nat.xor_mod_two_eq]; omega
  omega

private theorem eighth_route (u o e : Nat) (he : e < 8) :
    route (u + 3) (8 * (2 ^ u + o) + e) = route u o ++ route 3 e := by
  have htop : route u (2 ^ u + o) = route u o := by
    unfold route
    apply List.map_congr_left
    intro i hi
    exact Nat.testBit_two_pow_add_gt (List.mem_range.mp (List.mem_reverse.mp hi)) _
  rw [route_tail (n := u + 2), route_tail (n := u + 1), route_tail (n := u),
    route_tail (n := 2), route_tail (n := 1), route_tail (n := 0)]
  rw [show (8 * (2 ^ u + o) + e) / 2 / 2 / 2 = 2 ^ u + o by omega, htop]
  simp only [show route 0 (e / 2 / 2 / 2) = [] from rfl, List.nil_append, List.append_assoc,
    Nat.testBit_zero,
    show (8 * (2 ^ u + o) + e) % 2 = e % 2 by omega,
    show (8 * (2 ^ u + o) + e) / 2 % 2 = e / 2 % 2 by omega,
    show (8 * (2 ^ u + o) + e) / 2 / 2 % 2 = e / 2 / 2 % 2 by omega]

private def siblingAt (s : MachineState) (heap : Word) (k i : Nat) (v m : Node) : Prop :=
  if k < 3 then NodeAt s (w (0x70000 + 32 * i)) m
  else NodeAt s (heap + w (32 * i)) v

private theorem sibling_at {s : MachineState} {heap : Word} {n i : Nat} {x : VT}
    (a : VTAt s heap x i) (m : MidAt s x n i) :
    siblingAt s heap n i x.val x.mid := by
  unfold siblingAt
  split
  · cases x with
    | low => exact m
    | up => exact m.1 (by omega)
  · exact vt_node a

private structure Opens (s : MachineState) (heap : Word) (n j : Nat)
    (o : List Node × Nat) (ms : List Node) : Prop where
  nonce : s.getMem (heap + w (32 * j + 24)) = w o.2
  pathLen : o.1.length = n
  savedLen : ms.length = n
  sib : ∀ k < n, siblingAt s heap k (j / 2 ^ k ^^^ 1) (o.1.getD k 0) (ms.getD k 0)

private theorem Opens.snoc {s : MachineState} {heap : Word} {n j : Nat}
    {o : List Node × Nat} {ms : List Node} {z m : Node}
    (h : Opens s heap n j o ms) (hz : siblingAt s heap n (j / 2 ^ n ^^^ 1) z m) :
    Opens s heap (n + 1) j (o.1 ++ [z], o.2) (ms ++ [m]) := by
  refine ⟨h.nonce, by simp [h.pathLen], by simp [h.savedLen], fun k hk => ?_⟩
  have push (xs : List Node) (a : Node) (hl : xs.length = n) :
      (xs ++ [a]).getD k 0 = if k < n then xs.getD k 0 else a := by
    by_cases h' : k < n
    · rw [if_pos h', List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]; rfl
    · rw [if_neg h', List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
        show k - xs.length = 0 by omega]; rfl
  dsimp only
  rw [push _ _ h.pathLen, push _ _ h.savedLen]
  by_cases h' : k < n
  · simpa only [if_pos h'] using h.sib k h'
  · obtain rfl : k = n := by omega
    simpa only [if_neg (lt_irrefl k)] using hz

private theorem opens_step {s : MachineState} {heap : Word} {n j : Nat} {x y : VT}
    (h1 : VTAt s heap x (2 * (j / 2 ^ (n + 1))))
    (h2 : VTAt s heap y (2 * (j / 2 ^ (n + 1)) + 1))
    (m1 : MidAt s x n (2 * (j / 2 ^ (n + 1))))
    (m2 : MidAt s y n (2 * (j / 2 ^ (n + 1)) + 1))
    (ix : j / 2 ^ n = 2 * (j / 2 ^ (n + 1)) →
      Opens s heap n j (x.path (route n j)) (x.openings (route n j)))
    (iy : j / 2 ^ n = 2 * (j / 2 ^ (n + 1)) + 1 →
      Opens s heap n j (y.path (route n j)) (y.openings (route n j))) :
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
    exact (iy e).snoc (by rw [e, f.2]; exact sibling_at h1 m1)
  · rw [if_neg hb, Nat.add_zero] at e
    simp only [if_neg hb]
    exact (ix e).snoc (by rw [e, f.1]; exact sibling_at h2 m2)

private theorem opens_vt {s : MachineState} {heap : Word} {j : Nat} :
    ∀ {n : Nat} {t : Tr} {x : VT}, FFit n t x →
      VTAt s heap x (j / 2 ^ n) → MidAt s x n (j / 2 ^ n) →
      Opens s heap n j (x.path (route n j)) (x.openings (route n j)) := by
  intro n
  induction n with
  | zero =>
    intro t x hx h _
    cases t <;> cases x <;> simp only [FFit] at hx
    exact ⟨by have := h.2; rw [pow_zero, Nat.div_one] at this; exact this,
      rfl, rfl, fun _ hk => by omega⟩
  | succ n ih =>
    intro t x hx h m
    cases t <;> cases x <;> simp only [FFit] at hx
    rw [route_succ, VT.path, VT.openings]
    exact opens_step h.2.1 h.2.2 m.2.1 m.2.2
      (fun e => ih hx.2.1 (by rw [e]; exact h.2.1) (by rw [e]; exact m.2.1))
      (fun e => ih hx.2.2 (by rw [e]; exact h.2.2) (by rw [e]; exact m.2.2))

private def eighthIdx (gd : GoodDigest) : Nat :=
  8 * (gd.pos.U + gd.owner 0) + gd.ch.leaf 0 / 2

private theorem eighth_bounds (gd : GoodDigest) :
    eighthIdx gd / 8 = gd.pos.U + gd.owner 0 ∧ eighthIdx gd < 1024 ∧
    eighthIdx gd / 2 ^ (gd.pos.uLog + 3) = 1 ∧ gd.ch.leaf 0 < 16 ∧
    gd.owner 0 < gd.pos.U := by
  have ho : gd.owner 0 < gd.pos.U := FtsSignP.owner_lt gd (by decide : 0 < 15)
  have hl : gd.ch.leaf 0 < 16 := by
    rw [CodeW.Choice.leaf, dif_pos (by decide : 0 < 15)]
    exact (gd.ch.lf ⟨0, by decide⟩).isLt
  unfold eighthIdx HTPos.U at *
  rcases FtsSignP.uLog_mem gd.pos with h | h | h <;> rw [h] at ho ⊢ <;> omega

private theorem opens_pair {s : MachineState} {heap : Word} (gd : GoodDigest) {p : VT × VT}
    (h : PairFAt s heap gd.pos.uLog p) (g : Node) (eds : List Node) :
    let j := eighthIdx gd
    let f := openFts gd p g eds
    s.getMem (heap + w (32 * j + 24)) = w f.nonce ∧
    NodeAt s (w (0x70000 + 32 * (j / 4 ^^^ 1))) (f.edges.getD 0 0) ∧
    NodeAt s (w (0x70000 + 32 * (j / 2 ^^^ 1))) (f.edges.getD 1 0) ∧
    NodeAt s (w (0x70000 + 32 * (j ^^^ 1))) (f.edges.getD 2 0) ∧
    (∀ k < gd.pos.uLog,
      NodeAt s (heap + w (32 * (j / 8 / 2 ^ k ^^^ 1))) (f.path.getD k 0)) := by
  let j := eighthIdx gd
  obtain ⟨_, _, hj, hl, _⟩ := eighth_bounds gd
  change j / 2 ^ (gd.pos.uLog + 3) = 1 at hj
  have hh := h.fit
  cases ht : ftsShape gd.pos.uLog with
  | tip => rw [ht] at hh; exact hh.elim
  | join _ _ a b =>
    rw [ht] at hh
    have hu := FtsSignP.uLog_mem gd.pos
    have hs := opens_step (n := gd.pos.uLog + 2) (j := j) (s := s) (heap := heap)
      (x := p.1) (y := p.2)
      (by rw [hj]; exact h.left) (by rw [hj]; exact h.right)
      (by rw [hj]; exact h.mids.1) (by rw [hj]; exact h.mids.2)
      (fun e => opens_vt hh.1 (by rw [e, hj]; exact h.left) (by rw [e, hj]; exact h.mids.1))
      (fun e => opens_vt hh.2 (by rw [e, hj]; exact h.right) (by rw [e, hj]; exact h.mids.2))
    dsimp only [openFts]
    rw [← eighth_route gd.pos.uLog (gd.owner 0) (gd.ch.leaf 0 / 2) (by omega),
      show 8 * (2 ^ gd.pos.uLog + gd.owner 0) + gd.ch.leaf 0 / 2 = j from rfl,
      route_succ (gd.pos.uLog + 2), openPair]
    dsimp only at hs ⊢
    have hlen := hs.savedLen
    rw [List.length_append, List.length_singleton] at hlen
    have s0 := hs.sib 0 (by omega)
    have s1 := hs.sib 1 (by omega)
    have s2 := hs.sib 2 (by omega)
    simp only [siblingAt,
      if_pos (by decide : 0 < 3), if_pos (by decide : 1 < 3), if_pos (by decide : 2 < 3),
      pow_zero, Nat.div_one, pow_one, show (2 : Nat) ^ 2 = 4 from rfl,
      List.getD_eq_getElem?_getD] at s0 s1 s2
    rw [List.getElem?_append_left (by omega)] at s0 s1 s2
    refine ⟨hs.nonce, s2, s1, s0, fun k hk => ?_⟩
    have he := hs.sib (3 + k) (by omega)
    rw [siblingAt, if_neg (by omega), pow_add, ← Nat.div_div_eq_div_mul] at he
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
    exact he


private abbrev pcAt (i : Nat) : Word := 0x1c48#64 + w (4 * i)
private abbrev seg (i n : Nat) : List (BitVec 32) := (fOpenCode.drop i).take n

private theorem fOpenCode_len : fOpenCode.length = 46 := rfl

shrincs_block bIdx      := symRun {} (seg 0 10)  (pcAt 0)  10
shrincs_block bNonce    := symRun {} (seg 10 7)  (pcAt 10) 7
shrincs_block bCall1    := symRun {} (seg 17 5)  (pcAt 17) 5
shrincs_block bJal1     := symRun {} (seg 22 1)  (pcAt 22) 1
shrincs_block bCall2    := symRun {} (seg 23 5)  (pcAt 23) 5
shrincs_block bJal2     := symRun {} (seg 28 1)  (pcAt 28) 1
shrincs_block bExit     := symRun {} (seg 29 1)  (pcAt 29) 1
shrincs_block bSibLoop  := symRun {} (hlpPathLoop.take 12) 0x1ac8#64 12
shrincs_block bSibRet   := symRun {} (hlpPathLoop.drop 12) 0x1af8#64 1

private theorem valid8 {n : Nat} (h8 : n % 8 = 0) (hle : n + 8 ≤ MEMORY_BYTES) :
    accessValid (BitVec.ofNat 64 n) 8 = true := by
  have hlt : n < 2 ^ 64 := by unfold MEMORY_BYTES at hle; omega
  simp [accessValid, rangeValid, bv_ofNat_toNat_of_lt hlt, h8, hle]

private theorem nodeAt_same {s t : MachineState} {a : Word} {nd : Node}
    (hm : ∀ x, t.getMem x = s.getMem x) (h : NodeAt s a nd) : NodeAt t a nd :=
  ⟨(hm _).trans h.1, (hm _).trans h.2.1, (hm _).trans h.2.2⟩

private theorem idx_arith (i : Nat) (hi : i < 1024) :
    (w i ^^^ 1#64) <<< 5 = w (32 * (i ^^^ 1)) ∧
    w i >>> 1 = w (i / 2) ∧ i ^^^ 1 < 1024 := by
  have hb : i ^^^ 1 < 1024 := by
    have hdiv : (i ^^^ 1) / 2 = i / 2 ^^^ 1 / 2 := Nat.xor_div_two
    simp only [show 1 / 2 = (0 : Nat) from rfl, Nat.xor_zero] at hdiv
    omega
  refine ⟨?_, ?_, hb⟩
  · rw [show (w i ^^^ 1#64) = w (i ^^^ 1) from by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_xor, bv_ofNat_toNat_of_lt (by omega),
            bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)],
        bv_shl_ofNat_eq _ 5 (by decide) (by omega), Nat.mul_comm]
    rfl
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt (by omega),
      bv_ofNat_toNat_of_lt (by omega), Nat.shiftRight_eq_div_pow]

private theorem sto3 {s t : MachineState} {a : Nat} {x y z : Word} (ha : a + 24 < 2 ^ 64)
    (h : ∀ b, t.getMem b =
      if b = w a + 16#64 then z
      else if b = w a + 8#64 then y
      else if b = w a then x else s.getMem b) :
    t.getMem (w a) = x ∧ t.getMem (w a + 8#64) = y ∧ t.getMem (w a + 16#64) = z ∧
      MemEqOutside [(a, a + 32)] s t := by
  have e8 : w a + 8#64 = w (a + 8) := bv_ofNat_add a 8
  have e16 : w a + 16#64 = w (a + 16) := bv_ofNat_add a 16
  rw [e8, e16] at h ⊢
  have ne : ∀ i j, i < 2 ^ 64 → j < 2 ^ 64 → i ≠ j → w i ≠ w j := fun i j hi hj hn c => hn (by
    have := congrArg BitVec.toNat c
    rwa [bv_ofNat_toNat_of_lt hi, bv_ofNat_toNat_of_lt hj] at this)
  refine ⟨?_, ?_, ?_, fun b hb => ?_⟩
  · rw [h, if_neg (ne _ _ (by omega) (by omega) (by omega)),
      if_neg (ne _ _ (by omega) (by omega) (by omega)), if_pos rfl]
  · rw [h, if_neg (ne _ _ (by omega) (by omega) (by omega)), if_pos rfl]
  · rw [h, if_pos rfl]
  · have hb := hb _ List.mem_cons_self
    have n0 : b ≠ w a := fun c => by
      rw [c, bv_ofNat_toNat_of_lt (by omega)] at hb; simp only at hb; omega
    have ne' : ∀ i, i ≤ 16 → b ≠ w (a + i) := fun i hi c => by
      rw [c, bv_ofNat_toNat_of_lt (by omega)] at hb; simp only at hb; omega
    rw [h, if_neg (ne' 16 (by omega)), if_neg (ne' 8 (by omega)), if_neg n0]

private theorem runIdx {im : Image} (hc : CodeAt im 0x1c48 fOpenCode)
    {s : MachineState} {gd : GoodDigest} (hpc : s.pc = 0x1c48#64) (hdig : DigMem s gd) :
    ∃ t, Steps im s 10 10 t ∧ t.pc = pcAt 10 ∧ t.getReg .x18 = w (eighthIdx gd) ∧
      ∀ a, t.getMem a = s.getMem a := by
  have sub := CodeAt.sub hc 0 10 (by rw [fOpenCode_len]; decide)
  have st := symRun_sound bIdx sub s hpc trivial
  have hown : s.getMem 0x1110#64 = w (gd.owner 0) := hdig.own0
  have hu : s.getMem 0x1118#64 = w gd.pos.uLog := hdig.uLog
  have hlf : s.getMem 0x1400#64 = w (gd.ch.leaf 0) := hdig.leaves 0 (by decide)
  have hU := FtsSignP.uLog_mem gd.pos
  refine ⟨_, st, rfl, ?_, fun _ => rfl⟩
  simp only [Result.toState, SymState.toState, bIdx.res, MachineState.getReg, RegFile.get,
    E.eval, BinOp.eval]
  rw [hown, hu, hlf]
  obtain ⟨_, _, _, hlf16, hlt⟩ := eighth_bounds gd
  have hU' : gd.pos.uLog = 4 ∨ gd.pos.uLog = 5 ∨ gd.pos.uLog = 6 := hU
  have hlt' : gd.owner 0 < 2 ^ gd.pos.uLog := hlt
  have hlf_lt : gd.ch.leaf 0 < 2 ^ 64 := by omega
  have hs1 : (1#64 : Word) <<< ((w gd.pos.uLog).toNat % 64) = w (2 ^ gd.pos.uLog) := by
    rcases hU' with h | h | h <;> rw [h] <;> decide
  have hs2 : (w (2 ^ gd.pos.uLog) + w (gd.owner 0)) <<< ((3#64 : Word).toNat % 64) =
      w (8 * (2 ^ gd.pos.uLog + gd.owner 0)) := by
    have hb : 2 ^ gd.pos.uLog + gd.owner 0 < 2048 := by
      rcases hU' with h | h | h <;> rw [h] at hlt' ⊢ <;> omega
    rw [show (3#64 : Word).toNat % 64 = 3 from rfl, w, w, bv_ofNat_add,
      bv_shl_ofNat_eq _ 3 (by decide) (by omega),
      show (2 : Nat) ^ 3 = 8 from rfl, Nat.mul_comm]
  have hs3 : w (gd.ch.leaf 0) >>> ((1#64 : Word).toNat % 64) = w (gd.ch.leaf 0 / 2) := by
    apply BitVec.eq_of_toNat_eq
    rw [show (1#64 : Word).toNat % 64 = 1 from rfl, BitVec.toNat_ushiftRight,
      bv_ofNat_toNat_of_lt hlf_lt, bv_ofNat_toNat_of_lt (by omega), Nat.shiftRight_eq_div_pow]
  rw [if_neg (by decide), hs1, hs2, hs3, bv_ofNat_add]
  rfl

private theorem runNonce {im : Image} (hc : CodeAt im 0x1c48 fOpenCode)
    {s : MachineState} {j n : Nat} (hpc : s.pc = pcAt 10) (hj : j < 1024)
    (h18 : s.getReg .x18 = w j) (hnc : s.getMem (0x60000#64 + w (32 * j + 24)) = w n) :
    ∃ t, Steps im s 7 7 t ∧ t.pc = pcAt 17 ∧
      t.getReg .x18 = w j ∧ t.getReg .x19 = 0x60000#64 ∧
      t.getReg .x20 = 0x70000#64 ∧ t.getReg .x21 = 0x2000#64 ∧
      MemEqOutside [(0x1a40, 0x1a48)] s t ∧ t.getMem 0x1a40#64 = w n := by
  have sub := CodeAt.sub hc 10 7 (by rw [fOpenCode_len]; decide)
  have haddr : 0x60000#64 + (s.getReg .x18 <<< 5) + 24#64 = 0x60000#64 + w (32 * j + 24) := by
    rw [h18, w, bv_shl_ofNat_eq _ 5 (by decide) (by omega), show (2 : Nat) ^ 5 = 32 from rfl,
      Nat.mul_comm, BitVec.add_assoc, bv_ofNat_add]
  have hok : bNonce.res.obligs s := by
    simp only [Result.obligs, bNonce.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
    have heq : s.getReg .x18 <<< ((5#64).toNat % 64) + 393240#64 = w (0x60000 + (32 * j + 24)) := by
      rw [show (5#64 : Word).toNat % 64 = 5 from rfl,
        ← show (0x60000#64 : Word) + 24#64 = 393240#64 from rfl,
        ← BitVec.add_assoc, BitVec.add_comm (s.getReg .x18 <<< 5) 0x60000#64,
        haddr, bv_ofNat_add 0x60000]
    rw [heq]; exact valid8 (by omega) (by unfold MEMORY_BYTES; omega)
  have st := symRun_sound bNonce sub s hpc hok
  have hmem : ∀ a, (bNonce.res.toState s).getMem a = if a = 0x1a40#64 then w n else s.getMem a := fun a => by
    have heq : s.getReg .x18 <<< ((5#64).toNat % 64) + 393240#64 = 0x60000#64 + w (32 * j + 24) := by
      rw [show (5#64 : Word).toNat % 64 = 5 from rfl,
        ← show (0x60000#64 : Word) + 24#64 = 393240#64 from rfl,
        ← BitVec.add_assoc, BitVec.add_comm (s.getReg .x18 <<< 5) 0x60000#64, haddr]
    simp only [Result.toState, SymState.toState_getMem, bNonce.res, memEval, Addr.eval, E.eval, BinOp.eval]
    change (if a = 0x1a40#64 then s.getMem (s.getReg .x18 <<< ((5#64).toNat % 64) + 393240#64)
      else s.getMem a) = _
    rw [heq, hnc]
  refine ⟨_, st, rfl, h18, rfl, rfl, rfl, fun a ha => ?_, ?_⟩
  · rw [hmem, if_neg]
    rintro rfl
    have := ha _ List.mem_cons_self
    simp at this
  · exact (hmem 0x1a40#64).trans (if_pos rfl)

private theorem sib_step {im : Image} (hsib : CodeAt im 0x1ac8 hlpPathLoop)
    {s : MachineState} {src i dst stride endV : Nat} {nd : Node}
    (hi : i < 1024) (hsrc : src = 0x60000 ∨ src = 0x70000)
    (hdst_ok : 32 ≤ dst ∧ dst % 8 = 0 ∧ dst + 24 ≤ MEMORY_BYTES)
    (hstep : stride = 32 ∨ stride = 2 ^ 64 - 32)
    (hend : endV < 2 ^ 64)
    (hpc : s.pc = 0x1ac8#64) (h13 : s.getReg .x13 = w src)
    (h15 : s.getReg .x15 = w stride) (h16 : s.getReg .x16 = w endV)
    (h18 : s.getReg .x18 = w i) (h19 : s.getReg .x19 = w dst)
    (hnd : NodeAt s (w (src + 32 * (i ^^^ 1))) nd) :
    ∃ t, Steps im s 12 12 t ∧
      t.pc = (if i / 2 ≠ endV then 0x1ac8#64 else 0x1af8#64) ∧
      t.getReg .x18 = w (i / 2) ∧
      t.getReg .x19 = (if stride = 32 then w (dst + 32) else w (dst - 32)) ∧
      RegsPreserved [.x5, .x10, .x11, .x12, .x18, .x19] s t ∧
      MemEqOutside [(dst, dst + 32)] s t ∧ NodeAt t (w dst) nd := by
  have sub := CodeAt.sub hsib 0 12 (by decide)
  obtain ⟨e1, e2, hb⟩ := idx_arith i hi
  have hs : s.getReg .x13 + (s.getReg .x18 ^^^ 1#64) <<< 5 = w (src + 32 * (i ^^^ 1)) := by
    rw [h13, h18, e1]; exact bv_ofNat_add src _
  have hok : bSibLoop.res.obligs s := by
    simp only [Result.obligs, bSibLoop.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
    change accessValid (s.getReg .x19 + 16#64) 8 = true ∧
      accessValid (s.getReg .x19 + 8#64) 8 = true ∧
      accessValid (s.getReg .x19 + 0#64) 8 = true ∧
      accessValid (s.getReg .x13 + (s.getReg .x18 ^^^ 1#64) <<< 5 + 16#64) 8 = true ∧
      accessValid (s.getReg .x13 + (s.getReg .x18 ^^^ 1#64) <<< 5 + 8#64) 8 = true ∧
      accessValid (s.getReg .x13 + (s.getReg .x18 ^^^ 1#64) <<< 5 + 0#64) 8 = true
    rw [hs, h19]
    simp only [bv_ofNat_add _ 16, bv_ofNat_add _ 8, BitVec.add_zero]
    rcases hsrc with rfl | rfl <;>
    refine ⟨valid8 ?_ ?_, valid8 ?_ ?_, valid8 ?_ ?_,
      valid8 ?_ ?_, valid8 ?_ ?_, valid8 ?_ ?_⟩ <;> (try unfold MEMORY_BYTES at *) <;> omega
  have hst := sto3 (s := s) (t := bSibLoop.res.toState s) (a := dst)
    (x := nodeLo0 nd) (y := nodeLo1 nd) (z := BitVec.ofNat 64 (nodeHiBit nd))
    (by unfold MEMORY_BYTES at hdst_ok; omega) (fun b => by
      have z : s.getReg .x19 + 0#64 = w dst := (BitVec.add_zero _).trans h19
      refine Eq.trans ?_ (congrArg (fun q =>
        if b = w dst + 16#64 then BitVec.ofNat 64 (nodeHiBit nd)
        else if b = w dst + 8#64 then nodeLo1 nd
        else if b = q then nodeLo0 nd else s.getMem b) z)
      rw [← h19, ← hnd.1, ← hnd.2.1, ← hnd.2.2, ← hs]; rfl)
  have hne : (w (i / 2) != w endV) = decide (i / 2 ≠ endV) := by
    by_cases h : i / 2 = endV
    · rw [h]; simp
    · rw [decide_eq_true h, bne_iff_ne]
      intro c; have := congrArg BitVec.toNat c
      rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt hend] at this; exact h this
  refine ⟨_, symRun_sound bSibLoop sub s hpc hok, ?_, ?_, ?_,
    SymState.regsPreserved rfl s _, hst.2.2.2, hst.1, hst.2.1, hst.2.2.1⟩
  · change (if s.getReg .x18 >>> 1 != s.getReg .x16 then 0x1ac8#64 else 0x1af8#64) = _
    rw [h18, h16, e2, hne]; simp only [decide_eq_true_eq]
  · change s.getReg .x18 >>> 1 = _; rw [h18, e2]
  · change s.getReg .x19 + s.getReg .x15 = _
    rw [h19, h15]
    rcases hstep with rfl | rfl
    · rw [if_pos rfl]; exact bv_ofNat_add dst 32
    · rw [if_neg (by decide)]
      apply BitVec.eq_of_toNat_eq
      unfold MEMORY_BYTES at hdst_ok
      rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega),
        bv_ofNat_toNat_of_lt (by decide), bv_ofNat_toNat_of_lt (by omega)]
      omega

private theorem sib_ret {im : Image} (hsib : CodeAt im 0x1ac8 hlpPathLoop)
    {s : MachineState} {ret : Word} (hpc : s.pc = 0x1af8#64)
    (h1 : s.getReg .x1 = ret) (hal : ret &&& ~~~1#64 = ret) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = ret ∧ (∀ r, t.getReg r = s.getReg r) ∧
      ∀ a, t.getMem a = s.getMem a := by
  have st := Steps.of_ret (CodeAt.sub hsib 12 1 (by decide)) 0 rfl s hpc
  rw [h1, hal] at st
  exact ⟨_, st, rfl, fun _ => MachineState.getReg_setPC, fun _ => MachineState.getMem_setPC⟩

private theorem runMid3 {im : Image} (hc : CodeAt im 0x1c48 fOpenCode)
    (hsib : CodeAt im 0x1ac8 hlpPathLoop)
    {s : MachineState} {j : Nat} {m2 m1 m0 : Node}
    (hj : j < 1024) (hj8 : 1 ≤ j / 8) (hpc : s.pc = pcAt 17) (h18 : s.getReg .x18 = w j)
    (h19 : s.getReg .x19 = 0x60000#64) (h20 : s.getReg .x20 = 0x70000#64)
    (h21 : s.getReg .x21 = 0x2000#64)
    (hm2 : NodeAt s (w (0x70000 + 32 * (j / 4 ^^^ 1))) m2)
    (hm1 : NodeAt s (w (0x70000 + 32 * (j / 2 ^^^ 1))) m1)
    (hm0 : NodeAt s (w (0x70000 + 32 * (j ^^^ 1))) m0) :
    ∃ t, Steps im s 43 43 t ∧ t.pc = pcAt 23 ∧
      t.getReg .x18 = w (j / 8) ∧ t.getReg .x14 = 0x60000#64 ∧
      MemEqOutside [(slotA 1, slotA 4)] s t ∧
      NodeAt t (w (slotA 1)) m2 ∧ NodeAt t (w (slotA 2)) m1 ∧ NodeAt t (w (slotA 3)) m0 := by
  have stC : Steps im s 5 5 _ := symRun_sound bCall1 (CodeAt.sub hc 17 5 (by rw [fOpenCode_len]; decide)) s hpc trivial
  let u0 := bCall1.res.toState s
  have stJ : Steps im u0 1 1 _ := symRun_sound bJal1 (CodeAt.sub hc 22 1 (by rw [fOpenCode_len]; decide)) u0 rfl trivial
  let u1 := bJal1.res.toState u0
  have r0 : RegsPreserved [.x13, .x14, .x15, .x16, .x19] s u0 := SymState.regsPreserved rfl s _
  have r1 : RegsPreserved [.x1] u0 u1 := SymState.regsPreserved rfl u0 _
  have r01 : RegsPreserved [.x1, .x13, .x14, .x15, .x16, .x19] s u1 := r0.trans r1 (by decide) (by decide)
  have m01 : ∀ a, u1.getMem a = s.getMem a := fun _ => rfl
  have u1_13 : u1.getReg .x13 = w 0x70000 := h20
  have u1_14 : u1.getReg .x14 = 0x60000#64 := h19
  have u1_15 : u1.getReg .x15 = w (2 ^ 64 - 32) := rfl
  have u1_16 : u1.getReg .x16 = w (j / 8) := by
    change s.getReg .x18 >>> 3 = _
    rw [h18, w, bv_shr_ofNat_eq _ 3 (by omega)]; rfl
  have u1_18 : u1.getReg .x18 = w j := (r01 .x18 (by decide)).trans h18
  have u1_19 : u1.getReg .x19 = w 0x2060 := by
    change s.getReg .x21 + 96#64 = _; rw [h21]; decide
  have u1_1 : u1.getReg .x1 = pcAt 23 := rfl
  obtain ⟨v0, sv0, pv0, v0_18, v0_19, rv0, fv0, n3⟩ :=
    sib_step hsib hj (.inr rfl) (by unfold MEMORY_BYTES; decide) (.inr rfl) (by omega)
      rfl u1_13 u1_15 u1_16 u1_18 u1_19 (nodeAt_same m01 hm0)
  rw [if_pos (by omega)] at pv0
  rw [if_neg (by decide)] at v0_19
  have hb1 : j / 2 ^^^ 1 < 1024 := (idx_arith (j / 2) (by omega)).2.2
  have hb2 : j / 4 ^^^ 1 < 1024 := (idx_arith (j / 4) (by omega)).2.2
  obtain ⟨v1, sv1, pv1, v1_18, v1_19, rv1, fv1, n2⟩ :=
    sib_step hsib (by omega) (.inr rfl) (by unfold MEMORY_BYTES; decide) (.inr rfl) (by omega)
      pv0 ((rv0 .x13 (by decide)).trans u1_13) ((rv0 .x15 (by decide)).trans u1_15)
      ((rv0 .x16 (by decide)).trans u1_16) v0_18 v0_19
      (FtsSignP.node_frame fv0 (by omega) (by simp; omega) (nodeAt_same m01 hm1))
  rw [Nat.div_div_eq_div_mul, show (2 : Nat) * 2 = 4 from rfl] at v1_18 pv1
  rw [if_pos (by omega)] at pv1
  rw [if_neg (by decide)] at v1_19
  obtain ⟨v2, sv2, pv2, v2_18, _, rv2, fv2, n1⟩ :=
    sib_step hsib (by omega) (.inr rfl) (by unfold MEMORY_BYTES; decide) (.inr rfl) (by omega)
      pv1 ((rv1 .x13 (by decide)).trans ((rv0 .x13 (by decide)).trans u1_13))
      ((rv1 .x15 (by decide)).trans ((rv0 .x15 (by decide)).trans u1_15))
      ((rv1 .x16 (by decide)).trans ((rv0 .x16 (by decide)).trans u1_16)) v1_18 v1_19
      (FtsSignP.node_frame fv1 (by omega) (by simp; omega)
        (FtsSignP.node_frame fv0 (by omega) (by simp; omega) (nodeAt_same m01 hm2)))
  rw [Nat.div_div_eq_div_mul, if_neg (by omega)] at pv2
  rw [Nat.div_div_eq_div_mul] at v2_18
  have rr := ((rv0.trans rv1 (fun _ h => h) (fun _ h => h)).trans rv2 (fun _ h => h) (fun _ h => h))
  obtain ⟨t, sret, pt, rt, mt⟩ := sib_ret hsib pv2 ((rr .x1 (by decide)).trans u1_1) (by decide)
  have keep14 : t.getReg .x14 = 0x60000#64 := (rt .x14).trans ((rr .x14 (by decide)).trans u1_14)
  refine ⟨t, Steps.of_eq (((((stC.trans stJ).trans sv0).trans sv1).trans sv2).trans sret)
      (by omega) (by omega), pt, (rt .x18).trans v2_18,
    keep14, ?_, nodeAt_same mt n1,
    nodeAt_same mt (FtsSignP.node_frame fv2 (by decide) (by simp [slotA]) n2),
    nodeAt_same mt (FtsSignP.node_frame fv2 (by decide) (by simp [slotA])
      (FtsSignP.node_frame fv1 (by decide) (by simp [slotA]) n3))⟩
  intro q hq
  have hq' := hq _ List.mem_cons_self
  simp only [slotA] at hq'
  rw [mt, fv2 q (by simp; omega), fv1 q (by simp; omega), fv0 q (by simp; omega), m01]

private theorem runPathLoop {im : Image} (hsib : CodeAt im 0x1ac8 hlpPathLoop)
    {j u : Nat} (hj : j / 2 ^ u = 1) (hu : u ≤ 6) (P : Nat → Node) :
    ∀ (m k : Nat) (s : MachineState), k + (m + 1) = u →
      s.pc = 0x1ac8#64 → s.getReg .x13 = 0x60000#64 → s.getReg .x15 = 32#64 → s.getReg .x16 = 1#64 →
      s.getReg .x18 = w (j / 2 ^ k) → s.getReg .x19 = w (mnodeA k) →
      (∀ i < u, NodeAt s (w (0x60000 + 32 * (j / 2 ^ i ^^^ 1))) (P i)) →
      ∃ t, Steps im s (12 * (m + 1)) (12 * (m + 1)) t ∧ t.pc = 0x1af8#64 ∧
        RegsPreserved [.x5, .x10, .x11, .x12, .x18, .x19] s t ∧
        MemEqOutside [(mnodeA k, mnodeA u)] s t ∧
        ∀ i, k ≤ i → i < u → NodeAt t (w (mnodeA i)) (P i) := by
  have hj2 : j < 128 := by
    have h := Nat.lt_mul_div_succ j (Nat.two_pow_pos u)
    rw [hj] at h
    have := Nat.pow_le_pow_right (n := 2) (by decide) hu
    omega
  have hlt : ∀ k, j / 2 ^ k < 128 := fun k => (Nat.div_le_self _ _).trans_lt hj2
  have hdiv : ∀ k, j / 2 ^ k / 2 = j / 2 ^ (k + 1) := fun k => by
    rw [Nat.div_div_eq_div_mul, ← pow_succ]
  intro m
  induction m with
  | zero =>
    intro k s hk hpc h13 h15 h16 h18 h19 hnd
    obtain ⟨t, s1, p1, _, _, r1, m1, n1⟩ :=
      sib_step hsib (by have := hlt k; omega) (.inl rfl)
        (by unfold mnodeA MEMORY_BYTES; omega) (.inl rfl) (by decide)
        hpc h13 h15 h16 h18 h19 (hnd k (by omega))
    obtain rfl : u = k + 1 := by omega
    rw [hdiv, hj, if_neg (by simp)] at p1
    refine ⟨t, s1, p1, r1, m1, fun i h1 h2 => ?_⟩
    obtain rfl : i = k := by omega
    exact n1
  | succ m ih =>
    intro k s hk hpc h13 h15 h16 h18 h19 hnd
    obtain ⟨t, s1, p1, a18, a19, r1, m1, n1⟩ :=
      sib_step hsib (by have := hlt k; omega) (.inl rfl)
        (by unfold mnodeA MEMORY_BYTES; omega) (.inl rfl) (by decide)
        hpc h13 h15 h16 h18 h19 (hnd k (by omega))
    have hne : j / 2 ^ k / 2 ≠ 1 := by
      rw [hdiv]; intro h
      have e : j / 2 ^ u = j / 2 ^ (k + 1) / 2 ^ (m + 1) := by
        rw [Nat.div_div_eq_div_mul, ← pow_add]; congr 2; omega
      rw [h, hj, Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega))] at e
      exact absurd e (by decide)
    rw [if_pos hne] at p1
    rw [if_pos rfl, show mnodeA k + 32 = mnodeA (k + 1) by unfold mnodeA; omega] at a19
    rw [hdiv] at a18
    have keep : ∀ i < u, NodeAt t (w (0x60000 + 32 * (j / 2 ^ i ^^^ 1))) (P i) := fun i hi => by
      have := (idx_arith _ ((hlt i).trans (by decide : 128 < 1024))).2.2
      exact FtsSignP.node_frame m1 (by omega) (by simp [mnodeA]; omega) (hnd i hi)
    obtain ⟨v, s2, p2, r2, m2, n2⟩ := ih (k + 1) t (by omega) p1
      ((r1 .x13 (by decide)).trans h13) ((r1 .x15 (by decide)).trans h15) ((r1 .x16 (by decide)).trans h16)
      a18 a19 keep
    refine ⟨v, by rw [show 12 * (m + 1 + 1) = 12 + 12 * (m + 1) by omega]; exact s1.trans s2,
      p2, r1.trans r2 (fun _ h => h) (fun _ h => h), ?_, fun i h1 h2 => ?_⟩
    · refine (FtsSignP.frame_sub m1 fun n hn => ?_).trans
        (FtsSignP.frame_sub m2 fun n hn => ?_) <;>
      · simp only [List.forall_mem_singleton] at hn ⊢; unfold mnodeA at *; omega
    · by_cases c : i = k
      · subst c; exact FtsSignP.node_frame m2 (by unfold mnodeA; omega) (by simp [mnodeA]; omega) n1
      · exact n2 i (by omega) h2

private theorem runExit {im : Image} (hc : CodeAt im 0x1c48 fOpenCode)
    {s : MachineState} (hpc : s.pc = pcAt 29) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = 0x3140#64 ∧ ∀ a, t.getMem a = s.getMem a := by
  have sub := CodeAt.sub hc 29 1 (by rw [fOpenCode_len]; decide)
  exact ⟨_, symRun_sound bExit sub s hpc trivial, rfl, fun _ => rfl⟩

end RvsFOpenP

theorem fOpen_run {im : Image} (hc : CodeAt im 0x1c48 fOpenCode) : FOpenSpec im := by
  intro hsib s gd q g es hpc hdig hpair hguard hedges
  let j := RvsFOpenP.eighthIdx gd
  let f := openFts gd q g es
  have hu := FtsSignP.uLog_mem gd.pos
  obtain ⟨_, hj, hjdiv, _, _⟩ := RvsFOpenP.eighth_bounds gd
  have hj8 : j / 8 / 2 ^ gd.pos.uLog = 1 := by
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm, ← show (2 : Nat) ^ 3 = 8 from rfl, ← pow_add]
    exact hjdiv
  have hj8_pos : 1 ≤ j / 8 := by
    by_contra h; push Not at h; rw [show j / 8 = 0 by omega] at hj8; simp at hj8
  obtain ⟨hnc, hm2, hm1, hm0, hpaths⟩ := RvsFOpenP.opens_pair gd hpair g es
  obtain ⟨s1, st1, pc1, r18, mem1⟩ := RvsFOpenP.runIdx hc hpc hdig
  have hnc1 : s1.getMem (0x60000#64 + w (32 * j + 24)) = w f.nonce := (mem1 _).trans hnc
  obtain ⟨s2, st2, pc2, s2_18, s2_19, s2_20, s2_21, f2, nc2⟩ :=
    RvsFOpenP.runNonce hc pc1 hj r18 hnc1
  have b0 := (RvsFOpenP.idx_arith j hj).2.2
  have b1 := (RvsFOpenP.idx_arith (j / 2) (by omega)).2.2
  have b2 := (RvsFOpenP.idx_arith (j / 4) (by omega)).2.2
  have liftMid : ∀ {idx : Nat} {nd : Node}, idx < 1024 →
      NodeAt s (w (0x70000 + 32 * idx)) nd → NodeAt s2 (w (0x70000 + 32 * idx)) nd :=
    fun hidx h => FtsSignP.node_frame f2 (by omega) (by simp; omega) (RvsFOpenP.nodeAt_same mem1 h)
  obtain ⟨s3, st3, pc3, s3_18, s3_14, f3, e0_3, e1_3, e2_3⟩ :=
    RvsFOpenP.runMid3 hc hsib hj hj8_pos pc2 s2_18 s2_19 s2_20 s2_21
      (liftMid b2 hm2) (liftMid b1 hm1) (liftMid b0 hm0)
  have stC2 : Steps im s3 5 5 _ := symRun_sound RvsFOpenP.bCall2 (CodeAt.sub hc 23 5 (by rw [RvsFOpenP.fOpenCode_len]; decide)) s3 pc3 trivial
  let s3c := RvsFOpenP.bCall2.res.toState s3
  have stJ2 : Steps im s3c 1 1 _ := symRun_sound RvsFOpenP.bJal2 (CodeAt.sub hc 28 1 (by rw [RvsFOpenP.fOpenCode_len]; decide)) s3c rfl trivial
  let s4 := RvsFOpenP.bJal2.res.toState s3c
  have mem4 : ∀ a, s4.getMem a = s3.getMem a := fun _ => rfl
  have hpaths4 : ∀ k < gd.pos.uLog,
      NodeAt s4 (w (0x60000 + 32 * (j / 8 / 2 ^ k ^^^ 1))) (f.path.getD k 0) := fun k hk => by
    have hklt : j / 8 / 2 ^ k ^^^ 1 < 1024 :=
      (RvsFOpenP.idx_arith _ (by have := Nat.div_le_self (j / 8) (2 ^ k); omega)).2.2
    have h0 : NodeAt s (BitVec.ofNat 64 0x60000 + BitVec.ofNat 64 (32 * (j / 8 / 2 ^ k ^^^ 1)))
        (f.path.getD k 0) := hpaths k hk
    rw [bv_ofNat_add] at h0
    exact RvsFOpenP.nodeAt_same mem4
      (FtsSignP.node_frame f3 (by omega) (by simp [slotA]; omega)
        (FtsSignP.node_frame f2 (by omega) (by simp; omega) (RvsFOpenP.nodeAt_same mem1 h0)))
  obtain ⟨m, hm⟩ : ∃ m, m + 1 = gd.pos.uLog := ⟨gd.pos.uLog - 1, by omega⟩
  obtain ⟨s5, st5, pc5, r5, f5, hpath5⟩ := RvsFOpenP.runPathLoop hsib hj8 (by omega)
    (fun k => f.path.getD k 0) m 0 s4 (by omega) rfl s3_14 rfl rfl
    (by rw [pow_zero, Nat.div_one]; exact s3_18) rfl hpaths4
  rw [hm] at st5
  obtain ⟨s5r, st5r, pc5r, _, mem5r⟩ := RvsFOpenP.sib_ret hsib pc5 ((r5 .x1 (by decide)).trans rfl)
    (show RvsFOpenP.pcAt 29 &&& ~~~1#64 = RvsFOpenP.pcAt 29 by decide)
  obtain ⟨t, st6, pct, mem6⟩ := RvsFOpenP.runExit hc pc5r
  have hsteps : Steps im s (68 + 12 * gd.pos.uLog) (68 + 12 * gd.pos.uLog) t := by
    have h := ((((((st1.trans st2).trans st3).trans stC2).trans stJ2).trans st5).trans st5r).trans st6
    simpa only [show 10 + 7 + 43 + 5 + 1 + 12 * gd.pos.uLog + 1 + 1 = 68 + 12 * gd.pos.uLog by omega]
      using h
  have hframe : MemEqOutside fWrites s t := by
    intro a ha
    have ha' := ha
    simp only [fWrites, List.forall_mem_cons] at ha'
    rw [mem6, mem5r, f5 a (by simp [mnodeA] at ha' ⊢; omega), mem4,
      f3 a (by simp [slotA] at ha' ⊢; omega),
      f2 a (by simp at ha' ⊢; omega), mem1]
  have hfts : FtsInMem t gd f := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact FtsSignP.node_frame hframe (by decide)
        (by simp [fWrites, slotA, mnodeA]) hguard
    · intro i hi
      by_cases hlt3 : i < 3
      · have liftSlot : ∀ {sl : Nat} {nd : Node}, sl < 4 →
            NodeAt s3 (w (slotA sl)) nd → NodeAt t (w (slotA sl)) nd := fun hsl h =>
          RvsFOpenP.nodeAt_same mem6 (RvsFOpenP.nodeAt_same mem5r
            (FtsSignP.node_frame f5 (by unfold slotA; omega)
              (by simp [slotA, mnodeA]; omega) (RvsFOpenP.nodeAt_same mem4 h)))
        interval_cases i
        · exact liftSlot (by decide) e0_3
        · exact liftSlot (by decide) e1_3
        · exact liftSlot (by decide) e2_3
      · have hge : i - 3 < 43 := by omega
        have heq : f.edges.getD i 0 = es.getD (i - 3) 0 := by
          dsimp only [f, openFts]
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by show 3 ≤ i; omega)]
          rfl
        rw [heq, show 1 + i = 4 + (i - 3) by omega]
        exact FtsSignP.node_frame hframe (by unfold slotA; omega)
          (by simp [fWrites, slotA, mnodeA]; omega) (hedges (i - 3) hge)
    · intro k hk
      exact RvsFOpenP.nodeAt_same mem6 (RvsFOpenP.nodeAt_same mem5r (hpath5 k (Nat.zero_le _) hk))
    · exact (mem6 _).trans ((mem5r _).trans
        ((FtsSignP.getMem_frame (n := 0x1a40) f5 (by decide) (by simp [mnodeA])).trans
          ((mem4 _).trans
            ((FtsSignP.getMem_frame (n := 0x1a40) f3 (by decide) (by simp [slotA])).trans nc2))))
  exact ⟨t, 68 + 12 * gd.pos.uLog, 68 + 12 * gd.pos.uLog, by omega, by omega,
    hsteps, pct, hframe, hfts⟩

end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final
