import ShrincsGolfCandidate.Match.Machine.SignTop
set_option debug.skipKernelTC true
section
namespace ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795 (Node nodeLo0 nodeLo1 nodeHiBit)
open ShrincsGolfCandidate.S2769.Machine.SignVmSafe
open Sr Sr.Packed Sr.UO Sr.UO.Guard.Grid
open Ntt.Pass (w)
open Starts (Parts)
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000
private def twinsFrontVm : List (BitVec 32) := [
  0x00040937#32, 0x000609b7#32, 0x0589bc23#32, 0x0799bc23#32, 0x00200413#32, 0x00641493#32,
  0x012484b3#32, 0x00541a13#32, 0x013a0a33#32, 0x0184ec83#32, 0x0084ea83#32, 0x0284bb03#32,
  0x00300293#32, 0x085b6e63#32, 0x000a8693#32, 0x00eda537#32, 0x00ef25b7#32, 0x00000893#32,
  callNativeWord 0x2ed8#64, 0x08089063#32, 0x018a3303#32, 0xfff30313#32, 0x00131393#32, 0x006383b3#32,
  0x00339393#32, 0x015383b3#32, 0x0003b683#32, 0x0083b703#32, 0x0103e783#32, 0x0107d813#32,
  0x03079793#32, 0x0307d793#32, 0x00da3023#32, 0x00ea3423#32, 0x000a3823#32, 0x006a3c23#32,
  0x00141413#32, 0x00541393#32, 0x013383b3#32, 0x00f3bc23#32, 0x0303bc23#32, 0xf71ff06f#32,
  0x00100293#32, 0x00540e63#32, 0x00147313#32, 0x00031663#32, 0x00140413#32, 0xf59ff06f#32,
  0x00145413#32, 0xfe5ff06f#32, 0x1d80406f#32, 0x27c0406f#32, 0x001c9513#32, 0x01950533#32,
  0x00351513#32, 0x01550533#32, 0x000a8593#32, 0x00a40637#32, 0x00a41293#32, 0x00560633#32,
  0x04a5f663#32, 0x0005b283#32, 0x0085b303#32, 0x01863383#32, 0x01858693#32, 0x02060713#32,
  0x02a6f463#32, 0x0006b783#32, 0x00579a63#32, 0x0086b783#32, 0x00679663#32, 0x01873783#32,
  0xfa7786e3#32, 0x01868693#32, 0x02070713#32, 0xfddff06f#32, 0x01858593#32, 0x02060613#32,
  0xfb9ff06f#32, 0x018a3303#32, 0xfff30313#32, 0x00131e13#32, 0x006e0e33#32, 0x003e1e13#32,
  0x015e0e33#32, 0x010e6783#32, 0x0107d813#32, 0x03079793#32, 0x0307d793#32, 0x000a0513#32]
private def twinsTail : List (BitVec 32) := [
  0x006a3c23#32, 0xee0808e3#32, 0xed5ff06f#32]
def twinsCodeVm : List (BitVec 32) := twinsFrontVm ++ (Guard.pickCode ++ twinsTail)
theorem twins_fits : twinsCodeVm.length ≤ 112 := by decide
namespace RvsTwinsImpl
private abbrev W := BitVec.ofNat 64
private abbrev pcT (k : Nat) : Word := 0x23f4#64 + BitVec.ofNat 64 (4 * k)
private abbrev cutF (i n : Nat) := (twinsFrontVm.drop i).take n
private abbrev cutT (i n : Nat) := (twinsTail.drop i).take n
shrincs_block binit    := symRun { noAlias := true } (cutF 0 5)  (pcT 0)  5
shrincs_block bvisitA  := symRun { noAlias := true } (cutF 5 4)  (pcT 5)  4
shrincs_block bvisitB  := symRun { noAlias := true } (cutF 9 5)  (pcT 9)  5
shrincs_block busort   := symRun { noAlias := true } (cutF 14 4) (pcT 14) 4
shrincs_block butest   := symRun { noAlias := true } (cutF 19 1) (pcT 19) 1
shrincs_block buindex  := symRun { noAlias := true } (cutF 20 6) (pcT 20) 6
shrincs_block buvalue  := symRun { noAlias := true } (cutF 26 6) (pcT 26) 6
shrincs_block buwrite  := symRun { noAlias := true } (cutF 32 4) (pcT 32) 4
shrincs_block bdescend := symRun { noAlias := true } (cutF 36 3) (pcT 36) 3
shrincs_block brefs    := symRun { noAlias := true } (cutF 39 3) (pcT 39) 3
shrincs_block bdone    := symRun { noAlias := true } (cutF 42 2) (pcT 42) 2
shrincs_block bparity  := symRun { noAlias := true } (cutF 44 2) (pcT 44) 2
shrincs_block bright   := symRun { noAlias := true } (cutF 46 2) (pcT 46) 2
shrincs_block bup      := symRun { noAlias := true } (cutF 48 2) (pcT 48) 2
shrincs_block bwin     := symRun { noAlias := true } (cutF 50 1) (pcT 50) 1
shrincs_block bfail    := symRun { noAlias := true } (cutF 51 1) (pcT 51) 1
shrincs_block bgsetup  := symRun { noAlias := true } (cutF 52 8) (pcT 52) 8
shrincs_block bouterT  := symRun { noAlias := true } (cutF 60 1) (pcT 60) 1
shrincs_block bouterB  := symRun { noAlias := true } (cutF 61 5) (pcT 61) 5
shrincs_block binnerT  := symRun { noAlias := true } (cutF 66 1) (pcT 66) 1
shrincs_block bcmp0    := symRun { noAlias := true } (cutF 67 2) (pcT 67) 2
shrincs_block bcmp1    := symRun { noAlias := true } (cutF 69 2) (pcT 69) 2
shrincs_block bcmp2    := symRun { noAlias := true } (cutF 71 2) (pcT 71) 2
shrincs_block binext   := symRun { noAlias := true } (cutF 73 3) (pcT 73) 3
shrincs_block bonext   := symRun { noAlias := true } (cutF 76 3) (pcT 76) 3
shrincs_block bgindex  := symRun { noAlias := true } (cutF 79 6) (pcT 79) 6
shrincs_block bgrefs   := symRun { noAlias := true } (cutF 85 5) (pcT 85) 5
shrincs_block bgfin    := symRun { noAlias := true } (cutT 0 2)  (pcT 109) 2
shrincs_block bgdesc   := symRun { noAlias := true } (cutT 2 1)  (pcT 111) 1
private structure Code (im : Image) : Prop where
  front : CodeAt im 0x23f4 twinsFrontVm
  pick  : CodeAt im (pcT 90) Guard.pickCode
  tail  : CodeAt im (pcT 109) twinsTail
private theorem code_of {im : Image} (hc : CodeAt im 0x23f4 twinsCodeVm) : Code im := by
  obtain ⟨f, r⟩ := Fold91.split_code hc
  obtain ⟨p, t⟩ := Fold91.split_code r
  exact ⟨f, p, t⟩
private theorem Code.subF {im : Image} (hc : Code im) (i n : Nat) (h : i + n ≤ 90) :
    CodeAt im (pcT i) (cutF i n) :=
  CodeAt.sub hc.front i n h
private theorem Code.sortCall {im : Image} (hc : Code im) :
    CallNativeAt im (pcT 18) 0x2ed8#64 :=
  ⟨hc.subF 18 1 (by decide), by decide, by decide, by decide⟩
private theorem Code.subT {im : Image} (hc : Code im) (i n : Nat) (h : i + n ≤ 3) :
    CodeAt im (pcT (109 + i)) (cutT i n) := by
  have hsub := CodeAt.sub hc.tail i n h
  have hpc : pcT 109 + BitVec.ofNat 64 (4 * i) = pcT (109 + i) := by
    apply BitVec.eq_of_toNat_eq
    simp only [pcT, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rwa [hpc] at hsub
private def cell (i : Nat) := 0x60000 + 32 * i
private def midCell (i : Nat) := 0x70000 + 32 * i
private def Index (s : MachineState) (i j : Nat) := s.getMem (W (cell i + 24)) = W (j + 1)
private structure At (s : MachineState) (i : Nat) : Prop where
  id : s.getReg .x8 = W i
  table : s.getReg .x18 = 0x40000
  heap : s.getReg .x19 = 0x60000
private def Slot (s t : MachineState) (i : Nat) : Prop :=
  Eqr s t (cell i) (cell i + 32) ∧ Eqr s t (midCell i) (midCell i + 32)
private def Slab (u : Nat) (s t : MachineState) (i : Nat) : Prop :=
  Eqr s t ((plan u).entry i) ((plan u).entry i + 24 * (plan u).capacity i)
private structure Frame (u i : Nat) (s t : MachineState) : Prop where
  mem  : MemEqOutside twinWrites s t
  desc : Eqr s t 0x40000 0x50000
  aux  : Eqr s t 0xa40000 0xb40000
  heap : ∀ j, j < 1024 → ¬ Sub i j → Slot s t j
  slab : ∀ j, 2 ≤ j → j < 2 ^ (u + 4) → ¬ Sub i j → Slab u s t j
private def Other (u i : Nat) (s t : MachineState) : Prop :=
  ∀ j, 2 ≤ j → j < 2 ^ (u + 4) → i ≠ j → Slab u s t j
private structure Ready (u : Nat) (orig s : MachineState) (i j : Nat) : Prop extends At s i where
  pc   : s.pc = pcT 5
  idx  : Index s i j
  desc : Eqr orig s 0x40000 0x50000
  aux  : Eqr orig s 0xa40000 0xb40000
  slab : ∀ k, 2 ≤ k → k < 2 ^ (u + 4) → Sub i k → Slab u orig s k
private structure Written (s : MachineState) (i j h : Nat) (v m : Node) : Prop where
  node : NodeAt s (W (cell i)) v
  idx  : s.getMem (W (cell i + 24)) = W j
  mid  : h ≤ 2 → NodeAt s (W (midCell i)) m
private def Placed (s : MachineState) : VT → Nat → Nat → Prop
  | .low x n m, h, i => i < 1024 ∧ h = 0 ∧ Written s i n h x m
  | .up x l r m, h, i => i < 1024 ∧ (∃ j, Written s i j h x m) ∧
      Placed s l (h - 1) (2 * i) ∧ Placed s r (h - 1) (2 * i + 1)
private theorem extend_range {rs ss : List (Nat × Nat)} {s t : MachineState}
    (h : MemEqOutside rs s t) (inc : ∀ x ∈ rs, ∃ y ∈ ss, y.1 ≤ x.1 ∧ x.2 ≤ y.2) :
    MemEqOutside ss s t := by
  intro p out
  apply h
  intro x hx
  obtain ⟨y, hy, a, b⟩ := inc x hx
  have := out y hy
  omega
private theorem eqr_trans {s t u : MachineState} {a b : Nat}
    (h1 : Eqr s t a b) (h2 : Eqr t u a b) : Eqr s u a b :=
  fun p lo hi => (h2 p lo hi).trans (h1 p lo hi)
private theorem Slot.trans {s t u : MachineState} {i : Nat}
    (h1 : Slot s t i) (h2 : Slot t u i) : Slot s u i :=
  ⟨eqr_trans h1.1 h2.1, eqr_trans h1.2 h2.2⟩
private theorem Slot.index {s t : MachineState} {i j : Nat}
    (h : Slot s t i) (idx : Index s i j) : Index t i j :=
  (h.1 _ (by omega) (by omega)).trans idx
private theorem Written.move {s t : MachineState} {i j h : Nat} {v m : Node}
    (w : Written s i j h v m) (sl : Slot s t i) : Written t i j h v m := by
  obtain ⟨⟨l, r, hi⟩, ix, md⟩ := w
  have c8 : W (cell i) + 8#64 = W (cell i + 8) := ad8 _ 8
  have c16 : W (cell i) + 16#64 = W (cell i + 16) := ad8 _ 16
  have m8 : W (midCell i) + 8#64 = W (midCell i + 8) := ad8 _ 8
  have m16 : W (midCell i) + 16#64 = W (midCell i + 16) := ad8 _ 16
  refine ⟨⟨(sl.1 _ le_rfl (by omega)).trans l, ?_, ?_⟩,
    (sl.1 _ (by omega) (by omega)).trans ix, fun hh => ?_⟩
  · rw [c8]; rw [c8] at r; exact (sl.1 _ (by omega) (by omega)).trans r
  · rw [c16]; rw [c16] at hi; exact (sl.1 _ (by omega) (by omega)).trans hi
  · obtain ⟨ml, mr, mh⟩ := md hh
    refine ⟨(sl.2 _ le_rfl (by omega)).trans ml, ?_, ?_⟩
    · rw [m8]; rw [m8] at mr; exact (sl.2 _ (by omega) (by omega)).trans mr
    · rw [m16]; rw [m16] at mh; exact (sl.2 _ (by omega) (by omega)).trans mh
private theorem Placed.move {s t : MachineState} {x : VT} {h i : Nat}
    (a : Placed s x h i) (m : ∀ j, j < 1024 → Sub i j → Slot s t j) : Placed t x h i := by
  induction x generalizing h i with
  | low => exact ⟨a.1, a.2.1, a.2.2.move (m i a.1 (Sub.reflZ _))⟩
  | up _ _ _ _ hl hr =>
    obtain ⟨b, ⟨j, w⟩, l, r⟩ := a
    exact ⟨b, ⟨j, w.move (m i b (Sub.reflZ _))⟩,
      hl l fun k hk g => m k hk (g.upZ (e := 0) (by decide)),
      hr r fun k hk g => m k hk (g.upZ (e := 1) (by decide))⟩
private theorem Placed.output {s : MachineState} {x : VT} {h i : Nat}
    (a : Placed s x h i) : VTAt s 0x60000 x i ∧ MidAt s x h i := by
  have base (k : Nat) : (0x60000 : Word) + BitVec.ofNat 64 (32 * k) = W (cell k) := ad8 _ _
  induction x generalizing h i with
  | low v n m =>
    obtain ⟨_, rfl, w⟩ := a
    rw [VTAt, MidAt, base, show (0x60000 : Word) + BitVec.ofNat 64 (32 * i + 24) = W (cell i + 24) by
      unfold cell W; rw [Nat.add_assoc]; exact ad8 _ _]
    exact ⟨⟨w.node, w.idx⟩, w.mid (by decide)⟩
  | up v l r m hl hr =>
    obtain ⟨_, ⟨j, w⟩, pl, pr⟩ := a
    rw [VTAt, MidAt, base]
    exact ⟨⟨w.node, (hl pl).1, (hr pr).1⟩, ⟨w.mid, (hl pl).2, (hr pr).2⟩⟩
private theorem Frame.same {u i : Nat} {s t : MachineState} (m : ∀ p, t.getMem p = s.getMem p) :
    Frame u i s t :=
  ⟨fun p _ => m p, fun _ _ _ => m _, fun _ _ _ => m _,
    fun _ _ _ => ⟨fun _ _ _ => m _, fun _ _ _ => m _⟩, fun _ _ _ _ _ _ _ => m _⟩
private theorem Frame.trans {u i : Nat} {s t v : MachineState}
    (a : Frame u i s t) (b : Frame u i t v) : Frame u i s v :=
  ⟨a.mem.trans b.mem, eqr_trans a.desc b.desc, eqr_trans a.aux b.aux,
    fun j h g => (a.heap j h g).trans (b.heap j h g),
    fun j l h g => eqr_trans (a.slab j l h g) (b.slab j l h g)⟩
private theorem Frame.up {u i e : Nat} {s t : MachineState}
    (a : Frame u (2 * i + e) s t) (he : e < 2) : Frame u i s t :=
  ⟨a.mem, a.desc, a.aux,
    fun j h g => a.heap j h fun x => g (x.upZ he),
    fun j l h g => a.slab j l h fun x => g (x.upZ he)⟩
private theorem plan_room {u i : Nat} (hu : 4 ≤ u) (hv : u ≤ 6) (il : 2 ≤ i) (ih : i < 2 ^ (u + 4)) :
    (plan u).entry i % 8 = 0 ∧ 0x700000 ≤ (plan u).entry i ∧
    (plan u).entry i + 24 * (plan u).capacity i ≤ 0x9e0000 ∧
    (plan u).capacity i ≤ 10260 ∧ (u < i.log2 → (plan u).capacity i ≤ 32) := by
  obtain ⟨hd, hz, eq⟩ := Guard.Grid.index (by omega : 1 ≤ i) ih
  have nz : i.log2 ≠ 0 := by
    have := Nat.lt_log2_self (n := i)
    intro h0; rw [h0] at this; omega
  have r := Guard.Grid.room hu hv hd hz
  have sz := Guard.Grid.sizes hu hv hd
  have al := Guard.Grid.at_level u hz
  rw [eq] at al
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [al.1]; exact r.1
  · rw [al.1]; exact r.2.1
  · rw [al.1, al.2.2.1]; exact r.2.2.2.2.2.2.1 nz
  · rw [al.2.2.1]; exact sz.2.2.1 nz
  · intro h; rw [al.2.2.1]; exact sz.2.2.2.1 h
private theorem Frame.of_row {u i : Nat} {s t : MachineState}
    (hu : 4 ≤ u) (hv : u ≤ 6) (il : 2 ≤ i) (ih : i < 2 ^ (u + 4))
    (m : MemEqOutside [(cell i, cell i + 32), (midCell i, midCell i + 24),
      ((plan u).entry i, (plan u).entry i + 24 * (plan u).capacity i), (0xeda000, 0xf0a000)] s t) :
    Frame u i s t ∧ Other u i s t := by
  have bound := (Guard.Grid.width hu hv).1
  obtain ⟨_, lo, hi, _, _⟩ := plan_room hu hv il ih
  refine ⟨⟨extend_range m ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp only [twinWrites, List.forall_mem_cons, List.exists_mem_cons_iff, List.not_mem_nil,
      false_implies, implies_true, and_true, false_and, exists_false, or_false, cell, midCell]
    omega
  · intro p a b
    apply m
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp [cell, midCell]; omega
  · intro p a b
    apply m
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp [cell, midCell]; omega
  · intro j hj g
    have ne : i ≠ j := fun eq => g (eq ▸ Sub.reflZ _)
    constructor
    · intro p a b
      unfold cell at a b
      apply m
      rw [bv_ofNat_toNat_of_lt (by omega)]
      simp [cell, midCell]; omega
    · intro p a b
      unfold midCell at a b
      apply m
      rw [bv_ofNat_toNat_of_lt (by omega)]
      simp [cell, midCell]; omega
  all_goals
    intro j jl jh g p a b
    obtain ⟨_, jlo, jhi, _, _⟩ := plan_room hu hv jl jh
    have ne : i ≠ j := by first | exact g | rintro rfl; exact g (Sub.reflZ _)
    apply m
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, cell, midCell]
    rcases lt_or_gt_of_ne ne with lt | gt
    · have sep := Route.entry_order (u := u) il lt
      omega
    · have sep := Route.entry_order (u := u) jl gt
      omega
private theorem Frame.addRefs {u i : Nat} {s t v : MachineState}
    (a : Frame u i s t) (other : Other u i s t)
    (hu : 4 ≤ u) (hv : u ≤ 6) (il : 2 ≤ i) (ih : 2 * i + 1 < 2 ^ (u + 4))
    (m : MemEqOutside [(cell (2 * i) + 24, cell (2 * i) + 32), (cell (2 * i + 1) + 24, cell (2 * i + 1) + 32)] t v) :
    Frame u i s v ∧ Other u i s v := by
  have bound := (Guard.Grid.width hu hv).1
  refine ⟨a.trans ⟨extend_range m ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro r hr
    refine ⟨(0x50000, 0x78000), by simp [twinWrites], ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> unfold cell <;> dsimp <;> omega
  · intro p lo hi; apply m; rw [bv_ofNat_toNat_of_lt (by omega)]; simp [cell]; omega
  · intro p lo hi; apply m; rw [bv_ofNat_toNat_of_lt (by omega)]; simp [cell]; omega
  · intro j hj g
    have nl : j ≠ 2 * i := fun eq => g (eq.symm ▸ (Sub.reflZ (2 * i)).upZ (e := 0) (by decide))
    have nr : j ≠ 2 * i + 1 := fun eq => g (eq.symm ▸ (Sub.reflZ (2 * i + 1)).upZ (e := 1) (by decide))
    constructor
    · intro p lo hi
      unfold cell at lo hi
      apply m
      rw [bv_ofNat_toNat_of_lt (by omega)]
      simp [cell]; omega
    · intro p lo hi
      unfold midCell at lo hi
      apply m
      rw [bv_ofNat_toNat_of_lt (by omega)]
      simp [cell]; omega
  all_goals
    intro j jl jh g p lo hi
    try refine Eq.trans ?_ (other j jl jh g p lo hi)
    obtain ⟨_, jlo, jhi, _, _⟩ := plan_room hu hv jl jh
    apply m
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp [cell]; omega
private theorem bv_ult_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (W a).ult (W b) = true ↔ a < b := by
  rw [BitVec.ult_iff_lt, BitVec.lt_def, W, bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb]
private theorem bv_geu_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (!(W a).ult (W b)) = true ↔ b ≤ a := by
  rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, bv_ult_iff ha hb]
  omega
private theorem saved_move_slab {s t : MachineState} {eb : Nat} {tip : Bool} {es : List PEnt}
    (h : Saved s eb tip es) (eq : Eqr s t eb (eb + 24 * es.length)) : Saved t eb tip es := by
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · have len : (es.mapIdx (record tip)).length = es.length := by simp
    rw [len] at hk
    have e := h.1 k (by simpa using hk)
    refine ⟨⟨(eq _ (by omega) (by omega)).trans e.1.1,
      (eq _ (by omega) (by omega)).trans e.1.2.1, e.1.2.2⟩, ?_, e.2.2⟩
    unfold Sr.lw at *
    rw [eq _ (by omega) (by omega)]
    exact e.2.1
  · have len : (es.mapIdx (record tip)).length = es.length := by simp
    rw [len] at hk
    have e := h.2 k (by simpa using hk)
    unfold fld Sr.lw at *
    rw [eq _ (by omega) (by omega)]
    exact e
private theorem bank_move_slab {s t : MachineState} {eb i : Nat} {tip : Bool} {es : List PEnt}
    (h : Bank s eb i tip es) (hi : i < 1024) (hn : es.length ≤ 32)
    (eq : Eqr s t eb (eb + 24 * es.length)) (aux : Eqr s t 0xa40000 0xb40000) :
    Bank t eb i tip es := by
  refine ⟨saved_move_slab h.data (by simpa using eq), fun k hk => ?_⟩
  refine (h.aux k hk).keep hi (by omega) fun q lo hi' => ?_
  have eqq := aux q.toNat lo hi'
  rwa [BitVec.ofNat_toNat] at eqq
private theorem bank_of_mem_eq {s t : MachineState} {eb i : Nat} {tip : Bool} {es : List PEnt}
    (h : Bank s eb i tip es) (m : ∀ a, t.getMem a = s.getMem a) : Bank t eb i tip es := by
  refine ⟨saved_move_slab h.data (fun _ _ _ => m _), fun k hk => ?_⟩
  obtain ⟨b', m'⟩ := h.aux k hk
  exact ⟨(m _).trans b', ⟨(m _).trans m'.1, (m _).trans m'.2.1, (m _).trans m'.2.2⟩⟩
private theorem bv_shl1 (i : Nat) : W i <<< (1 : Nat) = W (2 * i) := by
  rw [← BitVec.twoPow_mul_eq_shiftLeft, W, BitVec.ofNat_mul]; rfl
private theorem bv_shl5 (i : Nat) : W i <<< (5 : Nat) = W (32 * i) := by
  rw [← BitVec.twoPow_mul_eq_shiftLeft, W, BitVec.ofNat_mul]; rfl
private theorem bv_shl6 (i : Nat) : W i <<< (6 : Nat) = W (64 * i) := by
  rw [← BitVec.twoPow_mul_eq_shiftLeft, W, BitVec.ofNat_mul]; rfl
private theorem bv_shl10 (i : Nat) : W i <<< (10 : Nat) = W (1024 * i) := by
  rw [← BitVec.twoPow_mul_eq_shiftLeft, W, BitVec.ofNat_mul]; rfl
private theorem step_init {im : Image} {s : MachineState} (hc : Code im) (pc : s.pc = 0x23f4)
    {x y : Nat} (xl : s.getReg .x24 = W (x + 1)) (xr : s.getReg .x25 = W (y + 1)) :
    ∃ t, SafeSteps im s 5 5 t ∧ t.pc = pcT 5 ∧ At t 2 ∧ Index t 2 x ∧ Index t 3 y ∧
      MemEqOutside [(0x60040, 0x60080)] s t := by
  have run := symRun_safe_sound binit (hc.subF 0 5 (by decide)) s pc (by
    simp only [obligsSafe, binit.res, obligAllSafe])
  refine ⟨_, run, rfl, ⟨rfl, rfl, rfl⟩, xl, xr, ?_⟩
  intro p hp
  have le : p.toNat < 0x60040 ∨ 0x60080 ≤ p.toNat := hp _ (List.mem_cons_self ..)
  have a : p ≠ 0x60058#64 := by rintro rfl; revert le; decide
  have b : p ≠ 0x60078#64 := by rintro rfl; revert le; decide
  simp only [Result.toState, SymState.toState_getMem, binit.res, memEval, Addr.eval, E.eval]
  change (if p = 0x60078#64 then _ else if p = 0x60058#64 then _ else _) = _
  rw [if_neg b, if_neg a]
private theorem step_visitA {im : Image} {s : MachineState} {i : Nat}
    (hc : Code im) (pc : s.pc = pcT 5) (a : At s i) :
    ∃ t, SafeSteps im s 4 4 t ∧ t.pc = pcT 9 ∧ RegsPreserved [.x9, .x20] s t ∧
      (∀ p, t.getMem p = s.getMem p) ∧ t.getReg .x9 = W (stateAddr i) ∧
      t.getReg .x20 = W (cell i) := by
  refine ⟨_, symRun_safe_sound bvisitA (hc.subF 5 4 (by decide)) s pc trivial, rfl,
    SymState.regsPreserved rfl s _, fun _ => rfl, ?_, ?_⟩
  · change (s.getReg .x8 <<< (6 : Nat)) + s.getReg .x18 = W (stateAddr i)
    rw [a.id, a.table, bv_shl6, BitVec.add_comm]; exact ad8 0x40000 (64 * i)
  · change (s.getReg .x8 <<< (5 : Nat)) + s.getReg .x19 = W (cell i)
    rw [a.id, a.heap, bv_shl5, BitVec.add_comm]; exact ad8 0x60000 (32 * i)
private theorem step_visitB {im : Image} {s : MachineState} {i eb n h : Nat}
    (hc : Code im) (pc : s.pc = pcT 9) (hi : i < 1024)
    (row : s.getReg .x9 = W (stateAddr i))
    (cnt : countAt s (stateAddr i) = n)
    (addr : (extractWord32 (s.getMem (W (stateAddr i + 8))) 0).toNat = eb)
    (ht : s.getMem (W (stateAddr i + 40)) = W h) (hh : h < 16) :
    ∃ t, SafeSteps im s 5 5 t ∧ t.pc = (if h ≤ 2 then pcT 52 else pcT 14) ∧
      RegsPreserved [.x5, .x21, .x22, .x25] s t ∧ (∀ p, t.getMem p = s.getMem p) ∧
      t.getReg .x21 = W eb ∧ t.getReg .x22 = W h ∧ t.getReg .x25 = W n := by
  have run := symRun_safe_sound bvisitB (hc.subF 9 5 (by decide)) s pc (by
    simp only [obligsSafe, bvisitB.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval, row, W, stateAddr,
      safeAccessValid, accessValid, rangeValid, safeWordBool, MEMORY_BYTES, VM_LO, VM_HI,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega)
  have hlt : (W h).ult 3#64 = true ↔ h ≤ 2 := by
    change (W h).ult (W 3) = true ↔ h ≤ 2
    rw [bv_ult_iff (by omega) (by decide)]
    omega
  refine ⟨_, run, ?_, SymState.regsPreserved rfl s _, fun _ => rfl, ?_, ?_, ?_⟩
  · simp only [Result.toState_pc, bvisitB.res, E.eval, BinOp.eval, CmpOp.eval, row,
      show W (stateAddr i) + 40#64 = W (stateAddr i + 40) from ad8 _ 40, ht]
    by_cases hle : h ≤ 2
    · rw [if_pos (hlt.mpr hle), if_pos hle]; rfl
    · rw [if_neg (mt hlt.mp hle), if_neg hle]; rfl
  · simp only [Result.toState_getReg, bvisitB.res, RegFile.get, E.eval, BinOp.eval, row,
      show W (stateAddr i) + 8#64 = W (stateAddr i + 8) from ad8 _ 8]
    rw [← addr, W]; apply BitVec.eq_of_toNat_eq; simp [UnOp.eval, LoadKind.fromWord]
  · simp only [Result.toState_getReg, bvisitB.res, RegFile.get, E.eval, BinOp.eval, row,
      show W (stateAddr i) + 40#64 = W (stateAddr i + 40) from ad8 _ 40, ht]
  · simp only [Result.toState_getReg, bvisitB.res, RegFile.get, E.eval, BinOp.eval, row,
      show W (stateAddr i) + 24#64 = W (stateAddr i + 24) from ad8 _ 24]
    rw [← cnt, countAt, W]; apply BitVec.eq_of_toNat_eq; simp [UnOp.eval, LoadKind.fromWord]
private theorem step_visit {im : Image} {s : MachineState} {i eb n h : Nat}
    (hc : Code im) (pc : s.pc = pcT 5) (a : At s i) (hi : i < 1024)
    (cnt : countAt s (stateAddr i) = n)
    (addr : (extractWord32 (s.getMem (W (stateAddr i + 8))) 0).toNat = eb)
    (ht : s.getMem (W (stateAddr i + 40)) = W h) (hh : h < 16) :
    ∃ t, SafeSteps im s 9 9 t ∧ t.pc = (if h ≤ 2 then pcT 52 else pcT 14) ∧
      At t i ∧ t.getReg .x9 = W (stateAddr i) ∧ t.getReg .x20 = W (cell i) ∧
      t.getReg .x21 = W eb ∧ t.getReg .x22 = W h ∧ t.getReg .x25 = W n ∧
      ∀ p, t.getMem p = s.getMem p := by
  obtain ⟨u, r1, p1, g1, m1, r9, r20⟩ := step_visitA hc pc a
  obtain ⟨t, r2, p2, g2, m2, r21, r22, r25⟩ := step_visitB (eb := eb) (n := n) hc p1 hi r9
    (by unfold countAt; rw [m1]; exact cnt) (by rw [m1]; exact addr) (by rw [m1]; exact ht) hh
  exact ⟨t, r1.trans r2, p2,
    ⟨(g2 .x8 (by decide)).trans ((g1 .x8 (by decide)).trans a.id),
     (g2 .x18 (by decide)).trans ((g1 .x18 (by decide)).trans a.table),
     (g2 .x19 (by decide)).trans ((g1 .x19 (by decide)).trans a.heap)⟩,
    (g2 .x9 (by decide)).trans r9, (g2 .x20 (by decide)).trans r20, r21, r22, r25,
    fun p => (m2 p).trans (m1 p)⟩
private theorem step_usort {im : Image} {s : MachineState} {eb : Nat}
    (hc : Code im) (pc : s.pc = pcT 14) (r21 : s.getReg .x21 = W eb) :
    ∃ t, SafeSteps im s 4 4 t ∧ t.pc = pcT 18 ∧
      RegsPreserved [.x10, .x11, .x13, .x17] s t ∧ (∀ p, t.getMem p = s.getMem p) ∧
      t.getReg .x10 = 0xeda000 ∧ t.getReg .x11 = 0xef2000 ∧
      t.getReg .x13 = W eb ∧ t.getReg .x17 = 0 := by
  refine ⟨_, symRun_safe_sound busort (hc.subF 14 4 (by decide)) s pc trivial, rfl,
    SymState.regsPreserved rfl s _, fun _ => rfl, rfl, rfl, ?_, rfl⟩
  simp only [Result.toState_getReg, busort.res, RegFile.get, E.eval, r21]
private theorem step_utest {im : Image} {s : MachineState} (hc : Code im) (pc : s.pc = pcT 19) :
    ∃ t, SafeSteps im s 1 1 t ∧ t.pc = (if s.getReg .x17 = 0 then pcT 20 else pcT 51) ∧
      (∀ r, t.getReg r = s.getReg r) ∧ ∀ p, t.getMem p = s.getMem p := by
  refine ⟨_, symRun_safe_sound butest (hc.subF 19 1 (by decide)) s pc trivial, ?_,
    fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp), fun _ => rfl⟩
  simp [Result.toState_pc, butest.res, E.eval, CmpOp.eval, pcT]
private theorem step_fail {im : Image} {s : MachineState} (hc : Code im) (pc : s.pc = pcT 51) :
    ∃ t, SafeSteps im s 1 1 t ∧ t.pc = 0x673c#64 ∧
      (∀ r, t.getReg r = s.getReg r) ∧ ∀ p, t.getMem p = s.getMem p :=
  ⟨_, symRun_safe_sound bfail (hc.subF 51 1 (by decide)) s pc trivial, rfl,
    fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp), fun _ => rfl⟩
private theorem step_uindex {im : Image} {s : MachineState} {i j eb : Nat}
    (hc : Code im) (pc : s.pc = pcT 20) (hi : i < 1024)
    (p : s.getReg .x20 = W (cell i)) (b : s.getReg .x21 = W eb) (sel : Index s i j) :
    ∃ t, SafeSteps im s 6 6 t ∧ t.pc = pcT 26 ∧ RegsPreserved [.x6, .x7] s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧ t.getReg .x6 = W j ∧ t.getReg .x7 = W (eb + 24 * j) := by
  have run := symRun_safe_sound buindex (hc.subF 20 6 (by decide)) s pc (by
    simp only [obligsSafe, buindex.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval, p, W,
      bv_ofNat_add (cell i) 24]
    exact safeAccessValid_of_valid_lt (ok (by unfold cell; omega) (by unfold cell MEMORY_BYTES; omega))
      (by rw [bv_ofNat_toNat_of_lt (by unfold cell; omega)]; unfold cell VM_LO; omega))
  have read : s.getMem (s.getReg .x20 + 24#64) = W (j + 1) := by
    rw [p, W, bv_ofNat_add (cell i) 24]; exact sel
  refine ⟨_, run, rfl, SymState.regsPreserved rfl s _, fun _ => rfl, ?_, ?_⟩
  · change s.getMem (s.getReg .x20 + 24#64) + 18446744073709551615#64 = _
    rw [read]; exact ofN_dec
  · simp only [Result.toState_getReg, buindex.res, RegFile.get, E.eval, BinOp.eval, read, W, ofN_dec, b]
    change (W j <<< 1 + W (j + 1) + 18446744073709551615#64) <<< 3 + W eb = _
    rw [BitVec.add_assoc (W j <<< 1), ofN_dec, t24, BitVec.add_comm, bv_ofNat_add]
private theorem step_uvalue {im : Image} {s : MachineState} {j eb : Nat}
    (hc : Code im) (pc : s.pc = pcT 26)
    (ptr : s.getReg .x7 = W (eb + 24 * j)) (al : eb % 8 = 0) (bound : eb + 24 * (j + 1) ≤ 0x9e0000)
    {e : PEnt} (rec' : EntAt s eb j e) :
    ∃ t, SafeSteps im s 6 6 t ∧ t.pc = pcT 32 ∧ RegsPreserved [.x13, .x14, .x15, .x16] s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧ t.getReg .x13 = nodeLo0 e.v ∧ t.getReg .x14 = nodeLo1 e.v ∧
      t.getReg .x15 = W e.li ∧ t.getReg .x16 = W e.ri := by
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  have run := symRun_safe_sound buvalue (hc.subF 26 6 (by decide)) s pc (by
    simp only [obligsSafe, buvalue.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval, ptr, W,
      safeAccessValid, accessValid, rangeValid, safeWordBool, VM_LO, VM_HI,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega)
  obtain ⟨⟨lo, hi, _⟩, bits, bl, br⟩ := rec'
  unfold Sr.lw at bits
  refine ⟨_, run, rfl, SymState.regsPreserved rfl s _, fun _ => rfl, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [Result.toState_getReg, buvalue.res, RegFile.get, E.eval, BinOp.eval, ptr, W,
      bv_ofNat_add (eb + 24 * j) 8, bv_ofNat_add (eb + 24 * j) 16]
  · exact lo
  · exact hi
  all_goals
    apply BitVec.eq_of_toNat_eq
    simp [UnOp.eval, LoadKind.fromWord, extractWord32, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    omega
private theorem step_uwrite {im : Image} {s : MachineState} {i j h : Nat}
    (hc : Code im) (pc : s.pc = pcT 32) (hi : i < 1024)
    (p : s.getReg .x20 = W (cell i)) (ix : s.getReg .x6 = W j) {v m : Node}
    (l : s.getReg .x13 = nodeLo0 v) (r : s.getReg .x14 = nodeLo1 v) (z : nodeHiBit v = 0)
    (hh : 3 ≤ h) :
    ∃ t, SafeSteps im s 4 4 t ∧ t.pc = pcT 36 ∧ (∀ r, t.getReg r = s.getReg r) ∧
      MemEqOutside [(cell i, cell i + 32)] s t ∧ Written t i j h v m := by
  have run := symRun_safe_sound buwrite (hc.subF 32 4 (by decide)) s pc (by
    simp only [obligsSafe, buwrite.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval, p, W, cell,
      safeAccessValid, accessValid, rangeValid, safeWordBool, MEMORY_BYTES, VM_LO, VM_HI,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega)
  let t := buwrite.res.toState s
  have mem (q : Word) : t.getMem q =
      if q = W (cell i + 24) then W j else if q = W (cell i + 16) then 0
      else if q = W (cell i + 8) then nodeLo1 v else if q = W (cell i) then nodeLo0 v
      else s.getMem q := by
    simp only [t, Result.toState, SymState.toState_getMem, buwrite.res, memEval, Addr.eval, E.eval,
      p, ix, l, r, W, BitVec.add_zero, bv_ofNat_add (cell i) 8, bv_ofNat_add (cell i) 16, bv_ofNat_add (cell i) 24]
    rfl
  have ne (x y : Nat) (hxy : x ≠ y) (hx : x ≤ 24) (hy : y ≤ 24) :
      W (cell i + x) ≠ W (cell i + y) := by
    intro eq
    rw [← BitVec.toNat_inj, W, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at eq
    unfold cell at eq; omega
  refine ⟨t, run, rfl, fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp), ?_,
    ⟨⟨?_, ?_, ?_⟩, by rw [mem, if_pos rfl], fun hle => by omega⟩⟩
  · intro q hq
    have hq' : q.toNat < cell i ∨ cell i + 32 ≤ q.toNat := hq _ (List.mem_cons_self ..)
    have miss (x : Nat) (hx : x ≤ 24) : q ≠ W (cell i + x) := by
      intro eq; rw [eq, W, bv_ofNat_toNat_of_lt (by unfold cell; omega)] at hq'; omega
    rw [mem, if_neg (miss 24 (by decide)), if_neg (miss 16 (by decide)), if_neg (miss 8 (by decide)),
      if_neg (show q ≠ W (cell i) from miss 0 (by decide))]
  · have ne0 (x : Nat) (hx : x ≠ 0) (hy : x ≤ 24) : W (cell i) ≠ W (cell i + x) :=
      ne 0 x (Ne.symm hx) (by decide) hy
    rw [mem, if_neg (ne0 24 (by decide) (by decide)), if_neg (ne0 16 (by decide) (by decide)),
      if_neg (ne0 8 (by decide) (by decide)), if_pos rfl]
  · rw [show W (cell i) + 8#64 = W (cell i + 8) from ad8 _ _, mem,
      if_neg (ne 8 24 (by decide) (by decide) (by decide)),
      if_neg (ne 8 16 (by decide) (by decide) (by decide)), if_pos rfl]
  · rw [show W (cell i) + 16#64 = W (cell i + 16) from ad8 _ _, mem,
      if_neg (ne 16 24 (by decide) (by decide) (by decide)), if_pos rfl, z]; rfl
private theorem step_descend {im : Image} {s : MachineState} {i l r : Nat}
    (hc : Code im) (pc : s.pc = pcT 36) (a : At s i) (hi : i < 512)
    (x : s.getReg .x15 = W (l + 1)) (y : s.getReg .x16 = W (r + 1)) :
    ∃ t, SafeSteps im s 6 6 t ∧ t.pc = pcT 5 ∧ At t (2 * i) ∧
      MemEqOutside [(cell (2 * i) + 24, cell (2 * i) + 32), (cell (2 * i + 1) + 24, cell (2 * i + 1) + 32)] s t ∧
      Index t (2 * i) l ∧ Index t (2 * i + 1) r := by
  have pre := symRun_safe_sound bdescend (hc.subF 36 3 (by decide)) s pc trivial
  let u := bdescend.res.toState s
  have addr : u.getReg .x7 = W (cell (2 * i)) := by
    change (s.getReg .x8 <<< (1 : Nat)) <<< (5 : Nat) + s.getReg .x19 = _
    rw [a.id, a.heap, bv_shl1, bv_shl5, BitVec.add_comm]; exact ad8 0x60000 (32 * (2 * i))
  have run := symRun_safe_sound brefs (hc.subF 39 3 (by decide)) u rfl (by
    simp only [obligsSafe, brefs.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval, addr, W, cell,
      safeAccessValid, accessValid, rangeValid, safeWordBool, MEMORY_BYTES, VM_LO, VM_HI,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega)
  let t := brefs.res.toState u
  have mem (q : Word) : t.getMem q =
      if q = W (cell (2 * i + 1) + 24) then W (r + 1)
      else if q = W (cell (2 * i) + 24) then W (l + 1) else s.getMem q := by
    have eq : cell (2 * i + 1) + 24 = cell (2 * i) + 56 := by unfold cell; omega
    simp only [t, Result.toState, SymState.toState_getMem, brefs.res, memEval, Addr.eval, E.eval,
      addr, W, bv_ofNat_add (cell (2 * i)) 24, bv_ofNat_add (cell (2 * i)) 56, eq]
    unfold W at x y
    rw [← x, ← y]; rfl
  refine ⟨t, pre.trans run, rfl, ⟨?_, a.table, a.heap⟩, ?_, ?_, ?_⟩
  · change s.getReg .x8 <<< (1 : Nat) = _
    rw [a.id, bv_shl1]
  · intro p hp
    have miss (k : Nat) (hk : k = 2 * i ∨ k = 2 * i + 1) : p ≠ W (cell k + 24) := by
      have far : p.toNat < cell k + 24 ∨ cell k + 32 ≤ p.toNat :=
        hp (cell k + 24, cell k + 32) (by rcases hk with rfl | rfl <;> simp)
      rintro rfl
      rw [W, bv_ofNat_toNat_of_lt (by unfold cell; omega)] at far; omega
    rw [mem, if_neg (miss _ (Or.inr rfl)), if_neg (miss _ (Or.inl rfl))]
  · rw [Index, mem, if_neg, if_pos rfl]
    intro eq; simp only [W, ← BitVec.toNat_inj, BitVec.toNat_ofNat, cell] at eq; omega
  · rw [Index, mem, if_pos rfl]
private theorem step_back {im : Image} {s : MachineState} {i b : Nat}
    (hc : Code im) (pc : s.pc = pcT 42) (hb : b < 2)
    (lo : 1 ≤ i) (hi : i < 512) (a : At s (2 * i + b)) :
    ∃ t, SafeSteps im s 6 6 t ∧ t.pc = (if b = 0 then pcT 5 else pcT 42) ∧
      At t (if b = 0 then 2 * i + 1 else i) ∧ ∀ p, t.getMem p = s.getMem p := by
  have p := symRun_safe_sound bdone (hc.subF 42 2 (by decide)) s pc trivial
  let u := bdone.res.toState s
  have ne : W (2 * i + b) ≠ 1#64 := by
    intro eq; rw [← BitVec.toNat_inj, W, BitVec.toNat_ofNat] at eq; change _ = 1 at eq; omega
  have pu : u.pc = pcT 44 := by
    simp [u, Result.toState_pc, bdone.res, E.eval, CmpOp.eval, a.id, ne, pcT]
  have q := symRun_safe_sound bparity (hc.subF 44 2 (by decide)) u pu trivial
  let v := bparity.res.toState u
  have low : u.getReg .x8 &&& 1#64 = W b := by
    change s.getReg .x8 &&& 1#64 = W b
    rw [a.id, show 1#64 = BitVec.ofNat 64 (2 ^ 1 - 1) by rfl]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, W, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by decide),
      Nat.and_two_pow_sub_one_eq_mod, bv_ofNat_toNat_of_lt (by omega)]
    omega
  have pv : v.pc = if b = 0 then pcT 46 else pcT 48 := by
    simp only [v, Result.toState_pc, bparity.res, E.eval, CmpOp.eval, BinOp.eval, low, pcT]
    interval_cases b <;> decide
  interval_cases b
  · refine ⟨_, (p.trans q).trans (symRun_safe_sound bright (hc.subF 46 2 (by decide)) v pv trivial),
      rfl, ⟨?_, a.table, a.heap⟩, fun _ => rfl⟩
    change s.getReg .x8 + 1#64 = W (2 * i + 1)
    rw [a.id]; exact ad8 _ _
  · refine ⟨_, (p.trans q).trans (symRun_safe_sound bup (hc.subF 48 2 (by decide)) v pv trivial),
      rfl, ⟨?_, a.table, a.heap⟩, fun _ => rfl⟩
    change s.getReg .x8 >>> 1 = W i
    rw [a.id]
    apply BitVec.eq_of_toNat_eq
    simp [W, Nat.shiftRight_eq_div_pow]; omega
private theorem step_win {im : Image} {s : MachineState} (hc : Code im) (pc : s.pc = pcT 42)
    (a : At s 1) :
    ∃ t, SafeSteps im s 3 3 t ∧ t.pc = 0x6694#64 ∧ ∀ p, t.getMem p = s.getMem p := by
  have p := symRun_safe_sound bdone (hc.subF 42 2 (by decide)) s pc trivial
  have pu : (bdone.res.toState s).pc = pcT 50 := by
    simp only [Result.toState_pc, bdone.res, E.eval, CmpOp.eval, a.id, pcT]; decide
  exact ⟨_, p.trans (symRun_safe_sound bwin (hc.subF 50 1 (by decide)) _ pu trivial), rfl, fun _ => rfl⟩
private theorem step_gsetup {im : Image} {s : MachineState} {i eb n : Nat}
    (hc : Code im) (pc : s.pc = pcT 52)
    (r8 : s.getReg .x8 = W i) (r21 : s.getReg .x21 = W eb) (r25 : s.getReg .x25 = W n) :
    ∃ t, SafeSteps im s 8 8 t ∧ t.pc = pcT 60 ∧
      RegsPreserved [.x5, .x10, .x11, .x12] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x10 = W (eb + 24 * n) ∧ t.getReg .x11 = W (eb + 24 * 0) ∧
      t.getReg .x12 = W (Guard.slot i 0) := by
  refine ⟨_, symRun_safe_sound bgsetup (hc.subF 52 8 (by decide)) s pc trivial, rfl,
    SymState.regsPreserved rfl s _, fun _ => rfl, ?_, ?_, ?_⟩
  · simp only [Result.toState_getReg, bgsetup.res, RegFile.get, E.eval, BinOp.eval, r25, r21, W]
    change (W n <<< 1 + W n) <<< 3 + W eb = _
    rw [t24, BitVec.add_comm, bv_ofNat_add]
  · simp only [Result.toState_getReg, bgsetup.res, RegFile.get, E.eval, r21, Nat.mul_zero, Nat.add_zero]
  · simp only [Result.toState_getReg, bgsetup.res, RegFile.get, E.eval, BinOp.eval, r8]
    rw [show (10#64 : Word).toNat % 64 = 10 from rfl, bv_shl10, BitVec.add_comm,
      show Guard.slot i 0 = 0xa40000 + 1024 * i by unfold Guard.slot; omega]
    exact ad8 0xa40000 (1024 * i)
private theorem step_outerT {im : Image} {s : MachineState} {a b : Nat}
    (hc : Code im) (pc : s.pc = pcT 60) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (r11 : s.getReg .x11 = W a) (r10 : s.getReg .x10 = W b) :
    ∃ t, SafeSteps im s 1 1 t ∧ t.pc = (if b ≤ a then pcT 79 else pcT 61) ∧
      (∀ r, t.getReg r = s.getReg r) ∧ ∀ m, t.getMem m = s.getMem m := by
  refine ⟨_, symRun_safe_sound bouterT (hc.subF 60 1 (by decide)) s pc trivial, ?_,
    fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp), fun _ => rfl⟩
  simp only [Result.toState_pc, bouterT.res, E.eval, CmpOp.eval, r10, r11, pcT]
  by_cases hle : b ≤ a
  · rw [if_pos ((bv_geu_iff ha hb).mpr hle), if_pos hle]; rfl
  · rw [if_neg (mt (bv_geu_iff ha hb).mp hle), if_neg hle]; rfl
private theorem step_outerB {im : Image} {s : MachineState} {eb i p : Nat}
    (hc : Code im) (pc : s.pc = pcT 61) (hi : i < 1024) (hp : p < 32)
    (al : eb % 8 = 0) (ebHi : eb + 24 * (p + 1) ≤ 0x9e0000)
    (r11 : s.getReg .x11 = W (eb + 24 * p)) (r12 : s.getReg .x12 = W (Guard.slot i p)) :
    ∃ t, SafeSteps im s 5 5 t ∧ t.pc = pcT 66 ∧
      RegsPreserved [.x5, .x6, .x7, .x13, .x14] s t ∧ (∀ m, t.getMem m = s.getMem m) ∧
      t.getReg .x5 = s.getMem (W (eb + 24 * p)) ∧
      t.getReg .x6 = s.getMem (W (eb + 24 * p + 8)) ∧
      t.getReg .x7 = s.getMem (W (Guard.slot i p + 24)) ∧
      t.getReg .x13 = W (eb + 24 * (p + 1)) ∧ t.getReg .x14 = W (Guard.slot i (p + 1)) := by
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  have slR := Guard.slot_room hi hp
  have slLo : Guard.slot i p + 32 ≤ VM_LO := by unfold Guard.slot VM_LO; omega
  refine ⟨_, symRun_safe_sound bouterB (hc.subF 61 5 (by decide)) s pc (by
    simp only [obligsSafe, bouterB.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval, r11, r12, W,
      BitVec.add_zero, safeAccessValid, accessValid, rangeValid, safeWordBool, VM_LO, VM_HI,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega), rfl, SymState.regsPreserved rfl s _, fun _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Result.toState_getReg, bouterB.res, RegFile.get, E.eval, r11]
  · simp only [Result.toState_getReg, bouterB.res, RegFile.get, E.eval, BinOp.eval, r11,
      show W (eb + 24 * p) + 8#64 = W (eb + 24 * p + 8) from ad8 _ 8]
  · simp only [Result.toState_getReg, bouterB.res, RegFile.get, E.eval, BinOp.eval, r12,
      show W (Guard.slot i p) + 24#64 = W (Guard.slot i p + 24) from ad8 _ 24]
  · change s.getReg .x11 + 24#64 = _
    rw [r11, W, bv_ofNat_add]; congr 1
  · change s.getReg .x12 + 32#64 = _
    rw [r12, W, bv_ofNat_add]; exact congrArg W (by unfold Guard.slot; omega)
private theorem step_innerT {im : Image} {s : MachineState} {a b : Nat}
    (hc : Code im) (pc : s.pc = pcT 66) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (r13 : s.getReg .x13 = W a) (r10 : s.getReg .x10 = W b) :
    ∃ t, SafeSteps im s 1 1 t ∧ t.pc = (if b ≤ a then pcT 76 else pcT 67) ∧
      (∀ r, t.getReg r = s.getReg r) ∧ ∀ m, t.getMem m = s.getMem m := by
  refine ⟨_, symRun_safe_sound binnerT (hc.subF 66 1 (by decide)) s pc trivial, ?_,
    fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp), fun _ => rfl⟩
  simp only [Result.toState_pc, binnerT.res, E.eval, CmpOp.eval, r10, r13, pcT]
  by_cases hle : b ≤ a
  · rw [if_pos ((bv_geu_iff ha hb).mpr hle), if_pos hle]; rfl
  · rw [if_neg (mt (bv_geu_iff ha hb).mp hle), if_neg hle]; rfl
private theorem step_cmp0 {im : Image} {s : MachineState} {addr : Nat} {v5 : Word}
    (hc : Code im) (pc : s.pc = pcT 67) (al : addr % 8 = 0) (hi : addr + 8 ≤ VM_LO)
    (r13 : s.getReg .x13 = W addr) (r5 : s.getReg .x5 = v5) :
    ∃ t, SafeSteps im s 2 2 t ∧ t.pc = (if s.getMem (W addr) = v5 then pcT 69 else pcT 73) ∧
      RegsPreserved [.x15] s t ∧ ∀ m, t.getMem m = s.getMem m := by
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  refine ⟨_, symRun_safe_sound bcmp0 (hc.subF 67 2 (by decide)) s pc (by
    simp only [obligsSafe, bcmp0.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval, r13, W,
      BitVec.add_zero, safeAccessValid, accessValid, rangeValid, safeWordBool, VM_LO, VM_HI,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, BitVec.toNat_ofNat]
    unfold VM_LO at hi; omega), ?_, SymState.regsPreserved rfl s _, fun _ => rfl⟩
  simp only [Result.toState_pc, bcmp0.res, E.eval, CmpOp.eval, r13, r5, pcT]
  by_cases h : s.getMem (W addr) = v5
  · rw [if_neg (by rw [bne_iff_ne]; exact not_not.mpr h), if_pos h]; rfl
  · rw [if_pos (by rw [bne_iff_ne]; exact h), if_neg h]; rfl
private theorem step_cmp1 {im : Image} {s : MachineState} {addr : Nat} {v6 : Word}
    (hc : Code im) (pc : s.pc = pcT 69) (al : addr % 8 = 0) (hi : addr + 16 ≤ VM_LO)
    (r13 : s.getReg .x13 = W addr) (r6 : s.getReg .x6 = v6) :
    ∃ t, SafeSteps im s 2 2 t ∧ t.pc = (if s.getMem (W (addr + 8)) = v6 then pcT 71 else pcT 73) ∧
      RegsPreserved [.x15] s t ∧ ∀ m, t.getMem m = s.getMem m := by
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  refine ⟨_, symRun_safe_sound bcmp1 (hc.subF 69 2 (by decide)) s pc (by
    simp only [obligsSafe, bcmp1.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval, r13, W,
      safeAccessValid, accessValid, rangeValid, safeWordBool, VM_LO, VM_HI,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
    unfold VM_LO at hi; omega), ?_, SymState.regsPreserved rfl s _, fun _ => rfl⟩
  simp only [Result.toState_pc, bcmp1.res, E.eval, BinOp.eval, CmpOp.eval, r13, r6,
    show W addr + 8#64 = W (addr + 8) from ad8 _ 8, pcT]
  by_cases h : s.getMem (W (addr + 8)) = v6
  · rw [if_neg (by rw [bne_iff_ne]; exact not_not.mpr h), if_pos h]; rfl
  · rw [if_pos (by rw [bne_iff_ne]; exact h), if_neg h]; rfl
private theorem step_cmp2 {im : Image} {s : MachineState} {addr : Nat} {v7 : Word}
    (hc : Code im) (pc : s.pc = pcT 71) (al : addr % 8 = 0) (hi : addr + 32 ≤ VM_LO)
    (r14 : s.getReg .x14 = W addr) (r7 : s.getReg .x7 = v7) :
    ∃ t, SafeSteps im s 2 2 t ∧ t.pc = (if s.getMem (W (addr + 24)) = v7 then pcT 51 else pcT 73) ∧
      RegsPreserved [.x15] s t ∧ ∀ m, t.getMem m = s.getMem m := by
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  refine ⟨_, symRun_safe_sound bcmp2 (hc.subF 71 2 (by decide)) s pc (by
    simp only [obligsSafe, bcmp2.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval, r14, W,
      safeAccessValid, accessValid, rangeValid, safeWordBool, VM_LO, VM_HI,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
    unfold VM_LO at hi; omega), ?_, SymState.regsPreserved rfl s _, fun _ => rfl⟩
  simp only [Result.toState_pc, bcmp2.res, E.eval, BinOp.eval, CmpOp.eval, r14, r7,
    show W addr + 24#64 = W (addr + 24) from ad8 _ 24, pcT]
  by_cases h : s.getMem (W (addr + 24)) = v7
  · rw [if_pos (by rw [beq_iff_eq]; exact h), if_pos h]; rfl
  · rw [if_neg (by rw [beq_iff_eq]; exact h), if_neg h]; rfl
private theorem step_inext {im : Image} {s : MachineState} {eb i q : Nat}
    (hc : Code im) (pc : s.pc = pcT 73)
    (r13 : s.getReg .x13 = W (eb + 24 * q)) (r14 : s.getReg .x14 = W (Guard.slot i q)) :
    ∃ t, SafeSteps im s 3 3 t ∧ t.pc = pcT 66 ∧ RegsPreserved [.x13, .x14] s t ∧
      (∀ m, t.getMem m = s.getMem m) ∧
      t.getReg .x13 = W (eb + 24 * (q + 1)) ∧ t.getReg .x14 = W (Guard.slot i (q + 1)) := by
  refine ⟨_, symRun_safe_sound binext (hc.subF 73 3 (by decide)) s pc trivial, rfl,
    SymState.regsPreserved rfl s _, fun _ => rfl, ?_, ?_⟩
  · change s.getReg .x13 + 24#64 = _; rw [r13, W, bv_ofNat_add]; congr 1
  · change s.getReg .x14 + 32#64 = _; rw [r14, W, bv_ofNat_add]; exact congrArg W (by unfold Guard.slot; omega)
private theorem step_onext {im : Image} {s : MachineState} {eb i p : Nat}
    (hc : Code im) (pc : s.pc = pcT 76)
    (r11 : s.getReg .x11 = W (eb + 24 * p)) (r12 : s.getReg .x12 = W (Guard.slot i p)) :
    ∃ t, SafeSteps im s 3 3 t ∧ t.pc = pcT 60 ∧ RegsPreserved [.x11, .x12] s t ∧
      (∀ m, t.getMem m = s.getMem m) ∧
      t.getReg .x11 = W (eb + 24 * (p + 1)) ∧ t.getReg .x12 = W (Guard.slot i (p + 1)) := by
  refine ⟨_, symRun_safe_sound bonext (hc.subF 76 3 (by decide)) s pc trivial, rfl,
    SymState.regsPreserved rfl s _, fun _ => rfl, ?_, ?_⟩
  · change s.getReg .x11 + 24#64 = _; rw [r11, W, bv_ofNat_add]; congr 1
  · change s.getReg .x12 + 32#64 = _; rw [r12, W, bv_ofNat_add]; exact congrArg W (by unfold Guard.slot; omega)
private theorem step_gindex {im : Image} {s : MachineState} {i j eb : Nat}
    (hc : Code im) (pc : s.pc = pcT 79) (hi : i < 1024)
    (p20 : s.getReg .x20 = W (cell i)) (p21 : s.getReg .x21 = W eb) (idx : Index s i j) :
    ∃ t, SafeSteps im s 6 6 t ∧ t.pc = pcT 85 ∧ RegsPreserved [.x6, .x28] s t ∧
      (∀ m, t.getMem m = s.getMem m) ∧ t.getReg .x6 = W j ∧ t.getReg .x28 = W (eb + 24 * j) := by
  have run := symRun_safe_sound bgindex (hc.subF 79 6 (by decide)) s pc (by
    simp only [obligsSafe, bgindex.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval, p20, W,
      bv_ofNat_add (cell i) 24]
    exact safeAccessValid_of_valid_lt (ok (by unfold cell; omega) (by unfold cell MEMORY_BYTES; omega))
      (by rw [bv_ofNat_toNat_of_lt (by unfold cell; omega)]; unfold cell VM_LO; omega))
  have read : s.getMem (s.getReg .x20 + 24#64) = W (j + 1) := by
    rw [p20, W, bv_ofNat_add (cell i) 24]; exact idx
  refine ⟨_, run, rfl, SymState.regsPreserved rfl s _, fun _ => rfl, ?_, ?_⟩
  · change s.getMem (s.getReg .x20 + 24#64) + 18446744073709551615#64 = _
    rw [read]; exact ofN_dec
  · simp only [Result.toState_getReg, bgindex.res, RegFile.get, E.eval, BinOp.eval, read, W, ofN_dec, p21]
    change (W j <<< 1 + W (j + 1) + 18446744073709551615#64) <<< 3 + W eb = _
    rw [BitVec.add_assoc (W j <<< 1), ofN_dec, t24, BitVec.add_comm, bv_ofNat_add]
private theorem step_grefs {im : Image} {s : MachineState} {i j eb : Nat} {e : PEnt}
    (hc : Code im) (pc : s.pc = pcT 85) (al : eb % 8 = 0) (bound : eb + 24 * (j + 1) ≤ 0x9e0000)
    (p20 : s.getReg .x20 = W (cell i)) (p28 : s.getReg .x28 = W (eb + 24 * j))
    (rec' : EntAt s eb j e) :
    ∃ t, SafeSteps im s 5 5 t ∧ t.pc = pcT 90 ∧ RegsPreserved [.x10, .x15, .x16] s t ∧
      (∀ m, t.getMem m = s.getMem m) ∧ t.getReg .x10 = W (cell i) ∧
      t.getReg .x15 = W e.li ∧ t.getReg .x16 = W e.ri := by
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  have run := symRun_safe_sound bgrefs (hc.subF 85 5 (by decide)) s pc (by
    simp only [obligsSafe, bgrefs.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval, p28, W,
      safeAccessValid, accessValid, rangeValid, safeWordBool, VM_LO, VM_HI,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega)
  obtain ⟨_, bits, bl, br⟩ := rec'
  unfold Sr.lw at bits
  refine ⟨_, run, rfl, SymState.regsPreserved rfl s _, fun _ => rfl, ?_, ?_, ?_⟩
  · simp only [Result.toState_getReg, bgrefs.res, RegFile.get, E.eval, p20]
  all_goals
    simp only [Result.toState_getReg, bgrefs.res, RegFile.get, E.eval, BinOp.eval, p28, W,
      bv_ofNat_add (eb + 24 * j) 16]
    apply BitVec.eq_of_toNat_eq
    simp [UnOp.eval, LoadKind.fromWord, extractWord32, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    omega
private theorem pick_run_safe {im : Image} {pc : Word} (hc : CodeAt im pc Guard.pickCode)
    {s : MachineState} (hp : s.pc = pc) {eb i j : Nat} {e : PEnt}
    (src : Guard.Entry s eb i j e) (hi : i < 1024) (hj : j < 32)
    (ha : eb % 8 = 0) (hz : eb + 24 * j + 24 ≤ 0x9e0000)
    (idx : s.getReg .x8 = BitVec.ofNat 64 i) (num : s.getReg .x6 = BitVec.ofNat 64 j)
    (ptr : s.getReg .x28 = BitVec.ofNat 64 (eb + 24 * j))
    (dst : s.getReg .x10 = BitVec.ofNat 64 (0x60000 + 32 * i)) :
    ∃ t, SafeSteps im s 19 19 t ∧ t.pc = pc + 76 ∧
      NodeAt t (BitVec.ofNat 64 (0x60000 + 32 * i)) e.v ∧
      NodeAt t (BitVec.ofNat 64 (0x70000 + 32 * i)) e.mid ∧
      RegsPreserved [.x5, .x7, .x12, .x13, .x29, .x30, .x31] s t ∧
      MemEqOutside [(0x60000 + 32 * i, 0x60000 + 32 * i + 24), (0x70000 + 32 * i, 0x70000 + 32 * i + 24)] s t := by
  have off : (s.getReg .x8 <<< (10 : Nat)) + 10747904#64 + (s.getReg .x6 <<< (5 : Nat)) =
      BitVec.ofNat 64 (Guard.slot i j) := by
    rw [idx, num, ← BitVec.twoPow_mul_eq_shiftLeft, ← BitVec.twoPow_mul_eq_shiftLeft,
      Guard.slot, BitVec.ofNat_add, BitVec.ofNat_add 0xa40000 (1024 * i),
      BitVec.ofNat_mul 1024 i, BitVec.ofNat_mul 32 j, BitVec.add_comm (BitVec.ofNat 64 0xa40000)]
    rfl
  have okS (x off : Nat) (al : x % 8 = 0) (ao : off % 8 = 0)
      (room : x + off + 8 ≤ VM_LO) :
      safeAccessValid (BitVec.ofNat 64 x + BitVec.ofNat 64 off) 8 = true := by
    unfold VM_LO at room
    rw [bv_ofNat_add]
    exact safeAccessValid_of_nat _ 8
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
      (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold VM_LO; omega))
  have step := symRun_safe_reloc Guard.pickBlock (by decide) hc s hp (by
    simp only [obligsSafe, Guard.pickBlock.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval, BinOp.eval]
    simp only [show (10#64).toNat % 64 = 10 from rfl, show (5#64).toNat % 64 = 5 from rfl, off, dst, ptr]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      apply okS
      all_goals try simp only [Guard.slot, VM_LO]
      all_goals omega)
  let t := Guard.pickBlock.res.st.toState s (Guard.pickBlock.res.pc.eval s + (pc - 4096#64))
  have mem (q : Word) : t.getMem (s.getReg .x10 + q) =
      if q = 16#64 then s.getMem (BitVec.ofNat 64 (Guard.slot i j) + 24#64)
      else if q = 8#64 then s.getMem (s.getReg .x28 + 8#64)
      else if q = 0#64 then s.getMem (s.getReg .x28)
      else if q = 65552#64 then s.getMem (BitVec.ofNat 64 (Guard.slot i j) + 16#64)
      else if q = 65544#64 then s.getMem (BitVec.ofNat 64 (Guard.slot i j) + 8#64)
      else if q = 65536#64 then s.getMem (BitVec.ofNat 64 (Guard.slot i j))
      else s.getMem (s.getReg .x10 + q) := by
    simp only [t, SymState.toState_getMem, Guard.pickBlock.res, memEval, Addr.eval, E.eval, BinOp.eval,
      BitVec.add_right_inj]
    rw [show (10#64).toNat % 64 = 10 from rfl, show (5#64).toNat % 64 = 5 from rfl, off]
  refine ⟨t, step, bv_reloc_pc0 pc 76, ?_, ?_, SymState.regsPreserved rfl s _, ?_⟩
  · rw [← dst]
    refine ⟨?_, ?_, ?_⟩
    · simpa [ptr, src.low] using mem 0
    · simpa [ptr, bv_ofNat_add (eb + 24 * j) 8, src.high] using mem 8
    · simpa [bv_ofNat_add (Guard.slot i j) 24, src.bit] using mem 16
  · apply Guard.picked src
    have d : BitVec.ofNat 64 (0x70000 + 32 * i) = s.getReg .x10 + 65536#64 := by
      rw [dst, bv_ofNat_add (0x60000 + 32 * i) 65536, show 0x60000 + 32 * i + 65536 = 0x70000 + 32 * i by omega]
    intro x hx
    rw [d, BitVec.add_assoc, mem]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> simp
  · intro p h
    have h1 := h _ (List.mem_cons_self ..)
    have h2 := h _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    dsimp only at h1 h2
    have ne (q : Word) (hq : q.toNat < 24 ∨ 65536 ≤ q.toNat ∧ q.toNat < 65560) :
        p ≠ s.getReg .x10 + q := by
      rintro rfl
      rw [dst, BitVec.toNat_add, BitVec.toNat_ofNat] at h1 h2
      omega
    rw [SymState.toState_getMem, memEval_eq_of_ne]
    intro kv hk
    simp only [Guard.pickBlock.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Addr.eval, E.eval] <;> exact ne _ (by decide)
private theorem step_gfin {im : Image} {s : MachineState} {i j ri : Nat}
    (hc : Code im) (pc : s.pc = pcT 109) (hi : i < 1024) (hri : ri < 2 ^ 16)
    (p20 : s.getReg .x20 = W (cell i)) (p6 : s.getReg .x6 = W j) (p16 : s.getReg .x16 = W ri) :
    ∃ t k, k ≤ 3 ∧ SafeSteps im s k k t ∧ t.pc = (if ri = 0 then pcT 42 else pcT 36) ∧
      (∀ r, t.getReg r = s.getReg r) ∧
      ∀ q, t.getMem q = if q = W (cell i + 24) then W j else s.getMem q := by
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  have st4 := symRun_safe_sound bgfin (hc.subT 0 2 (by decide)) s pc (by
    simp only [obligsSafe, bgfin.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval, p20, W, cell,
      safeAccessValid, accessValid, rangeValid, safeWordBool, VM_LO, VM_HI,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega)
  let s4 := bgfin.res.toState s
  have gs4 (r : Reg) : s4.getReg r = s.getReg r :=
    SymState.regsPreserved (clob := []) rfl s _ r (by simp)
  have ms4 (q : Word) : s4.getMem q = if q = W (cell i + 24) then W j else s.getMem q := by
    simp only [s4, Result.toState, SymState.toState_getMem, bgfin.res, memEval, Addr.eval, E.eval,
      p20, p6, W, bv_ofNat_add (cell i) 24]
  have iff0 : (W ri == 0#64) = true ↔ ri = 0 := by
    rw [beq_iff_eq, ← BitVec.toNat_inj, W, BitVec.toNat_ofNat, show (0#64 : Word).toNat = 0 from rfl]; omega
  by_cases hz : ri = 0
  · have ps4 : s4.pc = pcT 42 := by
      simp only [s4, Result.toState_pc, bgfin.res, E.eval, CmpOp.eval, p16, pcT]
      rw [if_pos (iff0.mpr hz)]; rfl
    exact ⟨s4, 2, by decide, st4, by rw [if_pos hz]; exact ps4, gs4, ms4⟩
  · have ps4 : s4.pc = pcT 111 := by
      simp only [s4, Result.toState_pc, bgfin.res, E.eval, CmpOp.eval, p16, pcT]
      rw [if_neg (mt iff0.mp hz)]; rfl
    have st5 := symRun_safe_sound bgdesc (hc.subT 2 1 (by decide)) s4 ps4 trivial
    let s5 := bgdesc.res.toState s4
    exact ⟨s5, 3, le_rfl, st4.trans st5, by rw [if_neg hz]; rfl,
      fun r => (SymState.regsPreserved (clob := []) rfl s4 _ r (by simp)).trans (gs4 r),
      fun q => ms4 q⟩
private theorem nodup_iff_pairs (es : List PEnt) :
    (es.map PEnt.v).Nodup ↔
      ∀ p < es.length, ∀ q < es.length, p < q → (es.getD p default).v ≠ (es.getD q default).v := by
  rw [List.nodup_iff_injective_getElem]
  constructor
  · intro h p hp q hq lt eq
    have hp' : p < (es.map PEnt.v).length := by simpa using hp
    have hq' : q < (es.map PEnt.v).length := by simpa using hq
    rw [List.getD_eq_getElem _ _ hp, List.getD_eq_getElem _ _ hq] at eq
    have eq' : (es.map PEnt.v)[p]'hp' = (es.map PEnt.v)[q]'hq' := by simpa using eq
    have hfin := congrArg Fin.val (@h ⟨p, hp'⟩ ⟨q, hq'⟩ eq')
    dsimp only at hfin
    omega
  · intro h ⟨p, hp⟩ ⟨q, hq⟩ eq
    apply Fin.ext
    simp only [List.length_map] at hp hq
    simp only [List.getElem_map] at eq
    have eq' : (es.getD p default).v = (es.getD q default).v := by
      rw [List.getD_eq_getElem _ _ hp, List.getD_eq_getElem _ _ hq]; exact eq
    rcases lt_trichotomy p q with lt | rfl | gt
    · exact absurd eq' (h p hp q hq lt)
    · rfl
    · exact absurd eq'.symm (h q hq p hp gt)
private theorem guard_inner_step {im : Image} {eb i : Nat} {es : List PEnt} {tip : Bool} {p q : Nat}
    {s : MachineState} (hc : Code im) (bank : Bank s eb i tip es)
    (hi : i < 1024) (hn : es.length ≤ 32) (al : eb % 8 = 0) (ebHi : eb + 24 * es.length ≤ 0x9e0000)
    (hp : p < es.length) (hq : q < es.length)
    (pc : s.pc = pcT 66)
    (r10 : s.getReg .x10 = W (eb + 24 * es.length))
    (r13 : s.getReg .x13 = W (eb + 24 * q))
    (r14 : s.getReg .x14 = W (Guard.slot i q))
    (r5 : s.getReg .x5 = s.getMem (W (eb + 24 * p)))
    (r6 : s.getReg .x6 = s.getMem (W (eb + 24 * p + 8)))
    (r7 : s.getReg .x7 = s.getMem (W (Guard.slot i p + 24))) :
    ∃ t k, k ≤ 10 ∧ SafeSteps im s k k t ∧
      RegsPreserved [.x13, .x14, .x15] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      if (es.getD p default).v = (es.getD q default).v
      then t.pc = 0x673c#64
      else t.pc = pcT 66 ∧ t.getReg .x13 = W (eb + 24 * (q + 1)) ∧
        t.getReg .x14 = W (Guard.slot i (q + 1)) := by
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨s1, stT, ps1, gs1, ms1⟩ := step_innerT hc pc (by omega) (by omega) r13 r10
  rw [if_neg (by omega)] at ps1
  have slR := Guard.slot_room hi (by omega : q < 32)
  have twEq := Guard.twin_iff (bank.entry hp) (bank.entry hq)
  have advance : ∀ {u : MachineState} {c0 : Nat},
      c0 ≤ 7 → SafeSteps im s c0 c0 u → u.pc = pcT 73 →
      RegsPreserved [.x13, .x14, .x15] s u → (∀ a, u.getMem a = s.getMem a) →
      u.getReg .x13 = W (eb + 24 * q) → u.getReg .x14 = W (Guard.slot i q) →
      (es.getD p default).v ≠ (es.getD q default).v →
      ∃ t k, k ≤ 10 ∧ SafeSteps im s k k t ∧
        RegsPreserved [.x13, .x14, .x15] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
        if (es.getD p default).v = (es.getD q default).v
        then t.pc = 0x673c#64
        else t.pc = pcT 66 ∧ t.getReg .x13 = W (eb + 24 * (q + 1)) ∧
          t.getReg .x14 = W (Guard.slot i (q + 1)) := by
    intro u c0 hc0 ru pu gu mu ur13 ur14 hne
    obtain ⟨t, stN, pt, gt, mt, tr13, tr14⟩ := step_inext hc pu ur13 ur14
    refine ⟨t, c0 + 3, by omega, ru.trans stN, gu.trans gt (fun _ h => h) (by decide),
      fun a => (mt a).trans (mu a), ?_⟩
    rw [if_neg hne]
    exact ⟨pt, tr13, tr14⟩
  obtain ⟨s2, st0, ps2, g12, ms2⟩ :=
    step_cmp0 hc ps1 (by omega) (by unfold VM_LO; omega) ((gs1 .x13).trans r13) ((gs1 .x5).trans r5)
  have gs2 : RegsPreserved [.x13, .x14, .x15] s s2 := fun r hr =>
    (g12 r (by intro h; exact hr (by simp at h; simp [h]))).trans (gs1 r)
  have ms02 : ∀ a, s2.getMem a = s.getMem a := fun a => (ms2 a).trans (ms1 a)
  have s2r13 : s2.getReg .x13 = W (eb + 24 * q) := (g12 .x13 (by decide)).trans ((gs1 .x13).trans r13)
  have s2r14 : s2.getReg .x14 = W (Guard.slot i q) := (g12 .x14 (by decide)).trans ((gs1 .x14).trans r14)
  rw [ms1] at ps2
  by_cases h0 : s.getMem (W (eb + 24 * q)) = s.getMem (W (eb + 24 * p))
  · rw [if_pos h0] at ps2
    obtain ⟨s3, st1, ps3, g23, ms3⟩ :=
      step_cmp1 hc ps2 (by omega) (by unfold VM_LO; omega) s2r13 ((gs2 .x6 (by decide)).trans r6)
    have gs3 : RegsPreserved [.x13, .x14, .x15] s s3 := gs2.trans g23 (fun _ h => h) (by decide)
    have ms03 : ∀ a, s3.getMem a = s.getMem a := fun a => (ms3 a).trans (ms02 a)
    have s3r13 : s3.getReg .x13 = W (eb + 24 * q) := (g23 .x13 (by decide)).trans s2r13
    have s3r14 : s3.getReg .x14 = W (Guard.slot i q) := (g23 .x14 (by decide)).trans s2r14
    rw [ms02] at ps3
    by_cases h1 : s.getMem (W (eb + 24 * q + 8)) = s.getMem (W (eb + 24 * p + 8))
    · rw [if_pos h1] at ps3
      obtain ⟨s4, st2, ps4, g34, ms4⟩ :=
        step_cmp2 hc ps3 slR.1 (by unfold Guard.slot VM_LO; omega) s3r14 ((gs3 .x7 (by decide)).trans r7)
      have gs4 : RegsPreserved [.x13, .x14, .x15] s s4 := gs3.trans g34 (fun _ h => h) (by decide)
      have ms04 : ∀ a, s4.getMem a = s.getMem a := fun a => (ms4 a).trans (ms03 a)
      rw [ms03] at ps4
      by_cases h2 : s.getMem (W (Guard.slot i q + 24)) = s.getMem (W (Guard.slot i p + 24))
      · rw [if_pos h2] at ps4
        obtain ⟨t, stF, pt, gf, mt⟩ := step_fail hc ps4
        refine ⟨t, 8, by decide, (((stT.trans st0).trans st1).trans st2).trans stF,
          fun r hr => (gf r).trans (gs4 r hr), fun a => (mt a).trans (ms04 a), ?_⟩
        rw [if_pos (twEq.mp ⟨h0.symm, h1.symm, h2.symm⟩)]
        exact pt
      · rw [if_neg h2] at ps4
        exact advance (by decide) (((stT.trans st0).trans st1).trans st2) ps4 gs4 ms04
          ((g34 .x13 (by decide)).trans s3r13) ((g34 .x14 (by decide)).trans s3r14)
          (fun eq => h2 (twEq.mpr eq).2.2.symm)
    · rw [if_neg h1] at ps3
      exact advance (by decide) ((stT.trans st0).trans st1) ps3 gs3 ms03 s3r13 s3r14
        (fun eq => h1 (twEq.mpr eq).2.1.symm)
  · rw [if_neg h0] at ps2
    exact advance (by decide) (stT.trans st0) ps2 gs2 ms02 s2r13 s2r14
      (fun eq => h0 (twEq.mpr eq).1.symm)
open Classical in
private theorem guard_inner {im : Image} {eb i : Nat} {es : List PEnt} {tip : Bool} {p : Nat}
    (hc : Code im) (hi : i < 1024) (hn : es.length ≤ 32) (al : eb % 8 = 0)
    (ebHi : eb + 24 * es.length ≤ 0x9e0000) (hp : p < es.length) :
    ∀ (d q : Nat) {s : MachineState}, d = es.length - q → q ≤ es.length →
      Bank s eb i tip es → s.pc = pcT 66 →
      s.getReg .x10 = W (eb + 24 * es.length) →
      s.getReg .x13 = W (eb + 24 * q) →
      s.getReg .x14 = W (Guard.slot i q) →
      s.getReg .x5 = s.getMem (W (eb + 24 * p)) →
      s.getReg .x6 = s.getMem (W (eb + 24 * p + 8)) →
      s.getReg .x7 = s.getMem (W (Guard.slot i p + 24)) →
      ∃ t k, k ≤ 10 * d + 1 ∧ SafeSteps im s k k t ∧
        RegsPreserved [.x13, .x14, .x15] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
        if ∃ r, q ≤ r ∧ r < es.length ∧ (es.getD p default).v = (es.getD r default).v
        then t.pc = 0x673c#64 else t.pc = pcT 76 := by
  intro d
  induction d with
  | zero =>
    intro q s hd hq _ pc r10 r13 _ _ _ _
    obtain ⟨t, stT, pt, gt, mt⟩ := step_innerT hc pc (by omega) (by omega) r13 r10
    rw [if_pos (by omega)] at pt
    refine ⟨t, 1, by omega, stT, fun r _ => gt r, mt, ?_⟩
    rw [if_neg (by rintro ⟨r, h1, h2, _⟩; omega)]
    exact pt
  | succ d ih =>
    intro q s hd hq bank pc r10 r13 r14 r5 r6 r7
    have hqlt : q < es.length := by omega
    obtain ⟨u, k1, hk1, r1, gu, mu, out1⟩ :=
      guard_inner_step hc bank hi hn al ebHi hp hqlt pc r10 r13 r14 r5 r6 r7
    by_cases hhit : (es.getD p default).v = (es.getD q default).v
    · rw [if_pos hhit] at out1
      refine ⟨u, k1, by omega, r1, gu, mu, ?_⟩
      rw [if_pos ⟨q, le_rfl, hqlt, hhit⟩]
      exact out1
    · rw [if_neg hhit] at out1
      obtain ⟨pu, ur13, ur14⟩ := out1
      obtain ⟨t, k2, hk2, r2, gt, mt, out2⟩ :=
        ih (q + 1) (by omega) (by omega) (bank_of_mem_eq bank mu) pu
          ((gu .x10 (by decide)).trans r10) ur13 ur14
          ((gu .x5 (by decide)).trans (r5.trans (mu _).symm))
          ((gu .x6 (by decide)).trans (r6.trans (mu _).symm))
          ((gu .x7 (by decide)).trans (r7.trans (mu _).symm))
      have exIff : (∃ r, q + 1 ≤ r ∧ r < es.length ∧ (es.getD p default).v = (es.getD r default).v) ↔
          (∃ r, q ≤ r ∧ r < es.length ∧ (es.getD p default).v = (es.getD r default).v) := by
        constructor
        · rintro ⟨r, h1, h2, h3⟩; exact ⟨r, by omega, h2, h3⟩
        · rintro ⟨r, h1, h2, h3⟩
          by_cases heq : r = q
          · subst r; exact absurd h3 hhit
          · exact ⟨r, by omega, h2, h3⟩
      rw [if_congr exIff rfl rfl] at out2
      exact ⟨t, k1 + k2, by omega, r1.trans r2,
        gu.trans gt (fun _ h => h) (fun _ h => h), fun a => (mt a).trans (mu a), out2⟩
open Classical in
private theorem guard_outer {im : Image} {eb i : Nat} {es : List PEnt} {tip : Bool}
    (hc : Code im) (hi : i < 1024) (hn : es.length ≤ 32) (al : eb % 8 = 0)
    (ebHi : eb + 24 * es.length ≤ 0x9e0000) :
    ∀ (d p : Nat) {s : MachineState}, d = es.length - p → p ≤ es.length →
      Bank s eb i tip es → s.pc = pcT 60 →
      s.getReg .x10 = W (eb + 24 * es.length) →
      s.getReg .x11 = W (eb + 24 * p) →
      s.getReg .x12 = W (Guard.slot i p) →
      ∃ t k, k ≤ (10 * es.length + 11) * d + 1 ∧ SafeSteps im s k k t ∧
        RegsPreserved [.x5, .x6, .x7, .x11, .x12, .x13, .x14, .x15] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
        if ∃ a b, p ≤ a ∧ a < b ∧ b < es.length ∧ (es.getD a default).v = (es.getD b default).v
        then t.pc = 0x673c#64 else t.pc = pcT 79 := by
  intro d
  induction d with
  | zero =>
    intro p s hd hp _ pc r10 r11 _
    obtain ⟨t, stT, pt, gt, mt⟩ := step_outerT hc pc (by omega) (by omega) r11 r10
    rw [if_pos (by omega)] at pt
    refine ⟨t, 1, by omega, stT, fun r _ => gt r, mt, ?_⟩
    rw [if_neg (by rintro ⟨a, b, ha, hab, hb, _⟩; omega)]
    exact pt
  | succ d ih =>
    intro p s hd hp bank pc r10 r11 r12
    have hplt : p < es.length := by omega
    obtain ⟨s1, stT, ps1, gs1, ms1⟩ := step_outerT hc pc (by omega) (by omega) r11 r10
    rw [if_neg (by omega)] at ps1
    obtain ⟨s2, stB, ps2, g12, ms2, r5, r6, r7, r13, r14⟩ :=
      step_outerB hc ps1 hi (by omega) al (by omega) ((gs1 .x11).trans r11) ((gs1 .x12).trans r12)
    have gs2 : RegsPreserved [.x5, .x6, .x7, .x11, .x12, .x13, .x14, .x15] s s2 :=
      RegsPreserved.trans (fun r _ => gs1 r) g12 (fun _ h => h) (by decide)
    have ms02 : ∀ a, s2.getMem a = s.getMem a := fun a => (ms2 a).trans (ms1 a)
    obtain ⟨s3, k1, hk1, r1, gs3, ms3, out1⟩ :=
      guard_inner hc hi hn al ebHi hplt (es.length - (p + 1)) (p + 1) rfl (by omega)
        (bank_of_mem_eq bank ms02) ps2 ((gs2 .x10 (by decide)).trans r10) r13 r14
        (r5.trans (ms2 _).symm) (r6.trans (ms2 _).symm) (r7.trans (ms2 _).symm)
    have gs03 : RegsPreserved [.x5, .x6, .x7, .x11, .x12, .x13, .x14, .x15] s s3 :=
      gs2.trans gs3 (fun _ h => h) (by decide)
    have ms03 : ∀ a, s3.getMem a = s.getMem a := fun a => (ms3 a).trans (ms02 a)
    by_cases hhit : ∃ r, p + 1 ≤ r ∧ r < es.length ∧ (es.getD p default).v = (es.getD r default).v
    · rw [if_pos hhit] at out1
      obtain ⟨r, hr1, hr2, hr3⟩ := hhit
      refine ⟨s3, 6 + k1, ?_, (stT.trans stB).trans r1, gs03, ms03, ?_⟩
      · rw [Nat.mul_succ]; omega
      · rw [if_pos ⟨p, r, le_rfl, by omega, hr2, hr3⟩]
        exact out1
    · rw [if_neg hhit] at out1
      have s3r11 : s3.getReg .x11 = W (eb + 24 * p) :=
        (gs3 .x11 (by decide)).trans ((g12 .x11 (by decide)).trans ((gs1 .x11).trans r11))
      have s3r12 : s3.getReg .x12 = W (Guard.slot i p) :=
        (gs3 .x12 (by decide)).trans ((g12 .x12 (by decide)).trans ((gs1 .x12).trans r12))
      obtain ⟨s4, stN, ps4, g34, ms4, s4r11, s4r12⟩ := step_onext hc out1 s3r11 s3r12
      have gs4 : RegsPreserved [.x5, .x6, .x7, .x11, .x12, .x13, .x14, .x15] s s4 :=
        gs03.trans g34 (fun _ h => h) (by decide)
      have ms04 : ∀ a, s4.getMem a = s.getMem a := fun a => (ms4 a).trans (ms03 a)
      obtain ⟨t, k2, hk2, r2, gt, mt, out2⟩ :=
        ih (p + 1) (by omega) (by omega) (bank_of_mem_eq bank ms04)
          ps4 ((gs4 .x10 (by decide)).trans r10) s4r11 s4r12
      have exIff : (∃ a b, p + 1 ≤ a ∧ a < b ∧ b < es.length ∧ (es.getD a default).v = (es.getD b default).v) ↔
          (∃ a b, p ≤ a ∧ a < b ∧ b < es.length ∧ (es.getD a default).v = (es.getD b default).v) := by
        constructor
        · rintro ⟨a, b, h1, h2, h3, h4⟩; exact ⟨a, b, by omega, h2, h3, h4⟩
        · rintro ⟨a, b, h1, h2, h3, h4⟩
          by_cases heq : a = p
          · subst a; exact absurd ⟨b, by omega, h3, h4⟩ hhit
          · exact ⟨a, b, by omega, h2, h3, h4⟩
      rw [if_congr exIff rfl rfl] at out2
      refine ⟨t, 6 + k1 + 3 + k2, ?_, (((stT.trans stB).trans r1).trans stN).trans r2,
        gs4.trans gt (fun _ h => h) (fun _ h => h), fun a => (mt a).trans (ms04 a), out2⟩
      rw [Nat.mul_succ]; omega
private theorem step_guard_twins {im : Image} {s : MachineState} {eb i : Nat}
    {es : List PEnt} {tip : Bool}
    (hc : Code im) (bank : Bank s eb i tip es)
    (hi : i < 1024) (hn : es.length ≤ 32) (al : eb % 8 = 0) (ebHi : eb + 24 * es.length ≤ 0x9e0000)
    (pc : s.pc = pcT 52) (r8 : s.getReg .x8 = W i) (r21 : s.getReg .x21 = W eb)
    (r25 : s.getReg .x25 = W es.length) :
    ∃ t k, k ≤ (10 * es.length + 11) * es.length + 9 ∧ SafeSteps im s k k t ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15] s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧
      if (es.map PEnt.v).Nodup then t.pc = pcT 79 else t.pc = 0x673c#64 := by
  classical
  obtain ⟨s1, stS, ps1, gs1, ms1, s1r10, s1r11, s1r12⟩ := step_gsetup hc pc r8 r21 r25
  obtain ⟨t, k, hk, rt, gt, mt, out⟩ :=
    guard_outer hc hi hn al ebHi es.length 0 (Nat.sub_zero _).symm (Nat.zero_le _)
      (bank_of_mem_eq bank ms1) ps1 s1r10 s1r11 s1r12
  refine ⟨t, 8 + k, by omega, stS.trans rt, gs1.trans gt (by decide) (by decide),
    fun a => (mt a).trans (ms1 a), ?_⟩
  by_cases nd : (es.map PEnt.v).Nodup
  · rw [if_pos nd]
    have no : ¬ ∃ a b, 0 ≤ a ∧ a < b ∧ b < es.length ∧ (es.getD a default).v = (es.getD b default).v := by
      rintro ⟨a, b, _, hab, hb, eq⟩
      exact (nodup_iff_pairs es).mp nd a (by omega) b hb hab eq
    rwa [if_neg no] at out
  · rw [if_neg nd]
    have yes : ∃ a b, 0 ≤ a ∧ a < b ∧ b < es.length ∧ (es.getD a default).v = (es.getD b default).v := by
      by_contra hno
      apply nd
      rw [nodup_iff_pairs]
      intro a ha b hb hab eq
      exact hno ⟨a, b, Nat.zero_le _, hab, hb, eq⟩
    rwa [if_pos yes] at out
private theorem step_guard_select {im : Image} {s : MachineState} {eb i j h : Nat}
    {es : List PEnt} {tip : Bool}
    (hc : Code im) (bank : Bank s eb i tip es)
    (hi : i < 1024) (hn : es.length ≤ 32) (al : eb % 8 = 0) (ebHi : eb + 24 * es.length ≤ 0x9e0000)
    (sel : j < es.length) (pc : s.pc = pcT 79) (a : At s i)
    (p20 : s.getReg .x20 = W (cell i)) (p21 : s.getReg .x21 = W eb) (idx : Index s i j) :
    let e := es.getD j default
    let r := record tip j e
    ∃ t k, k ≤ 33 ∧ SafeSteps im s k k t ∧ At t i ∧
      t.getReg .x15 = W r.li ∧ t.getReg .x16 = W r.ri ∧
      t.pc = (if r.ri = 0 then pcT 42 else pcT 36) ∧
      Written t i j h e.v e.mid ∧
      MemEqOutside [(cell i, cell i + 32), (midCell i, midCell i + 24)] s t := by
  intro e r
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨s1, st1, ps1, gs1, ms1, s1x6, s1x28⟩ := step_gindex hc pc hi p20 p21 idx
  have bank1 : Bank s1 eb i tip es := bank_of_mem_eq bank ms1
  have recEnt1 : EntAt s1 eb j (record tip j (narrow e)) := by
    have ent := bank1.data.1 j (by simpa using sel)
    simpa [e, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem sel, record] using ent
  obtain ⟨s2, st2, ps2, gs2, ms2, s2x10, s2x15, s2x16⟩ :=
    step_grefs hc ps1 al (by omega) ((gs1 .x20 (by decide)).trans p20) s1x28 recEnt1
  have hli : (record tip j (narrow e)).li = r.li := by cases tip <;> rfl
  have hri : (record tip j (narrow e)).ri = r.ri := by cases tip <;> rfl
  rw [hli] at s2x15; rw [hri] at s2x16
  have bank2 : Bank s2 eb i tip es := bank_of_mem_eq bank1 ms2
  obtain ⟨s3, st3, ps3, nd3, mid3, gs3, ms3⟩ :=
    pick_run_safe hc.pick ps2 (bank2.entry sel) hi (by omega) al (by omega)
      ((gs2 .x8 (by decide)).trans ((gs1 .x8 (by decide)).trans a.id))
      ((gs2 .x6 (by decide)).trans s1x6) ((gs2 .x28 (by decide)).trans s1x28) s2x10
  have ps3' : s3.pc = pcT 109 := by rw [ps3]; rfl
  have s3x20 : s3.getReg .x20 = W (cell i) :=
    (gs3 .x20 (by decide)).trans ((gs2 .x20 (by decide)).trans ((gs1 .x20 (by decide)).trans p20))
  have s3x6 : s3.getReg .x6 = W j :=
    (gs3 .x6 (by decide)).trans ((gs2 .x6 (by decide)).trans s1x6)
  have s3x15 : s3.getReg .x15 = W r.li := (gs3 .x15 (by decide)).trans s2x15
  have s3x16 : s3.getReg .x16 = W r.ri := (gs3 .x16 (by decide)).trans s2x16
  have s3at : At s3 i :=
    ⟨(gs3 .x8 (by decide)).trans ((gs2 .x8 (by decide)).trans ((gs1 .x8 (by decide)).trans a.id)),
     (gs3 .x18 (by decide)).trans ((gs2 .x18 (by decide)).trans ((gs1 .x18 (by decide)).trans a.table)),
     (gs3 .x19 (by decide)).trans ((gs2 .x19 (by decide)).trans ((gs1 .x19 (by decide)).trans a.heap))⟩
  have hriLt : r.ri < 2 ^ 16 := by rw [← hri]; exact recEnt1.2.2.2
  obtain ⟨t, k4, hk4, st4, pt, gs4, ms4⟩ := step_gfin hc ps3' hi hriLt s3x20 s3x6 s3x16
  have neCell (off : Nat) (ho : off ≤ 16) : W (cell i + off) ≠ W (cell i + 24) := by
    intro eq; rw [← BitVec.toNat_inj, W, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at eq
    unfold cell at eq; omega
  have neMid (off : Nat) (ho : off ≤ 16) : W (midCell i + off) ≠ W (cell i + 24) := by
    intro eq; rw [← BitVec.toNat_inj, W, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at eq
    unfold cell midCell at eq; omega
  have wr : Written t i j h e.v e.mid := by
    refine ⟨⟨?_, ?_, ?_⟩, by rw [ms4, if_pos rfl], fun _ => ⟨?_, ?_, ?_⟩⟩
    · rw [ms4, if_neg (by simpa using neCell 0 (by decide))]; exact nd3.1
    · rw [show W (cell i) + 8#64 = W (cell i + 8) from ad8 _ 8, ms4, if_neg (neCell 8 (by decide)),
        ← show W (cell i) + 8#64 = W (cell i + 8) from ad8 _ 8]; exact nd3.2.1
    · rw [show W (cell i) + 16#64 = W (cell i + 16) from ad8 _ 16, ms4, if_neg (neCell 16 (by decide)),
        ← show W (cell i) + 16#64 = W (cell i + 16) from ad8 _ 16]; exact nd3.2.2
    · rw [ms4, if_neg (by simpa using neMid 0 (by decide))]; exact mid3.1
    · rw [show W (midCell i) + 8#64 = W (midCell i + 8) from ad8 _ 8, ms4, if_neg (neMid 8 (by decide)),
        ← show W (midCell i) + 8#64 = W (midCell i + 8) from ad8 _ 8]; exact mid3.2.1
    · rw [show W (midCell i) + 16#64 = W (midCell i + 16) from ad8 _ 16, ms4, if_neg (neMid 16 (by decide)),
        ← show W (midCell i) + 16#64 = W (midCell i + 16) from ad8 _ 16]; exact mid3.2.2
  have frame : MemEqOutside [(cell i, cell i + 32), (midCell i, midCell i + 24)] s t := by
    intro q hq
    have hq1 := hq _ (List.mem_cons_self ..)
    have hq2 := hq _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    dsimp only at hq1 hq2
    have hne : q ≠ W (cell i + 24) := by
      rintro rfl; rw [W, bv_ofNat_toNat_of_lt (by unfold cell; omega)] at hq1; omega
    rw [ms4, if_neg hne, ms3 q (by
      intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> dsimp only [cell, midCell] at hq1 hq2 ⊢ <;> omega), ms2, ms1]
  exact ⟨t, 6 + 5 + 19 + k4, by omega, ((st1.trans st2).trans st3).trans st4,
    ⟨(gs4 .x8).trans s3at.id, (gs4 .x18).trans s3at.table, (gs4 .x19).trans s3at.heap⟩,
    (gs4 .x15).trans s3x15, (gs4 .x16).trans s3x16, pt, wr, frame⟩
private def RowExit (s : MachineState) (i j h : Nat) (e : PEnt) (r : PEnt) : Prop :=
  Written s i j h e.v e.mid ∧ At s i ∧ s.getReg .x15 = W r.li ∧ s.getReg .x16 = W r.ri ∧
  s.pc = (if r.ri = 0 then pcT 42 else pcT 36)
private theorem vmPure_bind {hostIm guestIm : Image} {retPC enterPC : Word}
    {E : VmEngine hostIm guestIm retPC enterPC} {g : MachineState} {m₁ m₂ : Nat}
    {P : MachineState → ExecCost → Prop} {Q : MachineState → ExecCost → Prop}
    (h₁ : VmRun E g (pure ()) m₁ (fun t _ c => P t c ∧ c.blocks = 0 ∧ c.calls = 0))
    (h₂ : ∀ t c₁, P t c₁ → c₁.steps ≤ m₁ → c₁.blocks = 0 → c₁.calls = 0 →
      VmRun E t (pure ()) m₂ (fun u _ c₂ => Q u (c₁.add c₂) ∧ c₂.blocks = 0 ∧ c₂.calls = 0)) :
    VmRun E g (pure ()) (m₁ + m₂) (fun u _ c => Q u c ∧ c.blocks = 0 ∧ c.calls = 0) := by
  have hb := VmRun.bind h₁ (fun t _ c₁ ⟨hp, hb, hc⟩ hst => h₂ t c₁ hp hst hb hc)
  rw [pure_bind] at hb
  exact hb.conseq le_rfl fun u _ c ⟨_, _, c₁, c₂, ⟨_, hb1, hc1⟩, _, ⟨hq, hb2, hc2⟩, _, hcEq⟩ _ =>
    ⟨hcEq ▸ hq, by rw [hcEq]; simp [ExecCost.add, hb1, hb2], by rw [hcEq]; simp [ExecCost.add, hc1, hc2]⟩
private def rowBudget (u d cap : Nat) : Nat :=
  SFit.sortCost cap + if u < d then 30 * ((10 * cap + 11) * cap + 65) else 30 * 65 + 90
private def vmWork (u d : Nat) : Tr → Nat
  | .tip cap => 30 * ((10 * cap + 11) * cap + 65)
  | .join _ cap l r =>
    (if u < d then 30 * ((10 * cap + 11) * cap + 65) else 30 * 65 + 90) +
    vmWork u (d + 1) l + vmWork u (d + 1) r + 30 * 18
private def priceVm (u d : Nat) (tr : Tr) : Nat :=
  SFit.sortTree false tr + vmWork u d tr
private theorem vmWork_fts (u : Nat) (hu : 4 ≤ u) (hv : u ≤ 6) :
    ∀ m n l r, ftsShape u = .join m n l r → vmWork u 1 l + vmWork u 1 r + 600 ≤ 25000000 := by
  interval_cases u <;> rintro _ _ _ _ h <;> cases h <;> decide +kernel
private theorem row_step_vm {hostIm guestIm : Image} {retPC enterPC : Word}
    (E : VmEngine hostIm guestIm retPC enterPC)
    (hsort : CodeAt hostIm 0x2ed8 CODE_sort) (hret : retPC &&& ~~~1#64 = retPC)
    {orig s : MachineState} {u i j : Nat} {tip : Bool} {es : List PEnt}
    (hc : Code guestIm) (hu : 4 ≤ u) (hv : u ≤ 6) (desc : Descriptors u orig)
    (il : 2 ≤ i) (ih : i < 2 ^ (u + 4)) (a : Ready u orig s i j)
    (cnt : countAt orig (stateAddr i) = es.length)
    (list : Route.ListAt orig u i tip es)
    (cap : es.length ≤ (plan u).capacity i) (sel : j < es.length)
    (htip : tip = true → u < i.log2) :
    let h := u + 3 - i.log2
    let e := es.getD j default
    VmRun E s (pure ()) (rowBudget u i.log2 ((plan u).capacity i)) fun t _ cost =>
      cost.cycles ≤ rowBudget u i.log2 ((plan u).capacity i) ∧
      cost.blocks = 0 ∧ cost.calls = 0 ∧
      (Frame u i s t ∧ Other u i s t) ∧
      if (es.map PEnt.v).Nodup then RowExit t i j h e (record tip j e) else t.pc = 0x673c#64 := by
  classical
  intro h e
  have bound := (Guard.Grid.width hu hv).1
  obtain ⟨hd, _, _⟩ := Guard.Grid.index (by omega : 1 ≤ i) ih
  obtain ⟨al, lo, ebHi, room, gRoom⟩ := plan_room hu hv il ih
  have nodeD := desc.node i (by omega) ih
  have readD (off : Nat) (ho : off ≤ 40) : s.getMem (W (stateAddr i + off)) = orig.getMem (W (stateAddr i + off)) :=
    a.desc _ (by unfold stateAddr; omega) (by unfold stateAddr; omega)
  obtain ⟨v, rv, pv, av, _, v20, v21, v22, v25, mv⟩ :=
    step_visit (eb := (plan u).entry i) (n := es.length) (h := h) hc a.pc a.toAt (by omega)
      (by unfold countAt; rw [readD 24 (by decide)]; exact cnt)
      (by rw [readD 8 (by decide)]; exact nodeD.2.1)
      (by rw [readD 40 le_rfl]; exact nodeD.2.2.2) (by omega)
  have hleIff : h ≤ 2 ↔ u < i.log2 := by unfold h; omega
  by_cases guard : u < i.log2
  · rw [if_pos (hleIff.mpr guard)] at pv
    rw [Route.ListAt, if_pos guard] at list
    have hn : es.length ≤ 32 := cap.trans (gRoom guard)
    have slabV : Eqr orig v ((plan u).entry i) ((plan u).entry i + 24 * es.length) :=
      fun p p1 p2 => (mv _).trans (a.slab i il ih (Sub.reflZ i) p p1 (by omega))
    have auxV : Eqr orig v 0xa40000 0xb40000 := fun p p1 p2 => (mv _).trans (a.aux p p1 p2)
    have bankV : Bank v ((plan u).entry i) i tip es := bank_move_slab list (by omega) hn slabV auxV
    obtain ⟨w, k1, hk1, rw', gw, mw, out1⟩ :=
      step_guard_twins hc bankV (by omega) hn al (by omega) pv av.id v21 v25
    have hk_cap : (10 * es.length + 11) * es.length ≤
        (10 * (plan u).capacity i + 11) * (plan u).capacity i :=
      Nat.mul_le_mul (by omega) cap
    by_cases nd : (es.map PEnt.v).Nodup
    · rw [if_pos nd] at out1
      have bankW : Bank w ((plan u).entry i) i tip es := bank_of_mem_eq bankV mw
      have aw : At w i :=
        ⟨(gw .x8 (by decide)).trans av.id, (gw .x18 (by decide)).trans av.table,
         (gw .x19 (by decide)).trans av.heap⟩
      obtain ⟨t, k2, hk2, rt, at', r15, r16, pt, wr, frameT⟩ :=
        step_guard_select (h := h) hc bankW (by omega) hn al (by omega) sel out1 aw
          ((gw .x20 (by decide)).trans v20) ((gw .x21 (by decide)).trans v21)
          (by unfold Index; rw [mw, mv]; exact a.idx)
      have mAll : MemEqOutside [(cell i, cell i + 32), (midCell i, midCell i + 24),
          ((plan u).entry i, (plan u).entry i + 24 * (plan u).capacity i), (0xeda000, 0xf0a000)] s t := by
        intro p hp
        rw [frameT p (fun r hr => hp r (by simp at hr ⊢; tauto)), mw, mv]
      have hrb : 30 * (9 + k1 + k2) ≤ rowBudget u i.log2 ((plan u).capacity i) := by
        unfold rowBudget; rw [if_pos guard]; omega
      refine (VmRun.of_steps_val () ((rv.trans rw').trans rt)).conseq hrb ?_
      rintro _ _ _ ⟨rfl, rfl, _, hcyc, hblk, hcl⟩ _
      refine ⟨by omega, hblk, hcl, Frame.of_row hu hv il ih mAll, ?_⟩
      rw [if_pos nd]
      exact ⟨wr, at', r15, r16, pt⟩
    · rw [if_neg nd] at out1
      have mAll : MemEqOutside [(cell i, cell i + 32), (midCell i, midCell i + 24),
          ((plan u).entry i, (plan u).entry i + 24 * (plan u).capacity i), (0xeda000, 0xf0a000)] s w :=
        fun p _ => (mw p).trans (mv p)
      have hrb : 30 * (9 + k1) ≤ rowBudget u i.log2 ((plan u).capacity i) := by
        unfold rowBudget; rw [if_pos guard]; omega
      refine (VmRun.of_steps_val () (rv.trans rw')).conseq hrb ?_
      rintro _ _ _ ⟨rfl, rfl, _, hcyc, hblk, hcl⟩ _
      refine ⟨by omega, hblk, hcl, Frame.of_row hu hv il ih mAll, ?_⟩
      rw [if_neg nd]
      exact out1
  · rw [if_neg (mt hleIff.mp guard)] at pv
    rw [Route.ListAt, if_neg guard] at list
    have notTip : tip = false := by cases tip with | false => rfl | true => exact absurd (htip rfl) guard
    obtain ⟨w, rw', pw, gw, mw, r10, r11, r13, r17⟩ := step_usort hc pv v21
    have sw : Saved w ((plan u).entry i) tip es :=
      saved_move_slab list fun p p1 p2 => (mw _).trans ((mv _).trans (a.slab i il ih (Sub.reflZ i) p p1 (by omega)))
    have geo : Geo 0xeda000 0xef2000 ((plan u).entry i) es.length := by
      have hm : MEMORY_BYTES = 2 ^ 24 := rfl
      exact ⟨by decide, by decide, al, by omega, by omega, by omega,
        Or.inl (by omega), Or.inr (by omega), Or.inr (by omega)⟩
    have hbr : NativeBridge hostIm retPC 0x2ed8#64 w (pure ()) (SFit.sortCost ((plan u).capacity i))
        (fun x _ c => c.steps ≤ SFit.sortCost ((plan u).capacity i) ∧
          c.cycles ≤ SFit.sortCost ((plan u).capacity i) ∧ c.blocks = 0 ∧ c.calls = 0 ∧
          x.pc = pcT 19 ∧ RegsPreserved leafClob w x ∧
          MemEqOutside [(0xeda000, 0xeda000 + 8 * es.length),
            (0xef2000, 0xef2000 + 8 * es.length),
            ((plan u).entry i, (plan u).entry i + 24 * es.length)] w x ∧
          (x.getReg .x17 = 0 ↔ (es.map PEnt.v).Nodup) ∧
          (x.getReg .x17 = 0 → Saved x ((plan u).entry i) tip es)) := by
      intro h0 hpc0 hra0 hregs0 hmem0
      have hsw0 : Saved h0 ((plan u).entry i) tip es :=
        saved_move_slab sw fun p p1 p2 =>
          hmem0 _ (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold VM_LO; omega))
      obtain ⟨x, ks, bills, rx, ⟨px, gx, mx⟩, testEq, clean⟩ :=
        Sr.UO.Retry.Twins.sort_one hsort hsw0 cap geo hpc0
          ((hregs0 .x25 (by decide) (by decide)).trans ((gw .x25 (by decide)).trans v25))
          ((hregs0 .x10 (by decide) (by decide)).trans r10)
          ((hregs0 .x11 (by decide) (by decide)).trans r11)
          ((hregs0 .x13 (by decide) (by decide)).trans r13)
          ((hregs0 .x17 (by decide) (by decide)).trans r17)
      have hpvm : PreservesVM h0 x := PreservesVM.of_memEqOutside mx (by
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, VM_LO]
        omega)
      have hret_x : x.pc = retPC := by rw [px, hra0]; exact hret
      refine (SimRun.of_steps_val () rx).conseq (by omega) ?_
      rintro x_out _ _ ⟨rfl, rfl, rfl⟩ _
      have hx17 : (mkGuestState w x_out).getReg .x17 = x_out.getReg .x17 :=
        mkGuestState_getReg_ne w x_out (by decide) (by decide)
      refine ⟨hret_x, hpvm, mkGuestState w x_out, rfl, mkGuestState_getReg_x1 w x_out,
        fun _ h0' h1' => mkGuestState_getReg_ne w x_out h0' h1',
        fun _ ha => mkGuestState_getMem_safe w x_out ha,
        by dsimp only; omega, by dsimp only; omega, rfl, rfl,
        by rw [mkGuestState_pc, pw]; decide,
        mkGuestState_regsPreserved hregs0 gx,
        mkGuestState_memEqOutside hmem0 mx,
        by rw [hx17]; exact testEq,
        fun hz => saved_move_slab (clean (hx17 ▸ hz)) fun p p1 p2 =>
          mkGuestState_getMem_safe w x_out (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold VM_LO; omega))⟩
    have hpre := VmRun.steps_then (rv.trans rw') (VmRun.of_native (E := E) (pw ▸ hc.sortCall) hbr)
    have htail := VmRun.then_steps_var (M := 17)
      (Q := fun t _ cost =>
        cost.cycles ≤ rowBudget u i.log2 ((plan u).capacity i) ∧
        cost.blocks = 0 ∧ cost.calls = 0 ∧
        (Frame u i s t ∧ Other u i s t) ∧
        if (es.map PEnt.v).Nodup then RowExit t i j h e (record tip j e) else t.pc = 0x673c#64)
      hpre fun x _ c ⟨c₀, c', _, hc0c, hc0b, hc0cl,
        ⟨c_nat, ⟨_, hnc, hnb, hncl, px, gx, mx, testEq, clean⟩, _, hcc, hcb, hccl⟩, _, hcEq⟩ _ => by
      obtain ⟨y, ry, py, gy, my⟩ := step_utest hc px
      have spend : MemEqOutside [(cell i, cell i + 32), (midCell i, midCell i + 24),
          ((plan u).entry i, (plan u).entry i + 24 * (plan u).capacity i), (0xeda000, 0xf0a000)] s y := by
        have wr : MemEqOutside [(cell i, cell i + 32), (midCell i, midCell i + 24),
            ((plan u).entry i, (plan u).entry i + 24 * (plan u).capacity i), (0xeda000, 0xf0a000)] w x :=
          extend_range mx (by
            simp only [List.forall_mem_cons, List.exists_mem_cons_iff, List.not_mem_nil, false_implies,
              implies_true, and_true, false_and, exists_false, or_false]
            omega)
        exact fun p hp => (my p).trans ((wr p hp).trans ((mw p).trans (mv p)))
      rw [if_congr testEq rfl rfl] at py
      by_cases nd : (es.map PEnt.v).Nodup
      · rw [if_pos nd] at py
        have sx := clean (testEq.mpr nd)
        have ent : EntAt x ((plan u).entry i) j (record tip j e) := by
          have h' := sx.1 j (by simpa using sel)
          simpa [e, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem sel] using h'
        have p20 := (gy .x20).trans ((gx _ (by decide)).trans ((gw _ (by decide)).trans v20))
        have p21 := (gy .x21).trans ((gx _ (by decide)).trans ((gw _ (by decide)).trans v21))
        have idxY : Index y i j := by
          unfold Index
          rw [my, mx, mw, mv]
          · exact a.idx
          · rw [W, bv_ofNat_toNat_of_lt (by unfold cell; omega)]
            simp [cell]; omega
        obtain ⟨z1, r1, p1, g1, m1, x6, x7⟩ := step_uindex hc py (by omega) p20 p21 idxY
        have ent1 : EntAt z1 ((plan u).entry i) j (record tip j e) := by
          refine ⟨⟨((m1 _).trans (my _)).trans ent.1.1, ((m1 _).trans (my _)).trans ent.1.2.1, ent.1.2.2⟩,
            ?_, ent.2.2⟩
          unfold Sr.lw at *; rw [m1, my]; exact ent.2.1
        obtain ⟨z2, r2, p2, g2, m2, rlo, rhi, rli, rri⟩ :=
          step_uvalue hc p1 x7 al (by omega) ent1
        obtain ⟨t, r3, p3, g3, m3, wr⟩ := step_uwrite (h := h) (m := e.mid) hc p2 (by omega)
          ((g2 _ (by decide)).trans ((g1 _ (by decide)).trans p20))
          ((g2 _ (by decide)).trans x6) rlo rhi ent1.1.2.2 (by unfold h; omega)
        have keep (q : Reg) (hq : q = .x8 ∨ q = .x18 ∨ q = .x19) : t.getReg q = v.getReg q := by
          rcases hq with rfl | rfl | rfl <;>
            exact (g3 _).trans ((g2 _ (by decide)).trans ((g1 _ (by decide)).trans
              ((gy _).trans ((gx _ (by decide)).trans (gw _ (by decide))))))
        have mAll : MemEqOutside [(cell i, cell i + 32), (midCell i, midCell i + 24),
            ((plan u).entry i, (plan u).entry i + 24 * (plan u).capacity i), (0xeda000, 0xf0a000)] s t :=
          fun p hp => (m3 p (fun r hr => hp r (by simp at hr; simp [hr]))).trans
            ((m2 p).trans ((m1 p).trans (spend p hp)))
        have riNe : (record tip j e).ri ≠ 0 := by simp [notTip, record]
        refine ⟨1 + 6 + 6 + 4, 1 + 6 + 6 + 4, t, le_rfl, ((ry.trans r1).trans r2).trans r3, ?_⟩
        intro c_tail _ htc htb htcl
        refine ⟨?_, ?_, ?_, Frame.of_row hu hv il ih mAll, ?_⟩
        · unfold rowBudget; rw [if_neg guard, hcEq]; simp only [ExecCost.add]; omega
        · rw [hcEq]; simp [ExecCost.add, hc0b, hcb, hnb, htb]
        · rw [hcEq]; simp [ExecCost.add, hc0cl, hccl, hncl, htcl]
        · rw [if_pos nd]
          refine ⟨wr,
            ⟨(keep .x8 (by simp)).trans av.id, (keep .x18 (by simp)).trans av.table,
             (keep .x19 (by simp)).trans av.heap⟩,
            (g3 _).trans rli, (g3 _).trans rri, ?_⟩
          rw [if_neg riNe]; exact p3
      · rw [if_neg nd] at py
        obtain ⟨t, rF, pt, _, mt⟩ := step_fail hc py
        refine ⟨1 + 1, 1 + 1, t, by decide, ry.trans rF, ?_⟩
        intro c_tail _ htc htb htcl
        refine ⟨?_, ?_, ?_, Frame.of_row hu hv il ih (fun p hp => (mt p).trans (spend p hp)), ?_⟩
        · unfold rowBudget; rw [if_neg guard, hcEq]; simp only [ExecCost.add]; omega
        · rw [hcEq]; simp [ExecCost.add, hc0b, hcb, hnb, htb]
        · rw [hcEq]; simp [ExecCost.add, hc0cl, hccl, hncl, htcl]
        · rw [if_neg nd]; exact pt
    exact htail.conseq (by unfold rowBudget; rw [if_neg guard]; omega) (fun _ _ _ h' _ => h')
private def CheckVm {hostIm guestIm : Image} {retPC enterPC : Word}
    (E : VmEngine hostIm guestIm retPC enterPC)
    (u : Nat) (orig : MachineState) (tr : Tr) (i : Nat) (st : PSt) (j : Nat) : Prop :=
  ∀ s, Ready u orig s i j →
    VmRun E s (pure ()) (priceVm u i.log2 tr) fun t _ cost =>
      cost.cycles ≤ priceVm u i.log2 tr ∧ cost.blocks = 0 ∧ cost.calls = 0 ∧ Frame u i s t ∧
      if st.twins then t.pc = 0x673c#64 else
        t.pc = pcT 42 ∧ At t i ∧ Placed t (st.pick j) (u + 3 - i.log2) i
private theorem pair_step_vm {hostIm guestIm : Image} {retPC enterPC : Word}
    (E : VmEngine hostIm guestIm retPC enterPC)
    {orig s : MachineState} {u i x y : Nat} {tl tr : Tr} {l r : PSt}
    (hc : Code guestIm) (hu : 4 ≤ u) (hv : u ≤ 6) (il : 1 ≤ i) (ih : 2 * i + 1 < 2 ^ (u + 4))
    (L : CheckVm E u orig tl (2 * i) l x) (R : CheckVm E u orig tr (2 * i + 1) r y)
    (pc : s.pc = pcT 5) (a : At s (2 * i)) (ix : Index s (2 * i) x) (iy : Index s (2 * i + 1) y)
    (desc : Eqr orig s 0x40000 0x50000) (aux : Eqr orig s 0xa40000 0xb40000)
    (slab : ∀ k, 2 ≤ k → k < 2 ^ (u + 4) → Sub i k → i ≠ k → Slab u orig s k) :
    VmRun E s (pure ()) (priceVm u (2 * i).log2 tl + priceVm u (2 * i + 1).log2 tr + 30 * 12) fun t _ cost =>
      cost.cycles ≤ priceVm u (2 * i).log2 tl + priceVm u (2 * i + 1).log2 tr + 30 * 12 ∧
      cost.blocks = 0 ∧ cost.calls = 0 ∧ Frame u i s t ∧ Slot s t i ∧
      if l.twins || r.twins then t.pc = 0x673c#64 else
        t.pc = pcT 42 ∧ At t i ∧
        Placed t (l.pick x) (u + 3 - (2 * i).log2) (2 * i) ∧
        Placed t (r.pick y) (u + 3 - (2 * i + 1).log2) (2 * i + 1) := by
  have bound := (Guard.Grid.width hu hv).1
  have runL := L s ⟨a, pc, ix, desc, aux, fun k kl kh g =>
    slab k kl kh (g.upZ (e := 0) (by decide)) (by have := g.geZ; omega)⟩
  have hcomb := vmPure_bind
    (m₁ := priceVm u (2 * i).log2 tl) (m₂ := 30 * 6 + priceVm u (2 * i + 1).log2 tr + 30 * 6)
    (P := fun v c₁ => c₁.cycles ≤ priceVm u (2 * i).log2 tl ∧ Frame u (2 * i) s v ∧
      if l.twins then v.pc = 0x673c#64 else v.pc = pcT 42 ∧ At v (2 * i) ∧ Placed v (l.pick x) (u + 3 - (2 * i).log2) (2 * i))
    (Q := fun t cost => cost.cycles ≤ priceVm u (2 * i).log2 tl + priceVm u (2 * i + 1).log2 tr + 30 * 12 ∧
      Frame u i s t ∧ Slot s t i ∧
      if l.twins || r.twins then t.pc = 0x673c#64 else
        t.pc = pcT 42 ∧ At t i ∧
        Placed t (l.pick x) (u + 3 - (2 * i).log2) (2 * i) ∧
        Placed t (r.pick y) (u + 3 - (2 * i + 1).log2) (2 * i + 1))
    (runL.conseq le_rfl fun _ _ _ ⟨hcy, hbl, hcl, hfr, ho⟩ _ => ⟨⟨hcy, hfr, ho⟩, hbl, hcl⟩)
    fun v c₁ ⟨hcy1, fn1, out1⟩ _ _ _ => by
      have sn : Slot s v i := fn1.heap i (by omega) (by intro sub; have := sub.geZ; omega)
      cases eqL : l.twins
      · rw [eqL, if_neg (by decide)] at out1
        obtain ⟨w, rw', pw, aw, mw⟩ := step_back hc out1.1 (b := 0) (by decide) il (by omega) out1.2.1
        have fw := fn1.trans (Frame.same mw)
        have sy : Index w (2 * i + 1) y :=
          (fw.heap (2 * i + 1) (by omega) (fun g => Sub.neZ il g (Sub.reflZ _))).index iy
        have readyR : Ready u orig w (2 * i + 1) y := by
          refine ⟨aw, pw, sy, eqr_trans desc fw.desc, eqr_trans aux fw.aux, ?_⟩
          intro k kl kh g
          have := g.geZ
          exact eqr_trans (slab k kl kh (g.upZ (e := 1) (by decide)) (by omega))
            (fw.slab k kl kh (fun h => Sub.neZ il h g))
        have runR := VmRun.steps_then rw' (R w readyR)
        refine VmRun.then_steps_var (M := 6) runR fun z _ c₂ ⟨c₀, c', _, hc0c, hc0b, hc0cl, ⟨hcy2, hb2, hcl2, fn2, out2⟩, _, hc2Eq⟩ _ => ?_
        have f := (fw.up (e := 0) (by decide)).trans (fn2.up (by decide))
        have sm : Slot s z i :=
          (sn.trans ⟨fun _ _ _ => mw _, fun _ _ _ => mw _⟩).trans
            (fn2.heap i (by omega) (by intro sub; have := sub.geZ; omega))
        cases eqR : r.twins
        · rw [eqR, if_neg (by decide)] at out2
          obtain ⟨t, rt, pt, at', mt⟩ := step_back hc out2.1 (b := 1) (by decide) il (by omega) out2.2.1
          refine ⟨6, 6, t, le_rfl, rt, fun c_tail _ htc htb htcl => ?_⟩
          refine ⟨⟨?_, f.trans (Frame.same mt), sm.trans ⟨fun _ _ _ => mt _, fun _ _ _ => mt _⟩, ?_⟩, ?_, ?_⟩
          · rw [hc2Eq]; simp only [ExecCost.add]; omega
          · simp only [Bool.false_or, Bool.false_eq_true, if_false]
            refine ⟨pt, at', out1.2.2.move ?_, out2.2.2.move fun _ _ _ => ⟨fun _ _ _ => mt _, fun _ _ _ => mt _⟩⟩
            intro k hk g
            exact ⟨fun p lo hi => (mt _).trans (((fn2.heap k hk (Sub.neZ il g)).1 p lo hi).trans (mw _)),
              fun p lo hi => (mt _).trans (((fn2.heap k hk (Sub.neZ il g)).2 p lo hi).trans (mw _))⟩
          · rw [hc2Eq]; simp [ExecCost.add, hc0b, hb2, htb]
          · rw [hc2Eq]; simp [ExecCost.add, hc0cl, hcl2, htcl]
        · rw [eqR, if_pos rfl] at out2
          refine ⟨0, 0, z, Nat.zero_le _, SafeSteps.refl z, fun c_tail _ htc htb htcl => ?_⟩
          refine ⟨⟨?_, f, sm, out2⟩, ?_, ?_⟩
          · rw [hc2Eq]; simp only [ExecCost.add]; omega
          · rw [hc2Eq]; simp [ExecCost.add, hc0b, hb2, htb]
          · rw [hc2Eq]; simp [ExecCost.add, hc0cl, hcl2, htcl]
      · rw [eqL, if_pos rfl] at out1
        refine (VmRun.of_steps_val () (SafeSteps.refl v)).conseq (Nat.zero_le _) ?_
        rintro _ _ _ ⟨rfl, rfl, _, hcyc, hbl, hcl⟩ _
        exact ⟨⟨by simp only [ExecCost.add]; omega, fn1.up (e := 0) (by decide), sn,
          by simpa only [Bool.true_or, if_true] using out1⟩, hbl, hcl⟩
  exact hcomb.conseq (by omega) fun _ _ _ ⟨⟨hcy, hfr, hsl, ho⟩, hbl, hcl⟩ _ => ⟨hcy, hbl, hcl, hfr, hsl, ho⟩
private theorem check_tree_vm {hostIm guestIm : Image} {retPC enterPC : Word}
    (E : VmEngine hostIm guestIm retPC enterPC)
    (hsort : CodeAt hostIm 0x2ed8 CODE_sort) (hret : retPC &&& ~~~1#64 = retPC)
    {orig : MachineState} {u i j : Nat} {tr : Tr} {st : PSt}
    (hc : Code guestIm) (hu : 4 ≤ u) (hv : u ≤ 6) (desc : Descriptors u orig)
    (shape : Guard.Describes u i.log2 tr) (data : Route.StateAt u orig tr i st)
    (ev : Even tr st) (idx : Indexed st) (il : 2 ≤ i) (sel : j < st.es.length) :
    CheckVm E u orig tr i st j := by
  classical
  have bound := (Guard.Grid.width hu hv).1
  induction tr generalizing i j st with
  | tip cap =>
    cases st with
    | join => exact data.elim
    | tip es =>
      intro s a
      have hd : i.log2 = u + 3 := shape.1
      have ih : i < 2 ^ (u + 4) := (Nat.log2_lt (by omega)).mp (by omega)
      have hcap : (plan u).capacity i = cap := shape.2.1.symm
      have hr := row_step_vm E hsort hret hc hu hv desc il ih a data.1 data.2 (hcap.symm ▸ ev) sel (fun _ => by omega)
      have hbud : rowBudget u i.log2 ((plan u).capacity i) = priceVm u i.log2 (.tip cap) := by
        rw [hcap, rowBudget, priceVm, SFit.sortTree, SFit.sortNode, vmWork, if_pos (by omega)]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      refine hr.conseq (by omega) fun t _ c ⟨hcy, hbl, hcl, ⟨frame, _⟩, res⟩ _ => ?_
      refine ⟨by omega, hbl, hcl, frame, ?_⟩
      by_cases nd : (es.map PEnt.v).Nodup
      · rw [if_pos nd] at res
        simp only [PSt.twins, decide_eq_true nd, Bool.not_true, Bool.false_eq_true, if_false, PSt.pick]
        obtain ⟨wr, at', _, _, pt⟩ := res
        have hri0 : (record true j (es.getD j default)).ri = 0 := rfl
        rw [if_pos hri0] at pt
        exact ⟨pt, at', by omega, by omega, wr⟩
      · rw [if_neg nd] at res
        simpa [PSt.twins, nd] using res
  | join m cap l r hl hr =>
    cases st with
    | tip => exact data.elim
    | join es L R step qs =>
      intro s a
      have dl := Guard.Grid.depth shape.2.2.1
      have ilt : i < 2 ^ (u + 3) := (Nat.log2_lt (by omega)).mp dl
      have ih : i < 2 ^ (u + 4) := by rw [show u + 4 = u + 3 + 1 by omega, pow_succ]; omega
      have ih2 : 2 * i + 1 < 2 ^ (u + 4) := by rw [show u + 4 = u + 3 + 1 by omega, pow_succ]; omega
      have hcap : (plan u).capacity i = cap := shape.2.1.symm
      have lgL : (2 * i).log2 = i.log2 + 1 := Z.log2_kid (e := 0) (by omega) (by decide)
      have lgR : (2 * i + 1).log2 = i.log2 + 1 := Z.log2_kid (e := 1) (by omega) (by decide)
      have hcost : rowBudget u i.log2 ((plan u).capacity i) +
          (30 * 6 + (priceVm u (2 * i).log2 l + priceVm u (2 * i + 1).log2 r + 30 * 12)) =
          priceVm u i.log2 (.join m cap l r) := by
        rw [hcap, lgL, lgR]
        simp only [rowBudget, priceVm, SFit.sortTree, SFit.sortNode, vmWork,
          Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        split <;> omega
      have hrow := row_step_vm E hsort hret hc hu hv desc il ih a data.1 data.2.1
        (hcap.symm ▸ ev.1) sel (fun h => by cases h)
      have hcomb := vmPure_bind
        (m₁ := rowBudget u i.log2 ((plan u).capacity i))
        (m₂ := 30 * 6 + (priceVm u (2 * i).log2 l + priceVm u (2 * i + 1).log2 r + 30 * 12))
        (P := fun t c₁ => c₁.cycles ≤ rowBudget u i.log2 ((plan u).capacity i) ∧
          (Frame u i s t ∧ Other u i s t) ∧
          if (es.map PEnt.v).Nodup then RowExit t i j (u + 3 - i.log2) (es.getD j default) (record false j (es.getD j default))
          else t.pc = 0x673c#64)
        (Q := fun z cost => cost.cycles ≤ priceVm u i.log2 (.join m cap l r) ∧ Frame u i s z ∧
          if (PSt.join es L R step qs).twins then z.pc = 0x673c#64 else
            z.pc = pcT 42 ∧ At z i ∧ Placed z ((PSt.join es L R step qs).pick j) (u + 3 - i.log2) i)
        (hrow.conseq le_rfl fun _ _ _ ⟨hcy, hbl, hcl, hfo, hres⟩ _ => ⟨⟨hcy, hfo, hres⟩, hbl, hcl⟩)
        fun t c₁ ⟨hcy1, ⟨frame, other⟩, res⟩ _ _ _ => by
          by_cases nd : (es.map PEnt.v).Nodup
          · rw [if_pos nd] at res
            obtain ⟨wr, here, li, ri, pt⟩ := res
            let e := es.getD j default
            have ref := idx.2.1 e (getD_mem sel)
            have hriNe : (record false j e).ri ≠ 0 := by simp [record]
            rw [if_neg hriNe] at pt
            obtain ⟨w, pre, pw, aw, mem, xl, xr⟩ :=
              step_descend hc pt here (by omega) (l := e.li) (r := e.ri) li ri
            obtain ⟨fw, ow⟩ := frame.addRefs other hu hv il ih2 mem
            have wri : Written w i j (u + 3 - i.log2) e.v e.mid := by
              apply wr.move
              constructor
              · intro p p1 p2; unfold cell at p1 p2; apply mem
                rw [bv_ofNat_toNat_of_lt (by omega)]; simp [cell]; omega
              · intro p p1 p2; unfold midCell at p1 p2; apply mem
                rw [bv_ofNat_toNat_of_lt (by omega)]; simp [cell]; omega
            have lc := hl (by rw [lgL]; exact shape.2.2.1) data.2.2.2.2.1 ev.2.2.2.1 idx.2.2.1 (by omega) ref.1
            have rc := hr (by rw [lgR]; exact shape.2.2.2) data.2.2.2.2.2 ev.2.2.2.2 idx.2.2.2 (by omega) ref.2
            have hp := pair_step_vm E hc hu hv (by omega) ih2 lc rc pw aw xl xr
              (eqr_trans a.desc fw.desc) (eqr_trans a.aux fw.aux)
              (fun k kl kh g ne => eqr_trans (a.slab k kl kh g) (ow k kl kh ne))
            refine (VmRun.steps_then pre hp).conseq le_rfl ?_
            rintro z _ c₂ ⟨c₀, c', _, hc0c, hc0b, hc0cl, ⟨hcy2, hb2, hcl2, f, base, out⟩, _, hc2Eq⟩ _
            refine ⟨⟨by rw [hc2Eq]; simp only [ExecCost.add]; omega, fw.trans f, ?_⟩,
              by rw [hc2Eq]; simp [ExecCost.add, hc0b, hb2],
              by rw [hc2Eq]; simp [ExecCost.add, hc0cl, hcl2]⟩
            simp only [PSt.twins, decide_eq_true nd, Bool.not_true, Bool.false_or, PSt.pick]
            split at out <;> rename_i cond
            · rw [if_pos cond]; exact out
            · rw [if_neg cond]
              have hsubL : u + 3 - (2 * i).log2 = u + 3 - i.log2 - 1 := by rw [lgL]; omega
              have hsubR : u + 3 - (2 * i + 1).log2 = u + 3 - i.log2 - 1 := by rw [lgR]; omega
              rw [hsubL, hsubR] at out
              exact ⟨out.1, out.2.1, by omega, ⟨j, wri.move base⟩, out.2.2⟩
          · rw [if_neg nd] at res
            refine (VmRun.of_steps_val () (SafeSteps.refl t)).conseq (Nat.zero_le _) ?_
            rintro _ _ _ ⟨rfl, rfl, _, hcyc, hbl, hcl⟩ _
            exact ⟨⟨by simp only [ExecCost.add]; omega, frame, by simpa [PSt.twins, nd] using res⟩, hbl, hcl⟩
      exact hcomb.conseq (by omega) fun _ _ _ ⟨⟨hcy, hfr, ho⟩, hbl, hcl⟩ _ => ⟨hcy, hbl, hcl, hfr, ho⟩
end RvsTwinsImpl
theorem twins_run_vm {hostIm guestIm : Image} {retPC enterPC : Word}
    (E : VmEngine hostIm guestIm retPC enterPC) (hc : CodeAt guestIm 0x23f4 twinsCodeVm) :
    TwinsVmSpec E := by
  intro hsort hret u s a b x y hu hv hpc cand
  have code := RvsTwinsImpl.code_of hc
  obtain ⟨m, n, l, r, eq, sl, sr, evl, evr, idxl, idxr⟩ := cand.rows
  have shape := Guard.describes_fts hu
  rw [eq] at shape
  have bound := (Guard.Grid.width hu hv).1
  obtain ⟨u0, r0, p0, a0, ix, iy, m0⟩ := RvsTwinsImpl.step_init code hpc cand.xl cand.xr
  have clear : MemEqOutside twinWrites s u0 :=
    RvsTwinsImpl.extend_range m0 fun _ hr => by
      rw [List.mem_singleton.mp hr]
      exact ⟨(0x50000, 0x78000), by simp [twinWrites], by decide, by decide⟩
  have desc0 : Eqr s u0 0x40000 0x50000 := fun p p1 p2 =>
    m0 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp; omega)
  have aux0 : Eqr s u0 0xa40000 0xb40000 := fun p p1 p2 =>
    m0 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp; omega)
  have slab0 (k : Nat) (kl : 2 ≤ k) (kh : k < 2 ^ (u + 4)) : RvsTwinsImpl.Slab u s u0 k := by
    obtain ⟨_, lo, hi, _, _⟩ := RvsTwinsImpl.plan_room hu hv kl kh
    exact fun p p1 p2 => m0 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp; omega)
  have hlg2 : (2 : Nat).log2 = 1 := by decide
  have hlg3 : (3 : Nat).log2 = 1 := by decide
  have L := RvsTwinsImpl.check_tree_vm E hsort hret code hu hv cand.desc (hlg2.symm ▸ shape.2.2.1) sl evl idxl (by decide) cand.left
  have R := RvsTwinsImpl.check_tree_vm E hsort hret code hu hv cand.desc (hlg3.symm ▸ shape.2.2.2) sr evr idxr (by decide) cand.right
  have ih2 : 2 * 1 + 1 < 2 ^ (u + 4) := by
    have : 16 ≤ 2 ^ u := Nat.pow_le_pow_right (by decide : 0 < 2) hu
    rw [pow_add]; omega
  have hpair := VmRun.steps_then r0 (RvsTwinsImpl.pair_step_vm E code hu hv le_rfl ih2 L R p0 a0 ix iy desc0 aux0
    (fun k kl kh _ _ => slab0 k kl kh))
  have hwork := RvsTwinsImpl.vmWork_fts u hu hv m n l r eq
  have hbudget : 30 * 5 + (RvsTwinsImpl.priceVm u (2 * 1).log2 l + RvsTwinsImpl.priceVm u (2 * 1 + 1).log2 r + 30 * 12) + 30 * 3 ≤
      SFit.sortBelow false (ftsShape u) + 25000000 := by
    rw [show (2 * 1 : Nat) = 2 from rfl, show (2 * 1 + 1 : Nat) = 3 from rfl, hlg2, hlg3,
      eq, SFit.sortBelow, RvsTwinsImpl.priceVm, RvsTwinsImpl.priceVm]
    omega
  have hfin := VmRun.then_steps_var (M := 3)
    (Q := fun g' _ cost =>
      cost.cycles ≤ SFit.sortBelow false (ftsShape u) + 25000000 ∧
      cost.blocks = 0 ∧ cost.calls = 0 ∧ MemEqOutside twinWrites s g' ∧
      if a.twins || b.twins then g'.pc = 0x673c#64 else
        g'.pc = 0x6694#64 ∧ VTAt g' 0x60000 (a.pick x) 2 ∧ VTAt g' 0x60000 (b.pick y) 3 ∧
        MidAt g' (a.pick x) (u + 2) 2 ∧ MidAt g' (b.pick y) (u + 2) 3)
    hpair fun w _ c ⟨c₀, c', _, hc0c, hc0b, hc0cl, ⟨hcy1, hb1, hcl1, fw, _, out⟩, _, hcEq⟩ _ => by
    split at out
    · rename_i hbad
      refine ⟨0, 0, w, Nat.zero_le _, SafeSteps.refl w, fun c_tail _ htc htb htcl => ?_⟩
      refine ⟨by rw [hcEq]; simp only [ExecCost.add]; omega,
        by rw [hcEq]; simp [ExecCost.add, hc0b, hb1, htb],
        by rw [hcEq]; simp [ExecCost.add, hc0cl, hcl1, htcl],
        clear.trans fw.mem, ?_⟩
      rw [if_pos hbad]; exact out
    · rename_i hok
      obtain ⟨t, rW, pt, mt⟩ := RvsTwinsImpl.step_win code out.1 out.2.1
      have pl := (out.2.2.1.move fun _ _ _ => ⟨fun _ _ _ => mt _, fun _ _ _ => mt _⟩).output
      have pr := (out.2.2.2.move fun _ _ _ => ⟨fun _ _ _ => mt _, fun _ _ _ => mt _⟩).output
      rw [show (2 * 1 : Nat) = 2 from rfl, hlg2, show u + 3 - 1 = u + 2 by omega] at pl
      rw [show (2 * 1 + 1 : Nat) = 3 from rfl, hlg3, show u + 3 - 1 = u + 2 by omega] at pr
      refine ⟨3, 3, t, le_rfl, rW, fun c_tail _ htc htb htcl => ?_⟩
      refine ⟨by rw [hcEq]; simp only [ExecCost.add]; omega,
        by rw [hcEq]; simp [ExecCost.add, hc0b, hb1, htb],
        by rw [hcEq]; simp [ExecCost.add, hc0cl, hcl1, htcl],
        (clear.trans fw.mem).trans fun p _ => mt p, ?_⟩
      rw [if_neg hok]
      exact ⟨pt, pl.1, pr.1, pl.2, pr.2⟩
  exact hfin.conseq hbudget (fun _ _ _ h' _ => h')
end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final
end
section
namespace ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795 (Node nodeLo0 nodeLo1 nodeHiBit)
open ShrincsGolfCandidate.S2769.Machine.SignVmSafe
open Sr Sr.Packed Sr.UO Sr.UO.Guard.Grid
open Ntt.Pass (w)
open Starts (Parts)
set_option maxRecDepth 8000
def pathsCode : List (BitVec 32) := [
  0x000012b7#32, --  0: lui   t0, 0x1
  0x1182b303#32, --  1: ld    t1, 0x118(t0)       -- uLog
  0x00531313#32, --  2: slli  t1, t1, 5           -- 32 * uLog
  0x000039b7#32, --  3: lui   s3, 0x3
  0x0a098993#32, --  4: addi  s3, s3, 0x0a0       -- mnodeA 0
  0x006989b3#32, --  5: add   s3, s3, t1          -- mnodeA uLog
  0x0602b823#32, --  6: sd    x0, 0x070(t0)       -- ctr 0 = 0
  0x0602bc23#32, --  7: sd    x0, 0x078(t0)       -- ctr 1 = 0
  0x0802b023#32, --  8: sd    x0, 0x080(t0)       -- ctr 2 = 0
  0x0802b423#32, --  9: sd    x0, 0x088(t0)       -- ctr 3 = 0
  0x0a028413#32, -- 10: addi  s0, t0, 0x0a0       -- remSlot 0
  0x00002a37#32, -- 11: lui   s4, 0x2
  0xa20a0a13#32, -- 12: addi  s4, s4, -0x5e0      -- nonceDst 0 = 0x1a20
  0x00028b13#32, -- 13: addi  s6, t0, 0           -- 0x1000
  0x0001abb7#32, -- 14: lui   s7, 0x1a            -- 0x1a000
  0x048bb483#32, -- 15: ld    s1, 0x048(s7)       -- recordAt 0 k0
  0x000202b7#32, -- 16: lui   t0, 0x20
  0x405484b3#32, -- 17: sub   s1, s1, t0          -- heap 0 k0
  0x0e8b3903#32, -- 18: ld    s2, 0x0e8(s6)       -- lf0
  0x20090913#32, -- 19: addi  s2, s2, 512         -- lfN 0 lf0
  0x0000b6b7#32, -- 20: lui   a3, 0xb
  0x7e068693#32, -- 21: addi  a3, a3, 2016        -- htCarryT 0 = 47072
  0x08c00aef#32, -- 22: jal   s5, +140            -- call open_path_sub
  0x050bb483#32, -- 23: ld    s1, 0x050(s7)       -- recordAt 1 k1
  0x000182b7#32, -- 24: lui   t0, 0x18
  0x10028293#32, -- 25: addi  t0, t0, 0x100
  0x405484b3#32, -- 26: sub   s1, s1, t0          -- heap 1 k1
  0x0f0b3283#32, -- 27: ld    t0, 0x0f0(s6)       -- lf1
  0x3c02b313#32, -- 28: sltiu t1, t0, 960
  0x40600333#32, -- 29: sub   t1, x0, t1
  0x3e037313#32, -- 30: andi  t1, t1, 992
  0x02028913#32, -- 31: addi  s2, t0, 32
  0x00690933#32, -- 32: add   s2, s2, t1          -- lfN 1 lf1
  0x0000e6b7#32, -- 33: lui   a3, 0xe
  0xdb768693#32, -- 34: addi  a3, a3, -585        -- htCarryT 1 = 56759
  0x05800aef#32, -- 35: jal   s5, +88             -- call open_path_sub
  0x058bb483#32, -- 36: ld    s1, 0x058(s7)       -- recordAt 2 k2
  0x000082b7#32, -- 37: lui   t0, 0x8
  0x20028293#32, -- 38: addi  t0, t0, 0x200
  0x405484b3#32, -- 39: sub   s1, s1, t0          -- heap 2 k2
  0x0f8b3903#32, -- 40: ld    s2, 0x0f8(s6)       -- lf2
  0x20090913#32, -- 41: addi  s2, s2, 512         -- lfN 2 lf2
  0x0000b6b7#32, -- 42: lui   a3, 0xb
  0x7e068693#32, -- 43: addi  a3, a3, 2016        -- htCarryT 2 = 47072
  0x03400aef#32, -- 44: jal   s5, +52             -- call open_path_sub
  0x000204b7#32, -- 45: lui   s1, 0x20            -- heap 3 = 0x20000
  0x100b3283#32, -- 46: ld    t0, 0x100(s6)       -- lf3
  0x1382b313#32, -- 47: sltiu t1, t0, 312
  0x40600333#32, -- 48: sub   t1, x0, t1
  0x19c37313#32, -- 49: andi  t1, t1, 412
  0x06428913#32, -- 50: addi  s2, t0, 100
  0x00690933#32, -- 51: add   s2, s2, t1          -- lfN 3 lf3
  0x0000d6b7#32, -- 52: lui   a3, 0xd
  0x76368693#32, -- 53: addi  a3, a3, 1891        -- htCarryT 3 = 55139
  0x00c00aef#32, -- 54: jal   s5, +12             -- call open_path_sub
  0x000022b7#32, -- 55: lui x5, 0x2
  0xd8828067#32, -- 56: jalr x0, x5, -632 (0x1d88)
  0x00591293#32, -- 57: slli  t0, s2, 5
  0x005482b3#32, -- 58: add   t0, s1, t0
  0x0182b303#32, -- 59: ld    t1, 24(t0)          -- nonce
  0x006a3023#32, -- 60: sd    t1, 0(s4)           -- store nonce
  0x008a0a13#32, -- 61: addi  s4, s4, 8           -- nonceDst += 8
  0x00194293#32, -- 62: xori  t0, s2, 1
  0x00529293#32, -- 63: slli  t0, t0, 5
  0x005482b3#32, -- 64: add   t0, s1, t0
  0x0002b503#32, -- 65: ld    a0, 0(t0)           -- sib0 lo0
  0x0082b583#32, -- 66: ld    a1, 8(t0)           -- sib0 lo1
  0x0102b603#32, -- 67: ld    a2, 16(t0)          -- sib0 hiBit
  0x000022b7#32, -- 68: lui   t0, 0x2
  0xf8828293#32, -- 69: addi  t0, t0, -120        -- 0x1f88 (carryCode)
  0x000280e7#32, -- 70: jalr  ra, t0, 0           -- call carryCode
  0x00a43023#32, -- 71: sd    a0, 0(s0)           -- Carry.putRem[0]
  0x00b43423#32, -- 72: sd    a1, 8(s0)           -- Carry.putRem[1]
  0x01040413#32, -- 73: addi  s0, s0, 16          -- remSlot += 16
  0x00195913#32, -- 74: srli  s2, s2, 1           -- cur = e >> 1
  0x00100393#32, -- 75: addi  t2, x0, 1           -- sentinel = 1
  0x00194293#32, -- 76: xori  t0, s2, 1           -- path_loop: cur ^ 1
  0x00529293#32, -- 77: slli  t0, t0, 5
  0x005482b3#32, -- 78: add   t0, s1, t0
  0x0002b503#32, -- 79: ld    a0, 0(t0)
  0x0082b583#32, -- 80: ld    a1, 8(t0)
  0x0102b603#32, -- 81: ld    a2, 16(t0)
  0x00a9b023#32, -- 82: sd    a0, 0(s3)
  0x00b9b423#32, -- 83: sd    a1, 8(s3)
  0x00c9b823#32, -- 84: sd    a2, 16(s3)
  0x02098993#32, -- 85: addi  s3, s3, 32          -- dst += 32
  0x00195913#32, -- 86: srli  s2, s2, 1           -- cur >>= 1
  0xfc791ae3#32, -- 87: bne   s2, t2, -44         -- loop while cur != 1
  0x000a8067#32  -- 88: jalr  x0, s5, 0           -- return via s5
]
theorem paths_fits : pathsCode.length ≤ 89 := by decide
namespace RvsPathsP
theorem paths_len : pathsCode.length = 89 := rfl
abbrev pcP (i : Nat) : Word := 0x1c24#64 + w (4 * i)
abbrev cutP (i n : Nat) := (pathsCode.drop i).take n
theorem code_sub {im : Image} (hc : CodeAt im 0x1c24 pathsCode) (i k : Nat)
    (hk : i + k ≤ 89 := by decide) : CodeAt im (pcP i) (cutP i k) :=
  CodeAt.sub hc i k (by rw [paths_len]; exact hk)
theorem code_putRem {im : Image} (hc : CodeAt im 0x1c24 pathsCode) :
    CodeAt im (pcP 71) Carry.putRem := by
  have heq : cutP 71 2 = Carry.putRem := rfl
  rw [← heq]
  exact code_sub hc 71 2
macro "pblk " n:ident i:num k:num : command =>
  `(shrincs_block $n := symRun {} (cutP $i $k) (pcP $i) $k)
pblk blkPro      0  15
pblk blkL0      15   8
pblk blkL1      23  13
pblk blkL2      36   9
pblk blkL3      45  10
pblk blkEpi     55   2
pblk blkNonce   57   5
pblk blkSib0    62   9
pblk blkPost    73   3
pblk blkLoop    76  12
pblk blkRet     88   1
private theorem step_blk {im : Image} {i k f : Nat} {r : Result}
    (hr : symRun {} (cutP i k) (pcP i) f = some r)
    (hc : CodeAt im 0x1c24 pathsCode) (hk : i + k ≤ 89 := by decide)
    {s : MachineState} (hp : s.pc = pcP i) (ho : obligsSafe r s)
    (hcs : symRunConstSafe {} (cutP i k) (pcP i) f SymState.init = true := by decide) :
    SafeSteps im s r.steps r.cycles (r.toState s) :=
  symRun_safe_sound hr (code_sub hc i k hk) s hp ho hcs
private theorem safe8 {a : Nat} (h8 : a % 8 = 0) (hhi : a + 8 ≤ VM_LO) :
    safeAccessValid (w a) 8 = true :=
  safeAccessValid_of_align8 h8 (by unfold VM_LO MEMORY_BYTES at *; omega) (Or.inl (by unfold VM_LO at *; omega))
private theorem sh5 : (5#64 : Word).toNat % 64 = 5 := rfl
private theorem sh1 : (1#64 : Word).toNat % 64 = 1 := rfl
private theorem bv_xor1 {n : Nat} (hn : n < 2 ^ 16) : w n ^^^ 1#64 = w (n ^^^ 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_xor, w, w, bv_ofNat_toNat_of_lt (by omega),
    bv_ofNat_toNat_of_lt (lt_trans (Nat.xor_lt_two_pow hn (by decide)) (by decide))]
  rfl
private theorem bv_ne_of_lt {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) :
    w a ≠ w b := by
  intro heq
  have := congrArg BitVec.toNat heq
  rw [w, w, bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at this
  exact h this
private theorem lfN_bounds {l lf : Nat} (hl : l < 4) (hlf : lf < htN l) :
    2 ^ pathLen l lf ≤ HtS.lfN l lf ∧ HtS.lfN l lf < 2 ^ (pathLen l lf + 1) ∧
    8 ≤ pathLen l lf ∧ pathLen l lf ≤ htHeight l := by
  unfold HtS.lfN pathLen shallow leafIdx
  interval_cases l <;> simp only [htN, htDeep, htHeight] at hlf ⊢ <;>
    split_ifs <;> omega
private theorem div_pow_range {e n m : Nat}
    (hlo : 2 ^ n ≤ e) (hhi : e < 2 ^ (n + 1)) (hm : m ≤ n) :
    2 ^ (n - m) ≤ e / 2 ^ m ∧ e / 2 ^ m < 2 ^ (n - m + 1) := by
  have h1 : 2 ^ m * 2 ^ (n - m) = 2 ^ n := by rw [← pow_add]; congr 1; omega
  have h2 : 2 ^ m * 2 ^ (n - m + 1) = 2 ^ (n + 1) := by rw [← pow_add]; congr 1; omega
  have hp : 0 < 2 ^ m := Nat.pow_pos (by decide)
  constructor
  · exact (Nat.le_div_iff_mul_le hp).mpr (by rw [Nat.mul_comm, h1]; exact hlo)
  · exact (Nat.div_lt_iff_lt_mul hp).mpr (by rw [Nat.mul_comm, h2]; exact hhi)
private theorem div_pow_eq_one_iff {e n m : Nat}
    (hlo : 2 ^ n ≤ e) (hhi : e < 2 ^ (n + 1)) (hm : m ≤ n) :
    e / 2 ^ m = 1 ↔ m = n := by
  obtain ⟨a, b⟩ := div_pow_range hlo hhi hm
  constructor
  · intro heq
    by_contra hne
    have hge : 1 ≤ n - m := by omega
    have h2 : 2 ≤ 2 ^ (n - m) := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ (n - m) := Nat.pow_le_pow_right (by decide) hge
    omega
  · intro heq; subst heq; simp only [Nat.sub_self, pow_zero, Nat.zero_add, pow_one] at a b; omega
private theorem laySlot_facts (p : HTPos) :
    laySlot p 0 = p.uLog ∧
    laySlot p 0 + (pathLen 0 (p.leafAt 0) - 1) = laySlot p 1 ∧
    laySlot p 1 + (pathLen 1 (p.leafAt 1) - 1) = laySlot p 2 ∧
    laySlot p 2 + (pathLen 2 (p.leafAt 2) - 1) = laySlot p 3 ∧
    laySlot p 3 + (pathLen 3 (p.leafAt 3) - 1) = 37 ∧
    p.uLog ≤ laySlot p 1 ∧ laySlot p 1 ≤ laySlot p 2 ∧ laySlot p 2 ≤ laySlot p 3 ∧
    laySlot p 3 ≤ 37 := by
  have h0 : shallow 0 p.lf0.val = 0 := if_neg (Nat.not_le.mpr p.lf0.isLt)
  have h2 : shallow 2 p.lf2.val = 0 := if_neg (Nat.not_le.mpr p.lf2.isLt)
  have s1 : shallow 1 p.lf1.val = 0 ∨ shallow 1 p.lf1.val = 1 := by
    unfold shallow; split <;> simp
  have s3 : shallow 3 p.lf3.val = 0 ∨ shallow 3 p.lf3.val = 1 := by
    unfold shallow; split <;> simp
  simp only [laySlot, layLen, pathLen, HTPos.leafAt, HTPos.uLog, HTPos.sh, htHeight, h0, h2]
  rcases s1 with h1 | h1 <;> rcases s3 with h3 | h3 <;> rw [h1, h3] <;> decide
private theorem lfN_l0 {lf : Nat} (hlf : lf < htN 0) :
    w lf + 512#64 = w (HtS.lfN 0 lf) := by
  have hs : shallow 0 lf = 0 := if_neg (Nat.not_le.mpr hlf)
  have hi : leafIdx 0 lf = lf := if_neg (Nat.not_le.mpr hlf)
  rw [HtS.lfN, hs, hi, show htHeight 0 - 0 = 9 from rfl, show 2 ^ 9 = 512 from rfl,
    show (512#64 : Word) = w 512 from rfl, w, w, w, bv_ofNat_add, Nat.add_comm]
private theorem lfN_l2 {lf : Nat} (hlf : lf < htN 2) :
    w lf + 512#64 = w (HtS.lfN 2 lf) := by
  have hs : shallow 2 lf = 0 := if_neg (Nat.not_le.mpr hlf)
  have hi : leafIdx 2 lf = lf := if_neg (Nat.not_le.mpr hlf)
  rw [HtS.lfN, hs, hi, show htHeight 2 - 0 = 9 from rfl, show 2 ^ 9 = 512 from rfl,
    show (512#64 : Word) = w 512 from rfl, w, w, w, bv_ofNat_add, Nat.add_comm]
private theorem lfN_l1 {lf : Nat} (hlf : lf < htN 1) :
    w lf + 32#64 + ((0#64 - if (w lf).ult 960#64 then 1#64 else 0#64) &&& 992#64) =
      w (HtS.lfN 1 lf) := by
  change lf < 992 at hlf
  have hult : (w lf).ult 960#64 = decide (lf < 960) := by
    rw [BitVec.ult, w, bv_ofNat_toNat_of_lt (by omega)]; rfl
  rw [hult]
  unfold HtS.lfN shallow leafIdx
  simp only [htDeep, htHeight]
  by_cases h : lf < 960
  · rw [decide_eq_true h, if_pos rfl, if_neg (by omega), if_neg (by omega),
      show ((0#64 - 1#64 : Word) &&& 992#64) = w 992 from rfl,
      show (32#64 : Word) = w 32 from rfl, w, w, w, w, bv_ofNat_add, bv_ofNat_add]
    congr 1; omega
  · rw [decide_eq_false h, if_neg Bool.false_ne_true, if_pos (by omega), if_pos (by omega),
      show ((0#64 - 0#64 : Word) &&& 992#64) = 0#64 from rfl, BitVec.add_zero,
      show (32#64 : Word) = w 32 from rfl, w, w, w, bv_ofNat_add]
    congr 1; omega
private theorem lfN_l3 {lf : Nat} (hlf : lf < htN 3) :
    w lf + 100#64 + ((0#64 - if (w lf).ult 312#64 then 1#64 else 0#64) &&& 412#64) =
      w (HtS.lfN 3 lf) := by
  change lf < 412 at hlf
  have hult : (w lf).ult 312#64 = decide (lf < 312) := by
    rw [BitVec.ult, w, bv_ofNat_toNat_of_lt (by omega)]; rfl
  rw [hult]
  unfold HtS.lfN shallow leafIdx
  simp only [htDeep, htHeight]
  by_cases h : lf < 312
  · rw [decide_eq_true h, if_pos rfl, if_neg (by omega), if_neg (by omega),
      show ((0#64 - 1#64 : Word) &&& 412#64) = w 412 from rfl,
      show (100#64 : Word) = w 100 from rfl, w, w, w, w, bv_ofNat_add, bv_ofNat_add]
    congr 1; omega
  · rw [decide_eq_false h, if_neg Bool.false_ne_true, if_pos (by omega), if_pos (by omega),
      show ((0#64 - 0#64 : Word) &&& 412#64) = 0#64 from rfl, BitVec.add_zero,
      show (100#64 : Word) = w 100 from rfl, w, w, w, bv_ofNat_add]
    congr 1; omega
private def HeapRoom (heap l : Nat) : Prop :=
  0x20000 ≤ heap ∧ heap % 8 = 0 ∧ heap + 32 * 2 ^ (htHeight l + 1) ≤ VM_LO
private theorem heap3_room : HeapRoom 0x20000 3 := by
  unfold HeapRoom htHeight VM_LO; decide
private theorem heap_retry_room {l k : Nat} (hl : l < 3) (hk : k < 26) :
    HeapRoom (Retry.heap l k) l := by
  unfold HeapRoom Retry.heap Retry.base SFit.retry VM_LO
  interval_cases l <;> simp only [htHeight, ite_true, ite_false, Nat.reduceEqDiff] <;> omega
private theorem heap_sub0 {k : Nat} (hk : k < 26) :
    w (Retry.recordAt 0 k) + (18446744073709420544#64 : Word) = w (Retry.heap 0 k) := by
  have hneg : (18446744073709420544#64 : Word) = -w 0x20000 := rfl
  rw [hneg, ← BitVec.sub_eq_add_neg, w, w, w]
  unfold Retry.recordAt Retry.heap Retry.base SFit.retry
  simp only [ite_true]
  exact (bv_ofNat_sub (by omega) (by omega)).trans (congrArg (BitVec.ofNat 64) (by omega))
private theorem heap_sub1 {k : Nat} (hk : k < 26) :
    w (Retry.recordAt 1 k) + (18446744073709453056#64 : Word) = w (Retry.heap 1 k) := by
  have hneg : (18446744073709453056#64 : Word) = -w 0x18100 := rfl
  rw [hneg, ← BitVec.sub_eq_add_neg, w, w, w]
  unfold Retry.recordAt Retry.heap Retry.base SFit.retry
  simp only [ite_true, ite_false, Nat.reduceEqDiff]
  exact (bv_ofNat_sub (by omega) (by omega)).trans (congrArg (BitVec.ofNat 64) (by omega))
private theorem heap_sub2 {k : Nat} (hk : k < 26) :
    w (Retry.recordAt 2 k) + (18446744073709518336#64 : Word) = w (Retry.heap 2 k) := by
  have hneg : (18446744073709518336#64 : Word) = -w 0x8200 := rfl
  rw [hneg, ← BitVec.sub_eq_add_neg, w, w, w]
  unfold Retry.recordAt Retry.heap Retry.base SFit.retry
  simp only [ite_false, Nat.reduceEqDiff]
  exact (bv_ofNat_sub (by omega) (by omega)).trans (congrArg (BitVec.ofNat 64) (by omega))
private theorem pathAt_of_pair {s : MachineState} (p : HTPos) {l heap : Nat} {q : VT × VT}
    (hl : l < 4) (hp : PairAt s (w heap) (htShape l) q) :
    HtS.PathAt s (w heap) (HtS.lfN l (p.leafAt l)) (pathLen l (p.leafAt l))
      (authPath l (p.leafAt l) q) := by
  have hlf := HtS.leaf_bound p hl
  obtain ⟨he, hw, hlen⟩ := HtS.route_ok l hl _ hlf
  obtain ⟨_, _, h8, _⟩ := lfN_bounds hl hlf
  have hne : leafRoute l (p.leafAt l) ≠ [] := by
    intro h; rw [h] at hlen; simp at hlen; omega
  have H := HtS.open_at hp he hne
  rwa [hw, hlen] at H
private theorem pathAt_frame {s t : MachineState} {heap e n : Nat} {o : List Node × Nat}
    {rs : List (Nat × Nat)} (hm : MemEqOutside rs s t)
    (hlo : 0x20000 ≤ heap) (hhi : heap + 32 * 2 ^ (n + 1) ≤ VM_LO)
    (he : e < 2 ^ (n + 1)) (hfree : ∀ r ∈ rs, r.2 ≤ 0x20000 ∨ VM_LO ≤ r.1)
    (hp : HtS.PathAt s (w heap) e n o) : HtS.PathAt t (w heap) e n o := by
  have keep (off : Nat) (hoff : off + 8 ≤ 32 * 2 ^ (n + 1)) :
      t.getMem (w heap + w off) = s.getMem (w heap + w off) := by
    rw [w, w, bv_ofNat_add]
    apply hm
    intro r hr
    rw [bv_ofNat_toNat_of_lt (by unfold VM_LO at hhi; omega)]
    have := hfree r hr; omega
  refine ⟨hp.len, hp.mer, fun j hj => ?_, ?_⟩
  · have hdiv : e / 2 ^ j < 2 ^ (n + 1) := lt_of_le_of_lt (Nat.div_le_self _ _) he
    have hxor : e / 2 ^ j ^^^ 1 < 2 ^ (n + 1) :=
      Nat.xor_lt_two_pow hdiv (Nat.one_lt_two_pow (by omega))
    have hsib := hp.sib j hj
    refine ⟨(keep _ (by omega)).trans hsib.1, ?_, ?_⟩
    · have := keep (32 * (e / 2 ^ j ^^^ 1) + 8) (by omega)
      rw [show w (32 * (e / 2 ^ j ^^^ 1) + 8) = w (32 * (e / 2 ^ j ^^^ 1)) + 8#64 from
        (bv_ofNat_add _ 8).symm, ← BitVec.add_assoc] at this
      exact this.trans hsib.2.1
    · have := keep (32 * (e / 2 ^ j ^^^ 1) + 16) (by omega)
      rw [show w (32 * (e / 2 ^ j ^^^ 1) + 16) = w (32 * (e / 2 ^ j ^^^ 1)) + 16#64 from
        (bv_ofNat_add _ 16).symm, ← BitVec.add_assoc] at this
      exact this.trans hsib.2.2
  · exact (keep (32 * e + 24) (by omega)).trans hp.non
private theorem loop_step {im : Image} (hc : CodeAt im 0x1c24 pathsCode)
    {s : MachineState} {heap e n j slot : Nat} {o : List Node × Nat}
    (hroom : 0x20000 ≤ heap ∧ heap % 8 = 0 ∧ heap + 32 * 2 ^ (n + 1) ≤ VM_LO)
    (helo : 2 ^ n ≤ e) (hehi : e < 2 ^ (n + 1)) (hn : n ≤ 10)
    (hj : j + 1 < n) (hslot : slot < 37)
    (hpath : HtS.PathAt s (w heap) e n o)
    (hp : s.pc = pcP 76) (h7 : s.getReg .x7 = 1#64) (h9 : s.getReg .x9 = w heap)
    (h18 : s.getReg .x18 = w (e / 2 ^ (j + 1))) (h19 : s.getReg .x19 = w (mnodeA slot)) :
    ∃ u, SafeSteps im s 12 12 u ∧
      u.pc = (if j + 2 = n then pcP 88 else pcP 76) ∧
      u.getReg .x18 = w (e / 2 ^ (j + 2)) ∧
      u.getReg .x19 = w (mnodeA (slot + 1)) ∧
      RegsPreserved [.x5, .x10, .x11, .x12, .x18, .x19] s u ∧
      NodeAt u (w (mnodeA slot)) (o.1.getD (j + 1) 0) ∧
      MemEqOutside [(mnodeA slot, mnodeA (slot + 1))] s u := by
  have hpow : 2 ^ (n + 1) ≤ 2048 :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : n + 1 ≤ 11)).trans (by decide)
  have hcur_lt : e / 2 ^ (j + 1) < 2 ^ (n + 1) := lt_of_le_of_lt (Nat.div_le_self _ _) hehi
  have hxor_lt : e / 2 ^ (j + 1) ^^^ 1 < 2 ^ (n + 1) :=
    Nat.xor_lt_two_pow hcur_lt (Nat.one_lt_two_pow (by omega))
  have hsrc : w heap + ((w (e / 2 ^ (j + 1)) ^^^ 1#64) <<< 5) =
      w (heap + 32 * (e / 2 ^ (j + 1) ^^^ 1)) := by
    rw [bv_xor1 (by omega), w, bv_shl_ofNat_eq _ 5 (by decide) (by omega),
      show (2 : Nat) ^ 5 = 32 from rfl, Nat.mul_comm, bv_ofNat_add]
  have hsrc_split : w (heap + 32 * (e / 2 ^ (j + 1) ^^^ 1)) =
      w heap + w (32 * (e / 2 ^ (j + 1) ^^^ 1)) := (bv_ofNat_add _ _).symm
  have hsr : w (e / 2 ^ (j + 1)) >>> 1 = w (e / 2 ^ (j + 2)) := by
    rw [w, bv_shr_ofNat_eq _ 1 (by omega), Nat.div_div_eq_div_mul, ← pow_add]
  have hdst_next : w (mnodeA slot) + 32#64 = w (mnodeA (slot + 1)) := by
    rw [show (32#64 : Word) = w 32 from rfl, w, w, bv_ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by unfold mnodeA; omega)
  have hma_lt : mnodeA slot + 32 ≤ 0x3540 := by unfold mnodeA; omega
  have hmem_hi : heap + 32 * (e / 2 ^ (j + 1) ^^^ 1) + 24 ≤ VM_LO := by omega
  have hob : obligsSafe blkLoop.res s := by
    simp only [obligsSafe, blkLoop.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval,
      BinOp.eval, h9, h18, h19, sh5, hsrc, BitVec.add_zero]
    rw [show (8#64 : Word) = w 8 from rfl, show (16#64 : Word) = w 16 from rfl,
      w, w, bv_ofNat_add, bv_ofNat_add, bv_ofNat_add, bv_ofNat_add]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply safe8 <;>
      unfold mnodeA VM_LO at * <;> omega
  have hst := step_blk blkLoop hc (by decide) hp hob
  set u := blkLoop.res.toState s
  have hpc : u.pc = if j + 2 = n then pcP 88 else pcP 76 := by
    have h1 : (w (e / 2 ^ (j + 2)) = 1#64) ↔ (j + 2 = n) := by
      have hdiv : e / 2 ^ (j + 2) < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
      have hbv : (w (e / 2 ^ (j + 2)) = 1#64) ↔ (e / 2 ^ (j + 2) = 1) := by
        rw [← BitVec.toNat_inj, w, bv_ofNat_toNat_of_lt hdiv]; rfl
      exact hbv.trans (div_pow_eq_one_iff helo hehi (by omega))
    simp only [u, Result.toState_pc, blkLoop.res, E.eval, BinOp.eval, CmpOp.eval,
      h7, h18, sh1, hsr, bne_iff_ne, ne_eq, h1]
    by_cases heq : j + 2 = n
    · rw [if_pos heq, if_neg (by omega)]; decide
    · rw [if_neg heq, if_pos heq]; decide
  have hsib := hpath.sib (j + 1) hj
  have hne01 : w (mnodeA slot) ≠ w (mnodeA slot) + 8#64 := by
    rw [show (8#64 : Word) = w 8 from rfl, w, bv_ofNat_add]; exact bv_ne_of_lt (by omega) (by omega) (by omega)
  have hne02 : w (mnodeA slot) ≠ w (mnodeA slot) + 16#64 := by
    rw [show (16#64 : Word) = w 16 from rfl, w, bv_ofNat_add]; exact bv_ne_of_lt (by omega) (by omega) (by omega)
  have hne12 : w (mnodeA slot) + 8#64 ≠ w (mnodeA slot) + 16#64 := by
    rw [show (8#64 : Word) = w 8 from rfl, show (16#64 : Word) = w 16 from rfl, w, bv_ofNat_add, bv_ofNat_add]
    exact bv_ne_of_lt (by omega) (by omega) (by omega)
  have hnode : NodeAt u (w (mnodeA slot)) (o.1.getD (j + 1) 0) := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [u, Result.toState_getMem, blkLoop.res, memEval, Addr.eval, E.eval, BinOp.eval,
        h9, h18, h19, sh5, hsrc, BitVec.add_zero, hne01, hne02, if_false, if_true, hsrc_split]
      exact hsib.1
    · simp only [u, Result.toState_getMem, blkLoop.res, memEval, Addr.eval, E.eval, BinOp.eval,
        h9, h18, h19, sh5, hsrc, BitVec.add_zero, hne12, if_false, if_true, hsrc_split]
      exact hsib.2.1
    · simp only [u, Result.toState_getMem, blkLoop.res, memEval, Addr.eval, E.eval, BinOp.eval,
        h9, h18, h19, sh5, hsrc, BitVec.add_zero, if_true, hsrc_split]
      exact hsib.2.2
  have hmem : MemEqOutside [(mnodeA slot, mnodeA (slot + 1))] s u := by
    apply SymState.memEqOutside s _
    intro kv hkv a ha
    have hout := ha _ List.mem_cons_self
    simp only [blkLoop.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;> rintro rfl
    · simp only [Addr.eval, E.eval, h19] at hout
      rw [show (16#64 : Word) = w 16 from rfl, w, w, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)] at hout
      unfold mnodeA at hout; omega
    · simp only [Addr.eval, E.eval, h19] at hout
      rw [show (8#64 : Word) = w 8 from rfl, w, w, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)] at hout
      unfold mnodeA at hout; omega
    · simp only [Addr.eval, E.eval, h19, BitVec.add_zero] at hout
      rw [w, bv_ofNat_toNat_of_lt (by omega)] at hout
      unfold mnodeA at hout; omega
  refine ⟨u, hst, hpc, ?_, ?_, SymState.regsPreserved rfl s _, hnode, hmem⟩
  · simp only [u, Result.toState_getReg, blkLoop.res, RegFile.get, E.eval, BinOp.eval, h18, sh1, hsr]
  · simp only [u, Result.toState_getReg, blkLoop.res, RegFile.get, E.eval, BinOp.eval, h19, hdst_next]
private theorem loop_run {im : Image} (hc : CodeAt im 0x1c24 pathsCode)
    {heap e n : Nat} {o : List Node × Nat}
    (hroom : 0x20000 ≤ heap ∧ heap % 8 = 0 ∧ heap + 32 * 2 ^ (n + 1) ≤ VM_LO)
    (helo : 2 ^ n ≤ e) (hehi : e < 2 ^ (n + 1)) (hn : n ≤ 10) :
    ∀ (m : Nat) {s : MachineState} {j slot : Nat},
      1 ≤ m → j + m = n - 1 → slot + m ≤ 37 →
      HtS.PathAt s (w heap) e n o →
      s.pc = pcP 76 → s.getReg .x7 = 1#64 → s.getReg .x9 = w heap →
      s.getReg .x18 = w (e / 2 ^ (j + 1)) → s.getReg .x19 = w (mnodeA slot) →
      ∃ t, SafeSteps im s (12 * m) (12 * m) t ∧
        t.pc = pcP 88 ∧
        t.getReg .x19 = w (mnodeA (slot + m)) ∧
        RegsPreserved [.x5, .x10, .x11, .x12, .x18, .x19] s t ∧
        (∀ d < m, NodeAt t (w (mnodeA (slot + d))) (o.1.getD (j + d + 1) 0)) ∧
        MemEqOutside [(mnodeA slot, mnodeA (slot + m))] s t := by
  intro m
  induction m with
  | zero => intro _ _ _ hm; omega
  | succ m ih =>
    intro s j slot _ hjm hsm hpath hp h7 h9 h18 h19
    obtain ⟨u, st1, upc, u18, u19, ureg, unode, umem⟩ :=
      loop_step hc hroom helo hehi hn (by omega) (by omega) hpath hp h7 h9 h18 h19
    cases m with
    | zero =>
      rw [if_pos (by omega)] at upc
      refine ⟨u, st1, upc, u19, ureg, fun d hd => ?_, umem⟩
      obtain rfl : d = 0 := by omega
      simpa using unode
    | succ m' =>
      rw [if_neg (by omega)] at upc
      have hpath' : HtS.PathAt u (w heap) e n o :=
        pathAt_frame umem hroom.1 hroom.2.2 hehi
          (fun r hr => by rw [List.mem_singleton.1 hr]; left; unfold mnodeA; omega) hpath
      obtain ⟨t, st2, tpc, t19, treg, tnodes, tmem⟩ :=
        ih (s := u) (j := j + 1) (slot := slot + 1) (by omega) (by omega) (by omega)
          hpath' upc ((ureg .x7 (by decide)).trans h7) ((ureg .x9 (by decide)).trans h9) u18 u19
      have hsteps : SafeSteps im s (12 * (m' + 2)) (12 * (m' + 2)) t :=
        SafeSteps.of_eq (st1.trans st2) (by omega) (by omega)
      have hmem_all : MemEqOutside [(mnodeA slot, mnodeA (slot + (m' + 2)))] s t := by
        intro a ha
        have hout := ha _ List.mem_cons_self
        have ha1 : a.toNat < mnodeA (slot + 1) ∨ mnodeA (slot + 1 + (m' + 1)) ≤ a.toNat := by
          unfold mnodeA at hout ⊢; omega
        have ha0 : a.toNat < mnodeA slot ∨ mnodeA (slot + 1) ≤ a.toNat := by
          unfold mnodeA at hout ⊢; omega
        exact (tmem a (by simpa using ha1)).trans (umem a (by simpa using ha0))
      refine ⟨t, hsteps, tpc, by rw [show slot + 1 + (m' + 1) = slot + (m' + 2) by omega] at t19; exact t19,
        ureg.trans treg (fun _ h => h) (fun _ h => h), fun d hd => ?_, hmem_all⟩
      cases d with
      | zero =>
        simp only [Nat.add_zero]
        have hkeep (off : Nat) (hoff : off ≤ 16) :
            t.getMem (w (mnodeA slot) + w off) = u.getMem (w (mnodeA slot) + w off) := by
          rw [w, w, bv_ofNat_add]
          apply tmem
          intro r hr
          rw [List.mem_singleton.1 hr, bv_ofNat_toNat_of_lt (by unfold mnodeA; omega)]
          left; unfold mnodeA; omega
        have hk0 := hkeep 0 (by decide)
        rw [show w 0 = 0#64 from rfl, BitVec.add_zero] at hk0
        exact ⟨hk0.trans unode.1,
          (hkeep 8 (by decide)).trans unode.2.1, (hkeep 16 (by decide)).trans unode.2.2⟩
      | succ d' =>
        have := tnodes d' (by omega)
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
private def subWrites (l slot0 len : Nat) : List (Nat × Nat) :=
  [(0x1a20 + 8 * l, 0x1a20 + 8 * (l + 1)),
   (0x10a0 + 16 * l, 0x10a0 + 16 * (l + 1)),
   (mnodeA slot0, mnodeA (slot0 + len))]
private theorem open_path_run {im : Image} (hc : CodeAt im 0x1c24 pathsCode)
    (hcarry : CodeAt im 0x1f88 carryCode)
    {s : MachineState} {p : HTPos} {l heap slot0 : Nat} {q : VT × VT} {o : LayerOut}
    {retPC : Word}
    (hl : l < 4) (hroom : HeapRoom heap l)
    (hslot : slot0 + (pathLen l (p.leafAt l) - 1) ≤ 37)
    (hpath0 : HtS.PathAt s (w heap) (HtS.lfN l (p.leafAt l)) (pathLen l (p.leafAt l))
      (authPath l (p.leafAt l) q))
    (hpath_eq : o.path = (authPath l (p.leafAt l) q).1)
    (hnon_eq : o.nonce = (authPath l (p.leafAt l) q).2)
    (hp : s.pc = pcP 57) (hret : retPC &&& ~~~1#64 = retPC)
    (h8 : s.getReg .x8 = Carry.remSlot l) (h9 : s.getReg .x9 = w heap)
    (h13 : s.getReg .x13 = w (htCarryT l))
    (h18 : s.getReg .x18 = w (HtS.lfN l (p.leafAt l)))
    (h19 : s.getReg .x19 = w (mnodeA slot0))
    (h20 : s.getReg .x20 = w (0x1a20 + 8 * l))
    (h21 : s.getReg .x21 = retPC) :
    ∃ t k c, k ≤ 700 ∧ c ≤ 700 ∧ SafeSteps im s k c t ∧
      t.pc = retPC ∧
      t.getReg .x8 = Carry.remSlot (l + 1) ∧
      t.getReg .x19 = w (mnodeA (slot0 + (pathLen l (p.leafAt l) - 1))) ∧
      t.getReg .x20 = w (0x1a20 + 8 * (l + 1)) ∧
      t.getReg .x22 = s.getReg .x22 ∧
      t.getReg .x23 = s.getReg .x23 ∧
      NonceAt t l o.nonce ∧
      W2At t (ADDR_CARRY + w (16 * (l + 1))) (auth0Strip l (o.path.getD 0 0)).1 ∧
      (∀ j < pathLen l (p.leafAt l) - 1,
        NodeAt t (w (mnodeA (slot0 + j))) (o.path.getD (j + 1) 0)) ∧
      MemEqOutside (subWrites l slot0 (pathLen l (p.leafAt l) - 1)) s t := by
  set lf := p.leafAt l
  set e := HtS.lfN l lf
  set n := pathLen l lf
  have hlf : lf < htN l := HtS.leaf_bound p hl
  obtain ⟨helo, hehi, hn8, hnle⟩ : 2 ^ n ≤ e ∧ e < 2 ^ (n + 1) ∧ 8 ≤ n ∧ n ≤ htHeight l :=
    lfN_bounds hl hlf
  have hpow_le : 2 ^ (n + 1) ≤ 2 ^ (htHeight l + 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hht_le : htHeight l ≤ 10 := by interval_cases l <;> decide
  have hpow_2048 : 2 ^ (n + 1) ≤ 2048 :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : n + 1 ≤ 11)).trans (by decide)
  have hroom_n : 0x20000 ≤ heap ∧ heap % 8 = 0 ∧ heap + 32 * 2 ^ (n + 1) ≤ VM_LO :=
    ⟨hroom.1, hroom.2.1, by have := hroom.2.2; omega⟩
  have hnon_src : w heap + (w e <<< 5) = w (heap + 32 * e) := by
    rw [w, bv_shl_ofNat_eq _ 5 (by decide) (by omega), show (2 : Nat) ^ 5 = 32 from rfl,
      Nat.mul_comm, bv_ofNat_add]
  have hob1 : obligsSafe blkNonce.res s := by
    simp only [obligsSafe, blkNonce.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval,
      BinOp.eval, h9, h18, h20, sh5, hnon_src, BitVec.add_zero]
    rw [show (24#64 : Word) = w 24 from rfl, w, bv_ofNat_add]
    exact ⟨safe8 (by omega) (by have := hroom_n.2.2; unfold VM_LO at *; omega),
      safe8 (by omega) (by have := hroom_n.2.2; unfold VM_LO at *; omega)⟩
  have st1 := step_blk blkNonce hc (by decide) hp hob1
  set s1 := blkNonce.res.toState s
  have s1_pc : s1.pc = pcP 62 := rfl
  have s1_reg : RegsPreserved [.x5, .x6, .x20] s s1 := SymState.regsPreserved rfl s _
  have s1_x20 : s1.getReg .x20 = w (0x1a20 + 8 * (l + 1)) := by
    simp only [s1, Result.toState_getReg, blkNonce.res, RegFile.get, E.eval, BinOp.eval, h20]
    rw [show (8#64 : Word) = w 8 from rfl, w, w, bv_ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by omega)
  have s1_mem : MemEqOutside [(0x1a20 + 8 * l, 0x1a20 + 8 * (l + 1))] s s1 := by
    apply SymState.memEqOutside s _
    intro kv hkv a ha
    have hout := ha _ List.mem_cons_self
    rw [List.mem_singleton.1 hkv]
    rintro rfl
    simp only [Addr.eval, E.eval, h20, BitVec.add_zero] at hout
    rw [w, bv_ofNat_toNat_of_lt (by omega)] at hout
    omega
  have s1_non : NonceAt s1 l o.nonce := by
    have haddr : ADDR_SMALL_DIGS + w (8 * (4 + l)) = w (0x1a20 + 8 * l) := by
      rw [show ADDR_SMALL_DIGS = w 0x1a00 from rfl, w, w, bv_ofNat_add]; congr 1; omega
    have hsrc24 : w (heap + 32 * e) + 24#64 = w heap + w (32 * e + 24) := by
      rw [show (24#64 : Word) = w 24 from rfl, w, w, w, bv_ofNat_add, bv_ofNat_add, Nat.add_assoc]
    rw [NonceAt, haddr]
    simp only [s1, Result.toState_getMem, blkNonce.res, memEval, Addr.eval, E.eval, BinOp.eval,
      h9, h18, h20, sh5, hnon_src, BitVec.add_zero, if_true, hsrc24, hnon_eq]
    exact hpath0.non
  have hpath1 : HtS.PathAt s1 (w heap) e n (authPath l lf q) :=
    pathAt_frame s1_mem hroom_n.1 hroom_n.2.2 hehi
      (fun r hr => by rw [List.mem_singleton.1 hr]; left; omega) hpath0
  have hxor0_lt : e ^^^ 1 < 2 ^ (n + 1) :=
    Nat.xor_lt_two_pow hehi (Nat.one_lt_two_pow (by omega))
  have hsib0_src : w heap + ((w e ^^^ 1#64) <<< 5) = w (heap + 32 * (e ^^^ 1)) := by
    rw [bv_xor1 (by omega), w, bv_shl_ofNat_eq _ 5 (by decide) (by omega),
      show (2 : Nat) ^ 5 = 32 from rfl, Nat.mul_comm, bv_ofNat_add]
  have hsib0_split : w (heap + 32 * (e ^^^ 1)) = w heap + w (32 * (e ^^^ 1)) :=
    (bv_ofNat_add _ _).symm
  have s1_x9 : s1.getReg .x9 = w heap := (s1_reg .x9 (by decide)).trans h9
  have s1_x18 : s1.getReg .x18 = w e := (s1_reg .x18 (by decide)).trans h18
  have hob2 : obligsSafe blkSib0.res s1 := by
    simp only [obligsSafe, blkSib0.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval,
      BinOp.eval, s1_x9, s1_x18, sh5, hsib0_src, BitVec.add_zero]
    rw [show (8#64 : Word) = w 8 from rfl, show (16#64 : Word) = w 16 from rfl,
      w, bv_ofNat_add, bv_ofNat_add]
    refine ⟨?_, ?_, ?_⟩ <;> apply safe8 <;> unfold VM_LO at * <;> omega
  have st2 := step_blk blkSib0 hc (by decide) s1_pc hob2
  set s2 := blkSib0.res.toState s1
  have s2_pc : s2.pc = 0x1f88#64 := rfl
  have s2_reg : RegsPreserved [.x1, .x5, .x10, .x11, .x12] s1 s2 :=
    SymState.regsPreserved rfl s1 _
  have s2_mem : ∀ a, s2.getMem a = s1.getMem a := fun _ => rfl
  have s2_ra : s2.getReg .x1 &&& ~~~1#64 = pcP 71 := by
    simp only [s2, Result.toState_getReg, blkSib0.res, RegFile.get, E.eval]; decide
  have s2_node : NodeRegs s2 .x10 .x11 .x12 (o.path.getD 0 0) := by
    have hsib := hpath1.sib 0 (by omega)
    simp only [pow_zero, Nat.div_one] at hsib
    rw [hpath_eq]
    refine ⟨?_, ?_, ?_⟩
    · simp only [s2, Result.toState_getReg, blkSib0.res, RegFile.get, E.eval, BinOp.eval,
        s1_x9, s1_x18, sh5, hsib0_src, hsib0_split]; exact hsib.1
    · simp only [s2, Result.toState_getReg, blkSib0.res, RegFile.get, E.eval, BinOp.eval,
        s1_x9, s1_x18, sh5, hsib0_src, hsib0_split]; exact hsib.2.1
    · simp only [s2, Result.toState_getReg, blkSib0.res, RegFile.get, E.eval, BinOp.eval,
        s1_x9, s1_x18, sh5, hsib0_src, hsib0_split]; exact hsib.2.2
  obtain ⟨s3, k3, c3, hk3, hc3, st3, s3_pc, s3_rem, _, s3_reg, s3_mem_raw⟩ :=
    Carry.rem_run_safe (o := o) hcarry (code_putRem hc) hl s2_pc s2_ra
      ((s2_reg .x8 (by decide)).trans ((s1_reg .x8 (by decide)).trans h8))
      s2_node
      ((s2_reg .x13 (by decide)).trans ((s1_reg .x13 (by decide)).trans h13))
  have s3_mem : MemEqOutside [(0x10a0 + 16 * l, 0x10a0 + 16 * (l + 1))] s2 s3 := by
    intro a ha
    have hout := ha _ List.mem_cons_self
    apply s3_mem_raw a
    · rintro rfl
      have hrem : (Carry.remSlot l).toNat = 0x10a0 + 16 * l := by
        unfold Carry.remSlot; rw [show ADDR_CARRY = w 0x1090 from rfl, w, w, bv_ofNat_add,
          bv_ofNat_toNat_of_lt (by omega)]; omega
      rw [hrem] at hout; omega
    · rintro rfl
      have hrem8 : (Carry.remSlot l + 8#64).toNat = 0x10a0 + 16 * l + 8 := by
        unfold Carry.remSlot; rw [show ADDR_CARRY = w 0x1090 from rfl, show (8#64 : Word) = w 8 from rfl,
          w, w, bv_ofNat_add, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega
      rw [hrem8] at hout; omega
  have s3_pc' : s3.pc = pcP 73 := s3_pc.trans (by decide)
  have st4 := step_blk blkPost hc (by decide) s3_pc' trivial
  set s4 := blkPost.res.toState s3
  have s4_pc : s4.pc = pcP 76 := rfl
  have s4_reg : RegsPreserved [.x7, .x8, .x18] s3 s4 := SymState.regsPreserved rfl s3 _
  have s4_mem : ∀ a, s4.getMem a = s3.getMem a := fun _ => rfl
  have s3_x8 : s3.getReg .x8 = Carry.remSlot l :=
    (s3_reg .x8 (by decide)).trans ((s2_reg .x8 (by decide)).trans ((s1_reg .x8 (by decide)).trans h8))
  have s3_x18 : s3.getReg .x18 = w e :=
    (s3_reg .x18 (by decide)).trans ((s2_reg .x18 (by decide)).trans s1_x18)
  have s4_x8 : s4.getReg .x8 = Carry.remSlot (l + 1) := by
    simp only [s4, Result.toState_getReg, blkPost.res, RegFile.get, E.eval, BinOp.eval, s3_x8]
    unfold Carry.remSlot
    rw [show (16#64 : Word) = w 16 from rfl, BitVec.add_assoc, w, w, bv_ofNat_add]
    exact congrArg (ADDR_CARRY + BitVec.ofNat 64 ·) (by omega)
  have s4_x18 : s4.getReg .x18 = w (e / 2 ^ 1) := by
    simp only [s4, Result.toState_getReg, blkPost.res, RegFile.get, E.eval, BinOp.eval, s3_x18, sh1]
    rw [w, bv_shr_ofNat_eq _ 1 (by omega)]
  have s4_x7 : s4.getReg .x7 = 1#64 := rfl
  have hpath4 : HtS.PathAt s4 (w heap) e n (authPath l lf q) :=
    pathAt_frame (fun a ha => (s4_mem a).trans ((s3_mem a ha).trans (s2_mem a)))
      hroom_n.1 hroom_n.2.2 hehi
      (fun r hr => by rw [List.mem_singleton.1 hr]; left; omega) hpath1
  obtain ⟨s5, st5, s5_pc, s5_x19, s5_reg, s5_nodes, s5_mem⟩ :=
    loop_run hc hroom_n helo hehi (by omega) (n - 1) (j := 0) (slot := slot0)
      (by omega) (by omega) hslot hpath4 s4_pc s4_x7
      ((s4_reg .x9 (by decide)).trans ((s3_reg .x9 (by decide)).trans ((s2_reg .x9 (by decide)).trans s1_x9)))
      s4_x18
      ((s4_reg .x19 (by decide)).trans ((s3_reg .x19 (by decide)).trans
        ((s2_reg .x19 (by decide)).trans ((s1_reg .x19 (by decide)).trans h19))))
  have st6 := step_blk blkRet hc (by decide) s5_pc trivial
  set t := blkRet.res.toState s5
  have keep_callee (r : Reg) (hr : r ∈ [.x20, .x21, .x22, .x23]) :
      s5.getReg r = s1.getReg r := by
    have c1 : r ∉ [.x5, .x10, .x11, .x12, .x18, .x19] := by
      rcases List.mem_cons.mp hr with rfl | hr <;> [decide; skip]
      rcases List.mem_cons.mp hr with rfl | hr <;> [decide; skip]
      rcases List.mem_cons.mp hr with rfl | hr <;> [decide; skip]
      rw [List.mem_singleton.mp hr]; decide
    have c2 : r ∉ [.x7, .x8, .x18] := by
      rcases List.mem_cons.mp hr with rfl | hr <;> [decide; skip]
      rcases List.mem_cons.mp hr with rfl | hr <;> [decide; skip]
      rcases List.mem_cons.mp hr with rfl | hr <;> [decide; skip]
      rw [List.mem_singleton.mp hr]; decide
    have c3 : r ∉ callerClob := by
      rcases List.mem_cons.mp hr with rfl | hr <;> [decide; skip]
      rcases List.mem_cons.mp hr with rfl | hr <;> [decide; skip]
      rcases List.mem_cons.mp hr with rfl | hr <;> [decide; skip]
      rw [List.mem_singleton.mp hr]; decide
    have c4 : r ∉ [.x1, .x5, .x10, .x11, .x12] := by
      rcases List.mem_cons.mp hr with rfl | hr <;> [decide; skip]
      rcases List.mem_cons.mp hr with rfl | hr <;> [decide; skip]
      rcases List.mem_cons.mp hr with rfl | hr <;> [decide; skip]
      rw [List.mem_singleton.mp hr]; decide
    exact (s5_reg r c1).trans ((s4_reg r c2).trans ((s3_reg r c3).trans (s2_reg r c4)))
  have t_pc : t.pc = retPC := by
    simp only [t, Result.toState_pc, blkRet.res, E.eval, BinOp.eval]
    rw [keep_callee .x21 (by decide), s1_reg .x21 (by decide), h21]
    change retPC &&& ~~~1#64 = retPC
    exact hret
  have t_reg : ∀ r, t.getReg r = s5.getReg r := fun r => by cases r <;> rfl
  have t_mem : ∀ a, t.getMem a = s5.getMem a := fun _ => rfl
  have hmem_all : MemEqOutside (subWrites l slot0 (n - 1)) s t := by
    intro a ha
    have ha0 := ha (0x1a20 + 8 * l, 0x1a20 + 8 * (l + 1)) (by simp [subWrites])
    have ha1 := ha (0x10a0 + 16 * l, 0x10a0 + 16 * (l + 1)) (by simp [subWrites])
    have ha2 := ha (mnodeA slot0, mnodeA (slot0 + (n - 1))) (by simp [subWrites])
    rw [t_mem, s5_mem a (by simpa using ha2), s4_mem, s3_mem a (by simpa using ha1),
      s2_mem, s1_mem a (by simpa using ha0)]
  have t_non : NonceAt t l o.nonce := by
    rw [NonceAt]
    have haddr : ADDR_SMALL_DIGS + w (8 * (4 + l)) = w (0x1a20 + 8 * l) := by
      rw [show ADDR_SMALL_DIGS = w 0x1a00 from rfl, w, w, bv_ofNat_add]; congr 1; omega
    rw [haddr, t_mem, s5_mem, s4_mem, s3_mem, s2_mem]
    · rw [← haddr]; exact s1_non
    · intro r hr; rw [List.mem_singleton.1 hr, w, bv_ofNat_toNat_of_lt (by omega)]; right; omega
    · intro r hr; rw [List.mem_singleton.1 hr, w, bv_ofNat_toNat_of_lt (by omega)]; left; unfold mnodeA; omega
  have t_rem : W2At t (ADDR_CARRY + w (16 * (l + 1))) (auth0Strip l (o.path.getD 0 0)).1 := by
    have hkeep (off : Nat) (hoff : off ≤ 8) :
        t.getMem (ADDR_CARRY + w (16 * (l + 1)) + w off) =
          s3.getMem (ADDR_CARRY + w (16 * (l + 1)) + w off) := by
      rw [t_mem, s5_mem, s4_mem]
      intro r hr
      rw [List.mem_singleton.1 hr, show ADDR_CARRY = w 0x1090 from rfl, w, w, w,
        bv_ofNat_add, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]
      left; unfold mnodeA; omega
    have hk0 := hkeep 0 (by decide)
    rw [show w 0 = 0#64 from rfl, BitVec.add_zero] at hk0
    exact ⟨hk0.trans s3_rem.1, (hkeep 8 (by decide)).trans s3_rem.2⟩
  refine ⟨t, 5 + 9 + k3 + 3 + 12 * (n - 1) + 1, 5 + 9 + c3 + 3 + 12 * (n - 1) + 1,
    by omega, by omega,
    SafeSteps.of_eq (((((st1.trans st2).trans st3).trans st4).trans st5).trans st6)
      (by simp [blkNonce.res, blkSib0.res, blkPost.res, blkRet.res])
      (by simp [blkNonce.res, blkSib0.res, blkPost.res, blkRet.res]),
    t_pc,
    (t_reg .x8).trans ((s5_reg .x8 (by decide)).trans s4_x8),
    (t_reg .x19).trans s5_x19,
    (t_reg .x20).trans ((keep_callee .x20 (by decide)).trans s1_x20),
    (t_reg .x22).trans ((keep_callee .x22 (by decide)).trans (s1_reg .x22 (by decide))),
    (t_reg .x23).trans ((keep_callee .x23 (by decide)).trans (s1_reg .x23 (by decide))),
    t_non, t_rem, fun j hj => ?_, hmem_all⟩
  have hn' := s5_nodes j hj
  rw [Nat.zero_add, ← hpath_eq] at hn'
  exact ⟨(t_mem _).trans hn'.1, (t_mem _).trans hn'.2.1, (t_mem _).trans hn'.2.2⟩
private def actualWrites (p : HTPos) : List (Nat × Nat) :=
  [(0x1070, 0x1090), (0x10a0, 0x10e0), (0x1a20, 0x1a40), (mnodeA p.uLog, mnodeA 37)]
private theorem actualWrites_sub_pathWrites (p : HTPos) :
    ∀ a : Word, (∀ r ∈ pathWrites p, a.toNat < r.1 ∨ r.2 ≤ a.toNat) →
      ∀ r ∈ actualWrites p, a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
  intro a ha r hr
  simp only [actualWrites, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> exact ha _ (by simp [pathWrites])
private theorem subWrites_sub_actualWrites (p : HTPos) {l : Nat} (hl : l < 4) :
    ∀ a : Word, (∀ r ∈ actualWrites p, a.toNat < r.1 ∨ r.2 ≤ a.toNat) →
      ∀ r ∈ subWrites l (laySlot p l) (pathLen l (p.leafAt l) - 1),
        a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
  obtain ⟨ls0, ls1, ls2, ls3, ls4, h01, h12, h23, h34⟩ := laySlot_facts p
  have hlo : p.uLog ≤ laySlot p l := by interval_cases l <;> omega
  have hhi : laySlot p l + (pathLen l (p.leafAt l) - 1) ≤ 37 := by interval_cases l <;> omega
  intro a ha r hr
  simp only [subWrites, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · have := ha (0x1a20, 0x1a40) (by simp [actualWrites]); omega
  · have := ha (0x10a0, 0x10e0) (by simp [actualWrites]); omega
  · have := ha (mnodeA p.uLog, mnodeA 37) (by simp [actualWrites]); unfold mnodeA at this ⊢; omega
private theorem actualWrites_lt_20000 (p : HTPos) :
    ∀ r ∈ actualWrites p, r.2 ≤ 0x20000 ∨ VM_LO ≤ r.1 := by
  intro r hr
  simp only [actualWrites, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> left <;> simp only [mnodeA] <;> omega
private theorem actualWrites_keep_leaf {s t : MachineState} {p : HTPos} {l : Nat}
    (hl : l < 4) (hm : MemEqOutside (actualWrites p) s t) :
    t.getMem (ADDR_POS + w (8 + 8 * l)) = s.getMem (ADDR_POS + w (8 + 8 * l)) := by
  apply hm
  rw [show ADDR_POS = w 0x10e0 from rfl, w, w, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]
  have hlg := FtsSignP.uLog_mem p
  intro r hr
  simp only [actualWrites, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> dsimp only [mnodeA] <;> omega
private theorem actualWrites_keep_slot {s t : MachineState} {p : HTPos} {l : Fin 3}
    (hm : MemEqOutside (actualWrites p) s t) :
    t.getMem (Carry.slot l.castSucc) = s.getMem (Carry.slot l.castSucc) := by
  apply hm
  have haddr : (Carry.slot l.castSucc).toNat = 0x1a048 + 8 * l.val := by fin_cases l <;> rfl
  rw [haddr]
  have hlg := FtsSignP.uLog_mem p
  intro r hr
  simp only [actualWrites, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> dsimp only [mnodeA] <;> omega
private theorem pathMem_keep {s t : MachineState} {p : HTPos} {l l' : Nat} {o : LayerOut}
    (hl : l < l') (hl' : l' < 4)
    (hm : MemEqOutside (subWrites l' (laySlot p l') (pathLen l' (p.leafAt l') - 1)) s t)
    (hp : PathMem s p l o) : PathMem t p l o := by
  have hl4 : l < 4 := by omega
  obtain ⟨ls0, ls1, ls2, ls3, ls4, h01, h12, h23, h34⟩ := laySlot_facts p
  have hend : laySlot p l + (pathLen l (p.leafAt l) - 1) ≤ laySlot p l' := by
    interval_cases l <;> interval_cases l' <;> omega
  have h37 : laySlot p l' + (pathLen l' (p.leafAt l') - 1) ≤ 37 := by
    interval_cases l' <;> omega
  have hctr_addr : ADDR_CTRS + w (8 * l) = w (0x1070 + 8 * l) := by
    rw [show ADDR_CTRS = w 0x1070 from rfl, w, w, bv_ofNat_add]
  have hnon_addr : ADDR_SMALL_DIGS + w (8 * (4 + l)) = w (0x1a20 + 8 * l) := by
    rw [show ADDR_SMALL_DIGS = w 0x1a00 from rfl, w, w, bv_ofNat_add]; congr 1; omega
  have hrem_addr : ADDR_CARRY + w (16 * (l + 1)) = w (0x10a0 + 16 * l) := by
    rw [show ADDR_CARRY = w 0x1090 from rfl, w, w, bv_ofNat_add]; congr 1; omega
  have hrem8_addr : ADDR_CARRY + w (16 * (l + 1)) + 8#64 = w (0x10a0 + 16 * l + 8) := by
    rw [hrem_addr, show (8#64 : Word) = w 8 from rfl, w, w, bv_ofNat_add]
  refine ⟨?_, ?_, ⟨?_, ?_⟩, fun j hj => ?_⟩
  · rw [hctr_addr]; refine (hm _ ?_).trans (by rw [← hctr_addr]; exact hp.ctr)
    rw [w, bv_ofNat_toNat_of_lt (by omega)]
    intro r hr; simp only [subWrites, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> dsimp only [mnodeA] <;> omega
  · rw [NonceAt, hnon_addr]; refine (hm _ ?_).trans (by rw [← hnon_addr]; exact hp.nonce)
    rw [w, bv_ofNat_toNat_of_lt (by omega)]
    intro r hr; simp only [subWrites, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> dsimp only [mnodeA] <;> omega
  · rw [hrem_addr]; refine (hm _ ?_).trans (by rw [← hrem_addr]; exact hp.rem.1)
    rw [w, bv_ofNat_toNat_of_lt (by omega)]
    intro r hr; simp only [subWrites, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> dsimp only [mnodeA] <;> omega
  · rw [hrem8_addr]; refine (hm _ ?_).trans (by rw [← hrem8_addr]; exact hp.rem.2)
    rw [w, bv_ofNat_toNat_of_lt (by omega)]
    intro r hr; simp only [subWrites, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> dsimp only [mnodeA] <;> omega
  · have hn := hp.path j hj
    have keep (off : Nat) (hoff : off ≤ 16) :
        t.getMem (w (mnodeA (laySlot p l + j)) + w off) =
          s.getMem (w (mnodeA (laySlot p l + j)) + w off) := by
      rw [w, w, bv_ofNat_add]; apply hm
      rw [bv_ofNat_toNat_of_lt (by unfold mnodeA; omega)]
      intro r hr; simp only [subWrites, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> dsimp only [mnodeA] <;> omega
    have k0 := keep 0 (by decide)
    rw [show w 0 = 0#64 from rfl, BitVec.add_zero] at k0
    exact ⟨k0.trans hn.1, (keep 8 (by decide)).trans hn.2.1, (keep 16 (by decide)).trans hn.2.2⟩
private theorem ctr_keep {s t : MachineState} {p : HTPos} {l : Nat}
    (hl : l < 4) (hctr : ∀ i < 4, s.getMem (ADDR_CTRS + w (8 * i)) = 0#64)
    (hm : MemEqOutside (subWrites l (laySlot p l) (pathLen l (p.leafAt l) - 1)) s t) :
    ∀ i < 4, t.getMem (ADDR_CTRS + w (8 * i)) = 0#64 := by
  intro i hi
  have ha : ADDR_CTRS + w (8 * i) = w (0x1070 + 8 * i) := by
    rw [show ADDR_CTRS = w 0x1070 from rfl, w, w, bv_ofNat_add]
  rw [ha]; refine (hm _ ?_).trans (by rw [← ha]; exact hctr i hi)
  rw [w, bv_ofNat_toNat_of_lt (by omega)]
  intro r hr; simp only [subWrites, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> dsimp only [mnodeA] <;> omega
private theorem pro_run {im : Image} (hc : CodeAt im 0x1c24 pathsCode)
    {s : MachineState} {gd : PairedVerify.Item}
    (hp : s.pc = 0x1c24#64) (hu : s.getMem (ADDR_UINIT + 8#64) = w gd.pos.uLog) :
    ∃ t, SafeSteps im s 15 15 t ∧
      t.pc = pcP 15 ∧
      t.getReg .x8 = Carry.remSlot 0 ∧
      t.getReg .x19 = w (mnodeA (laySlot gd.pos 0)) ∧
      t.getReg .x20 = w 0x1a20 ∧
      t.getReg .x22 = 0x1000#64 ∧
      t.getReg .x23 = 0x1a000#64 ∧
      (∀ i < 4, t.getMem (ADDR_CTRS + w (8 * i)) = 0#64) ∧
      MemEqOutside (actualWrites gd.pos) s t := by
  have hlg := FtsSignP.uLog_mem gd.pos
  have hob : obligsSafe blkPro.res s := by
    simp only [obligsSafe, blkPro.res, obligAllSafe]
  have hst := step_blk blkPro hc (by decide) (hp.trans (by decide)) hob
  set t := blkPro.res.toState s
  have hmem : MemEqOutside (actualWrites gd.pos) s t := by
    apply SymState.memEqOutside s _
    intro kv hkv a ha
    have hout := ha (0x1070, 0x1090) (by simp [actualWrites])
    simp only [blkPro.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl <;> rintro rfl <;>
      simp only [Addr.eval] at hout <;> revert hout <;> decide
  have ht19 : t.getReg .x19 = w (mnodeA (laySlot gd.pos 0)) := by
    have hmul : w gd.pos.uLog <<< 5 = w (32 * gd.pos.uLog) := by
      rw [w, bv_shl_ofNat_eq _ 5 (by decide) (by omega), show (2 : Nat) ^ 5 = 32 from rfl, Nat.mul_comm]
    have hu' : s.getMem 0x1118#64 = w gd.pos.uLog := hu
    simp only [t, Result.toState_getReg, blkPro.res, RegFile.get, E.eval, BinOp.eval, sh5, hu', hmul]
    rw [show (12448#64 : Word) = w 0x30a0 from rfl, w, w, bv_ofNat_add, (laySlot_facts gd.pos).1, mnodeA]
    exact congrArg (BitVec.ofNat 64) (by omega)
  refine ⟨t, hst, rfl, rfl, ht19, rfl, rfl, rfl, ?_, hmem⟩
  intro i hi
  interval_cases i <;> simp [t, Result.toState_getMem, blkPro.res, memEval, Addr.eval, E.eval, ADDR_CTRS, w]
private theorem layer0_setup {im : Image} (hc : CodeAt im 0x1c24 pathsCode)
    {s : MachineState} {p : HTPos} {k0 : Nat}
    (hk0 : k0 < 26) (hp : s.pc = pcP 15)
    (h22 : s.getReg .x22 = 0x1000#64) (h23 : s.getReg .x23 = 0x1a000#64)
    (hslot : s.getMem (Carry.slot 0) = w (Retry.recordAt 0 k0))
    (hlf : s.getMem (ADDR_POS + w 8) = w (p.leafAt 0)) :
    ∃ u, SafeSteps im s 8 8 u ∧
      u.pc = pcP 57 ∧ u.getReg .x9 = w (Retry.heap 0 k0) ∧
      u.getReg .x13 = w (htCarryT 0) ∧ u.getReg .x18 = w (HtS.lfN 0 (p.leafAt 0)) ∧
      u.getReg .x21 = pcP 23 ∧
      RegsPreserved [.x5, .x9, .x13, .x18, .x21] s u ∧ ∀ a, u.getMem a = s.getMem a := by
  have hob : obligsSafe blkL0.res s := by
    simp only [obligsSafe, blkL0.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval, h22, h23]
    decide
  have hst := step_blk blkL0 hc (by decide) hp hob
  set u := blkL0.res.toState s
  have hslot' : s.getMem 0x1a048#64 = w (Retry.recordAt 0 k0) := hslot
  have hlf' : s.getMem 0x10e8#64 = w (p.leafAt 0) := hlf
  refine ⟨u, hst, rfl, ?_, rfl, ?_, rfl, SymState.regsPreserved rfl s _, fun _ => rfl⟩
  · simp only [u, Result.toState_getReg, blkL0.res, RegFile.get, E.eval, BinOp.eval, h23,
      show (0x1a000#64 : Word) + 72#64 = 0x1a048#64 from rfl, hslot']
    exact heap_sub0 hk0
  · simp only [u, Result.toState_getReg, blkL0.res, RegFile.get, E.eval, BinOp.eval, h22,
      show (0x1000#64 : Word) + 232#64 = 0x10e8#64 from rfl, hlf']
    exact lfN_l0 p.lf0.isLt
private theorem layer1_setup {im : Image} (hc : CodeAt im 0x1c24 pathsCode)
    {s : MachineState} {p : HTPos} {k1 : Nat}
    (hk1 : k1 < 26) (hp : s.pc = pcP 23)
    (h22 : s.getReg .x22 = 0x1000#64) (h23 : s.getReg .x23 = 0x1a000#64)
    (hslot : s.getMem (Carry.slot 1) = w (Retry.recordAt 1 k1))
    (hlf : s.getMem (ADDR_POS + w 16) = w (p.leafAt 1)) :
    ∃ u, SafeSteps im s 13 13 u ∧
      u.pc = pcP 57 ∧ u.getReg .x9 = w (Retry.heap 1 k1) ∧
      u.getReg .x13 = w (htCarryT 1) ∧ u.getReg .x18 = w (HtS.lfN 1 (p.leafAt 1)) ∧
      u.getReg .x21 = pcP 36 ∧
      RegsPreserved [.x5, .x6, .x9, .x13, .x18, .x21] s u ∧ ∀ a, u.getMem a = s.getMem a := by
  have hob : obligsSafe blkL1.res s := by
    simp only [obligsSafe, blkL1.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval, h22, h23]
    decide
  have hst := step_blk blkL1 hc (by decide) hp hob
  set u := blkL1.res.toState s
  have hslot' : s.getMem 0x1a050#64 = w (Retry.recordAt 1 k1) := hslot
  have hlf' : s.getMem 0x10f0#64 = w (p.leafAt 1) := hlf
  refine ⟨u, hst, rfl, ?_, rfl, ?_, rfl, SymState.regsPreserved rfl s _, fun _ => rfl⟩
  · simp only [u, Result.toState_getReg, blkL1.res, RegFile.get, E.eval, BinOp.eval, h23,
      show (0x1a000#64 : Word) + 80#64 = 0x1a050#64 from rfl, hslot']
    exact heap_sub1 hk1
  · simp only [u, Result.toState_getReg, blkL1.res, RegFile.get, E.eval, BinOp.eval, h22,
      show (0x1000#64 : Word) + 240#64 = 0x10f0#64 from rfl, hlf']
    exact lfN_l1 p.lf1.isLt
private theorem layer2_setup {im : Image} (hc : CodeAt im 0x1c24 pathsCode)
    {s : MachineState} {p : HTPos} {k2 : Nat}
    (hk2 : k2 < 26) (hp : s.pc = pcP 36)
    (h22 : s.getReg .x22 = 0x1000#64) (h23 : s.getReg .x23 = 0x1a000#64)
    (hslot : s.getMem (Carry.slot 2) = w (Retry.recordAt 2 k2))
    (hlf : s.getMem (ADDR_POS + w 24) = w (p.leafAt 2)) :
    ∃ u, SafeSteps im s 9 9 u ∧
      u.pc = pcP 57 ∧ u.getReg .x9 = w (Retry.heap 2 k2) ∧
      u.getReg .x13 = w (htCarryT 2) ∧ u.getReg .x18 = w (HtS.lfN 2 (p.leafAt 2)) ∧
      u.getReg .x21 = pcP 45 ∧
      RegsPreserved [.x5, .x9, .x13, .x18, .x21] s u ∧ ∀ a, u.getMem a = s.getMem a := by
  have hob : obligsSafe blkL2.res s := by
    simp only [obligsSafe, blkL2.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval, h22, h23]
    decide
  have hst := step_blk blkL2 hc (by decide) hp hob
  set u := blkL2.res.toState s
  have hslot' : s.getMem 0x1a058#64 = w (Retry.recordAt 2 k2) := hslot
  have hlf' : s.getMem 0x10f8#64 = w (p.leafAt 2) := hlf
  refine ⟨u, hst, rfl, ?_, rfl, ?_, rfl, SymState.regsPreserved rfl s _, fun _ => rfl⟩
  · simp only [u, Result.toState_getReg, blkL2.res, RegFile.get, E.eval, BinOp.eval, h23,
      show (0x1a000#64 : Word) + 88#64 = 0x1a058#64 from rfl, hslot']
    exact heap_sub2 hk2
  · simp only [u, Result.toState_getReg, blkL2.res, RegFile.get, E.eval, BinOp.eval, h22,
      show (0x1000#64 : Word) + 248#64 = 0x10f8#64 from rfl, hlf']
    exact lfN_l2 p.lf2.isLt
private theorem layer3_setup {im : Image} (hc : CodeAt im 0x1c24 pathsCode)
    {s : MachineState} {p : HTPos}
    (hp : s.pc = pcP 45) (h22 : s.getReg .x22 = 0x1000#64)
    (hlf : s.getMem (ADDR_POS + w 32) = w (p.leafAt 3)) :
    ∃ u, SafeSteps im s 10 10 u ∧
      u.pc = pcP 57 ∧ u.getReg .x9 = w 0x20000 ∧
      u.getReg .x13 = w (htCarryT 3) ∧ u.getReg .x18 = w (HtS.lfN 3 (p.leafAt 3)) ∧
      u.getReg .x21 = pcP 55 ∧
      RegsPreserved [.x5, .x6, .x9, .x13, .x18, .x21] s u ∧ ∀ a, u.getMem a = s.getMem a := by
  have hob : obligsSafe blkL3.res s := by
    simp only [obligsSafe, blkL3.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval, h22]
    decide
  have hst := step_blk blkL3 hc (by decide) hp hob
  set u := blkL3.res.toState s
  have hlf' : s.getMem 0x1100#64 = w (p.leafAt 3) := hlf
  refine ⟨u, hst, rfl, rfl, rfl, ?_, rfl, SymState.regsPreserved rfl s _, fun _ => rfl⟩
  simp only [u, Result.toState_getReg, blkL3.res, RegFile.get, E.eval, BinOp.eval, h22,
    show (0x1000#64 : Word) + 256#64 = 0x1100#64 from rfl, hlf']
  exact lfN_l3 p.lf3.isLt
private theorem epi_run {im : Image} (hc : CodeAt im 0x1c24 pathsCode)
    {s : MachineState} (hp : s.pc = pcP 55) :
    ∃ t, SafeSteps im s 2 2 t ∧ t.pc = 0x1d88#64 ∧ ∀ a, t.getMem a = s.getMem a :=
  ⟨_, step_blk blkEpi hc (by decide) hp trivial, rfl, fun _ => rfl⟩
theorem paths_main {im : Image} (hc : CodeAt im 0x1c24 pathsCode) : PathsSpec im := by
  intro hcarry p gd sk msg top x fuel i j cache w2 w1 w0 a2 a1 a0 s ds hret hpc
  obtain ⟨k0, hk0, hptr0, hwin0⟩ := hret.zero.record
  obtain ⟨k1, hk1, hptr1, hwin1⟩ := hret.one.record
  obtain ⟨k2, hk2, hptr2, hwin2⟩ := hret.two.record
  obtain ⟨ls0, ls1, ls2, ls3, ls4, h01, h12, h23, h34⟩ := laySlot_facts gd.pos
  have hroom0 := heap_retry_room (l := 0) (by decide) hk0
  have hroom1 := heap_retry_room (l := 1) (by decide) hk1
  have hroom2 := heap_retry_room (l := 2) (by decide) hk2
  have hroom3 := heap3_room
  have hpa0 := pathAt_of_pair gd.pos (l := 0) (by decide) hwin0.pair
  have hpa1 := pathAt_of_pair gd.pos (l := 1) (by decide) hwin1.pair
  have hpa2 := pathAt_of_pair gd.pos (l := 2) (by decide) hwin2.pair
  have hpa3 := pathAt_of_pair gd.pos (l := 3) (by decide) hret.saved.heap
  let L := layers gd.pos top w2 w1 w0 a2 a1 a0 ds
  have frame_pa {u v : MachineState} {l heap : Nat} {q : VT × VT}
      (hl : l < 4) (hr : HeapRoom heap l) (hm : MemEqOutside (actualWrites gd.pos) u v)
      (hpa : HtS.PathAt u (w heap) (HtS.lfN l (gd.pos.leafAt l)) (pathLen l (gd.pos.leafAt l))
        (authPath l (gd.pos.leafAt l) q)) :
      HtS.PathAt v (w heap) (HtS.lfN l (gd.pos.leafAt l)) (pathLen l (gd.pos.leafAt l))
        (authPath l (gd.pos.leafAt l) q) := by
    obtain ⟨_, hehi, _, hnle⟩ := lfN_bounds hl (HtS.leaf_bound gd.pos hl)
    have hpow : 2 ^ (pathLen l (gd.pos.leafAt l) + 1) ≤ 2 ^ (htHeight l + 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    exact pathAt_frame hm hr.1 (by have := hr.2.2; omega) hehi (actualWrites_lt_20000 gd.pos) hpa
  obtain ⟨s0, st0, p0, s0_x8, s0_x19, s0_x20, s0_x22, s0_x23, s0_ctr, m0⟩ :=
    pro_run hc hpc hret.digest.uLog
  obtain ⟨u0, stu0, pu0, u0_x9, u0_x13, u0_x18, u0_x21, ru0, mu0⟩ :=
    layer0_setup hc hk0 p0 s0_x22 s0_x23
      ((actualWrites_keep_slot (l := 0) m0).trans hptr0)
      ((actualWrites_keep_leaf (l := 0) (by decide) m0).trans (hret.digest.leaf 0 (by decide)))
  obtain ⟨s1, k_0, c_0, hk_0, hc_0, st1, p1, s1_x8, s1_x19, s1_x20, s1_x22, s1_x23,
      s1_non, s1_rem, s1_path, m1_sub⟩ :=
    open_path_run hc hcarry (p := gd.pos) (l := 0) (slot0 := laySlot gd.pos 0) (o := L 0)
      (by decide) hroom0 (by omega)
      (frame_pa (by decide) hroom0 (m0.trans (fun a _ => mu0 a)) hpa0) rfl rfl pu0 (by decide)
      ((ru0 .x8 (by decide)).trans s0_x8) u0_x9 u0_x13 u0_x18
      ((ru0 .x19 (by decide)).trans s0_x19) ((ru0 .x20 (by decide)).trans s0_x20) u0_x21
  have m1_full : MemEqOutside (subWrites 0 (laySlot gd.pos 0) (pathLen 0 (gd.pos.leafAt 0) - 1)) s0 s1 :=
    fun a ha => (m1_sub a ha).trans (mu0 a)
  have m01 : MemEqOutside (actualWrites gd.pos) s s1 :=
    m0.trans (m1_full.mono (subWrites_sub_actualWrites gd.pos (by decide)))
  have s1_ctr := ctr_keep (by decide) s0_ctr m1_full
  have s1_pm0 : PathMem s1 gd.pos 0 (L 0) := ⟨s1_ctr 0 (by decide), s1_non, s1_rem, s1_path⟩
  rw [ls1] at s1_x19
  obtain ⟨u1, stu1, pu1, u1_x9, u1_x13, u1_x18, u1_x21, ru1, mu1⟩ :=
    layer1_setup hc hk1 p1 (s1_x22.trans ((ru0 .x22 (by decide)).trans s0_x22))
      (s1_x23.trans ((ru0 .x23 (by decide)).trans s0_x23))
      ((actualWrites_keep_slot (l := 1) m01).trans hptr1)
      ((actualWrites_keep_leaf (l := 1) (by decide) m01).trans (hret.digest.leaf 1 (by decide)))
  obtain ⟨s2, k_1, c_1, hk_1, hc_1, st2, p2, s2_x8, s2_x19, s2_x20, s2_x22, s2_x23,
      s2_non, s2_rem, s2_path, m2_sub⟩ :=
    open_path_run hc hcarry (p := gd.pos) (l := 1) (slot0 := laySlot gd.pos 1) (o := L 1)
      (by decide) hroom1 (by omega)
      (frame_pa (by decide) hroom1 (m01.trans (fun a _ => mu1 a)) hpa1) rfl rfl pu1 (by decide)
      ((ru1 .x8 (by decide)).trans s1_x8) u1_x9 u1_x13 u1_x18
      ((ru1 .x19 (by decide)).trans s1_x19) ((ru1 .x20 (by decide)).trans s1_x20) u1_x21
  have m2_full : MemEqOutside (subWrites 1 (laySlot gd.pos 1) (pathLen 1 (gd.pos.leafAt 1) - 1)) s1 s2 :=
    fun a ha => (m2_sub a ha).trans (mu1 a)
  have m02 : MemEqOutside (actualWrites gd.pos) s s2 :=
    m01.trans (m2_full.mono (subWrites_sub_actualWrites gd.pos (by decide)))
  have s2_ctr := ctr_keep (by decide) s1_ctr m2_full
  have s2_pm0 : PathMem s2 gd.pos 0 (L 0) := pathMem_keep (by decide) (by decide) m2_full s1_pm0
  have s2_pm1 : PathMem s2 gd.pos 1 (L 1) := ⟨s2_ctr 1 (by decide), s2_non, s2_rem, s2_path⟩
  rw [ls2] at s2_x19
  obtain ⟨u2, stu2, pu2, u2_x9, u2_x13, u2_x18, u2_x21, ru2, mu2⟩ :=
    layer2_setup hc hk2 p2
      (s2_x22.trans ((ru1 .x22 (by decide)).trans (s1_x22.trans ((ru0 .x22 (by decide)).trans s0_x22))))
      (s2_x23.trans ((ru1 .x23 (by decide)).trans (s1_x23.trans ((ru0 .x23 (by decide)).trans s0_x23))))
      ((actualWrites_keep_slot (l := 2) m02).trans hptr2)
      ((actualWrites_keep_leaf (l := 2) (by decide) m02).trans (hret.digest.leaf 2 (by decide)))
  obtain ⟨s3, k_2, c_2, hk_2, hc_2, st3, p3, s3_x8, s3_x19, s3_x20, s3_x22, _,
      s3_non, s3_rem, s3_path, m3_sub⟩ :=
    open_path_run hc hcarry (p := gd.pos) (l := 2) (slot0 := laySlot gd.pos 2) (o := L 2)
      (by decide) hroom2 (by omega)
      (frame_pa (by decide) hroom2 (m02.trans (fun a _ => mu2 a)) hpa2) rfl rfl pu2 (by decide)
      ((ru2 .x8 (by decide)).trans s2_x8) u2_x9 u2_x13 u2_x18
      ((ru2 .x19 (by decide)).trans s2_x19) ((ru2 .x20 (by decide)).trans s2_x20) u2_x21
  have m3_full : MemEqOutside (subWrites 2 (laySlot gd.pos 2) (pathLen 2 (gd.pos.leafAt 2) - 1)) s2 s3 :=
    fun a ha => (m3_sub a ha).trans (mu2 a)
  have m03 : MemEqOutside (actualWrites gd.pos) s s3 :=
    m02.trans (m3_full.mono (subWrites_sub_actualWrites gd.pos (by decide)))
  have s3_ctr := ctr_keep (by decide) s2_ctr m3_full
  have s3_pm0 : PathMem s3 gd.pos 0 (L 0) := pathMem_keep (by decide) (by decide) m3_full s2_pm0
  have s3_pm1 : PathMem s3 gd.pos 1 (L 1) := pathMem_keep (by decide) (by decide) m3_full s2_pm1
  have s3_pm2 : PathMem s3 gd.pos 2 (L 2) := ⟨s3_ctr 2 (by decide), s3_non, s3_rem, s3_path⟩
  rw [ls3] at s3_x19
  obtain ⟨u3, stu3, pu3, u3_x9, u3_x13, u3_x18, u3_x21, ru3, mu3⟩ :=
    layer3_setup hc p3
      (s3_x22.trans ((ru2 .x22 (by decide)).trans
        (s2_x22.trans ((ru1 .x22 (by decide)).trans (s1_x22.trans ((ru0 .x22 (by decide)).trans s0_x22))))))
      ((actualWrites_keep_leaf (l := 3) (by decide) m03).trans (hret.digest.leaf 3 (by decide)))
  obtain ⟨s4, k_3, c_3, hk_3, hc_3, st4, p4, _, _, _, _, _,
      s4_non, s4_rem, s4_path, m4_sub⟩ :=
    open_path_run hc hcarry (p := gd.pos) (l := 3) (slot0 := laySlot gd.pos 3) (o := L 3)
      (by decide) hroom3 (by omega)
      (frame_pa (by decide) hroom3 (m03.trans (fun a _ => mu3 a)) hpa3) rfl rfl pu3 (by decide)
      ((ru3 .x8 (by decide)).trans s3_x8) u3_x9 u3_x13 u3_x18
      ((ru3 .x19 (by decide)).trans s3_x19) ((ru3 .x20 (by decide)).trans s3_x20) u3_x21
  have m4_full : MemEqOutside (subWrites 3 (laySlot gd.pos 3) (pathLen 3 (gd.pos.leafAt 3) - 1)) s3 s4 :=
    fun a ha => (m4_sub a ha).trans (mu3 a)
  have m04 : MemEqOutside (actualWrites gd.pos) s s4 :=
    m03.trans (m4_full.mono (subWrites_sub_actualWrites gd.pos (by decide)))
  have s4_ctr := ctr_keep (by decide) s3_ctr m4_full
  have s4_pm0 : PathMem s4 gd.pos 0 (L 0) := pathMem_keep (by decide) (by decide) m4_full s3_pm0
  have s4_pm1 : PathMem s4 gd.pos 1 (L 1) := pathMem_keep (by decide) (by decide) m4_full s3_pm1
  have s4_pm2 : PathMem s4 gd.pos 2 (L 2) := pathMem_keep (by decide) (by decide) m4_full s3_pm2
  have s4_pm3 : PathMem s4 gd.pos 3 (L 3) := ⟨s4_ctr 3 (by decide), s4_non, s4_rem, s4_path⟩
  obtain ⟨t, st5, pt, mt⟩ := epi_run hc p4
  have m_final : MemEqOutside (pathWrites gd.pos) s t :=
    (m04.trans (fun a _ => mt a)).mono (actualWrites_sub_pathWrites gd.pos)
  have lift_pm {l : Nat} (h : PathMem s4 gd.pos l (L l)) : PathMem t gd.pos l (L l) :=
    ⟨(mt _).trans h.ctr, (mt _).trans h.nonce, ⟨(mt _).trans h.rem.1, (mt _).trans h.rem.2⟩,
      fun j hj => ⟨(mt _).trans (h.path j hj).1, (mt _).trans (h.path j hj).2.1,
        (mt _).trans (h.path j hj).2.2⟩⟩
  refine ⟨t, 15 + 8 + k_0 + 13 + k_1 + 9 + k_2 + 10 + k_3 + 2,
    15 + 8 + c_0 + 13 + c_1 + 9 + c_2 + 10 + c_3 + 2, by omega, by omega,
    SafeSteps.of_eq (((((((((st0.trans stu0).trans st1).trans stu1).trans st2).trans stu2).trans
      st3).trans stu3).trans st4).trans st5) (by omega) (by omega),
    pt, m_final, fun l hl => ?_⟩
  interval_cases l
  · exact lift_pm s4_pm0
  · exact lift_pm s4_pm1
  · exact lift_pm s4_pm2
  · exact lift_pm s4_pm3
end RvsPathsP
theorem paths_run {im : Image} (hc : CodeAt im 0x1c24 pathsCode) : PathsSpec im :=
  RvsPathsP.paths_main hc
end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final
end
section
namespace ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795 (Node)
open ShrincsGolfCandidate.S2769.Machine.SignVmSafe
open Sr Sr.Packed Sr.UO Sr.UO.Guard.Grid
open Ntt.Pass (w)
open Starts (Parts)
set_option maxRecDepth 8000
def chainsCode : List (BitVec 32) := [
  0x00002537#32, --  0 (0x6bac): lui a0, 0x2
  0x5e050513#32, --  1 (0x6d30): addi a0, a0, 0x5e0       (slotA 47 = 0x25e0)
  0x000285b7#32, --  2 (0x6d34): lui a1, 0x28             (activeBase 0 = 0x28000)
  0x00001637#32, --  3 (0x6d38): lui a2, 0x1
  0x26060613#32, --  4 (0x6d3c): addi a2, a2, 0x260       (ADDR_WOTS_DIGS = 0x1260)
  0x00000693#32, --  5 (0x6d40): addi a3, x0, 0           (c = 0)
  0x01500713#32, --  6 (0x6d44): addi a4, x0, 21          (htL 0)
  0x03600793#32, --  7 (0x6d48): addi a5, x0, 54          (htW 0)
  0x00c00813#32, --  8 (0x6d4c): addi a6, x0, 12          (cuts 0)
  0x0e0000ef#32, --  9 (0x6d50): jal x1, +224 (idx 65)
  0x0001a2b7#32, -- 10 (0x6d54): lui t0, 0x1a
  0x0482b603#32, -- 11 (0x6d58): ld a2, 0x48(t0)          (Carry.slot 0 = 0x1a048)
  0x00860613#32, -- 12 (0x6d5c): addi a2, a2, 8
  0x00000693#32, -- 13 (0x6d60): addi a3, x0, 0
  0x01600713#32, -- 14 (0x6d64): addi a4, x0, 22          (htL 1)
  0x02b00793#32, -- 15 (0x6d68): addi a5, x0, 43          (htW 1)
  0x00200813#32, -- 16 (0x6d6c): addi a6, x0, 2           (htCut 1)
  0x0c0000ef#32, -- 17 (0x6d70): jal x1, +192 (idx 65)
  0x0001a2b7#32, -- 18 (0x6d74): lui t0, 0x1a
  0x0502b603#32, -- 19 (0x6d78): ld a2, 0x50(t0)          (Carry.slot 1 = 0x1a050)
  0x00860613#32, -- 20 (0x6d7c): addi a2, a2, 8
  0x00000693#32, -- 21 (0x6d80): addi a3, x0, 0
  0x01500713#32, -- 22 (0x6d84): addi a4, x0, 21          (htL 2)
  0x03600793#32, -- 23 (0x6d88): addi a5, x0, 54          (htW 2)
  0x00100813#32, -- 24 (0x6d8c): addi a6, x0, 1           (htCut 2)
  0x0a0000ef#32, -- 25 (0x6d90): jal x1, +160 (idx 65)
  0x000012b7#32, -- 26 (0x6d94): lui t0, 0x1
  0x1002b583#32, -- 27 (0x6d98): ld a1, 0x100(t0)         (gd.pos.leafAt 3 at 0x1100)
  0x3b200293#32, -- 28 (0x6d9c): addi t0, x0, 946         (22 * 43)
  0x025585b3#32, -- 29 (0x6da0): mul a1, a1, t0           (lf3 * 946)
  0x0001a2b7#32, -- 30 (0x6da4): lui t0, 0x1a
  0x0582b603#32, -- 31 (0x6da8): ld a2, 0x58(t0)          (Carry.slot 2 = 0x1a058)
  0x00860613#32, -- 32 (0x6dac): addi a2, a2, 8
  0x00000693#32, -- 33 (0x6db0): addi a3, x0, 0
  0x01600713#32, -- 34 (0x6db4): addi a4, x0, 22          (htL 3)
  0x001007b7#32, -- 35 (0x6db8): lui a5, 0x100            (0x100000)
  0x006f2837#32, -- 36 (0x6dbc): lui a6, 0x6f2
  0x78080813#32, -- 37 (0x6dc0): addi a6, a6, 0x780       (SFit.bitmap = 0x6f2780)
  0x00063283#32, -- 38 (0x6dc4): ld t0, 0(a2)             (d)
  0x02a00313#32, -- 39 (0x6dc8): addi t1, x0, 42
  0x0062b3b3#32, -- 40 (0x6dcc): sltu t2, t0, t1
  0x407003b3#32, -- 41 (0x6dd0): sub t2, x0, t2
  0x40530333#32, -- 42 (0x6dd4): sub t1, t1, t0
  0x00737333#32, -- 43 (0x6dd8): and t1, t1, t2           (j = satSub 42 d)
  0x00658333#32, -- 44 (0x6ddc): add t1, a1, t1           (idx = chainIdx + j)
  0x00431393#32, -- 45 (0x6de0): slli t2, t1, 4           (16 * idx)
  0x007783b3#32, -- 46 (0x6de4): add t2, a5, t2           (dataAddr idx)
  0x00635293#32, -- 47 (0x6de8): srli t0, t1, 6           (idx / 64)
  0x00329293#32, -- 48 (0x6dec): slli t0, t0, 3           (8 * (idx / 64))
  0x005802b3#32, -- 49 (0x6df0): add t0, a6, t0           (bitAddr idx)
  0x0003be03#32, -- 50 (0x6df4): ld t3, 0(t2)             (lo0)
  0x0083be83#32, -- 51 (0x6df8): ld t4, 8(t2)             (lo1)
  0x0002bf03#32, -- 52 (0x6dfc): ld t5, 0(t0)             (bitmap word)
  0x006f5f33#32, -- 53 (0x6e00): srl t5, t5, t1           (bitmap word >>> (idx % 64))
  0x001f7f13#32, -- 54 (0x6e04): andi t5, t5, 1           (hiBit)
  0x01c53023#32, -- 55 (0x6e08): sd t3, 0(a0)
  0x01d53423#32, -- 56 (0x6e0c): sd t4, 8(a0)
  0x01e53823#32, -- 57 (0x6e10): sd t5, 16(a0)
  0x02b58593#32, -- 58 (0x6e14): addi a1, a1, 43
  0x02050513#32, -- 59 (0x6e18): addi a0, a0, 32
  0x00860613#32, -- 60 (0x6e1c): addi a2, a2, 8
  0x00168693#32, -- 61 (0x6e20): addi a3, a3, 1
  0xfae6e0e3#32, -- 62 (0x6e24): bltu a3, a4, -96 (idx 38)
  0x000022b7#32, -- 63: lui x5, 0x2
  0xef828067#32, -- 64: jalr x0, x5, -264 (0x1ef8)
  0x0106b2b3#32, -- 65 (0x6e30): sltu t0, a3, a6
  0x405782b3#32, -- 66 (0x6e34): sub t0, a5, t0           (width = W - (c < cut))
  0xfff28313#32, -- 67 (0x6e38): addi t1, t0, -1          (top = width - 1)
  0x00063383#32, -- 68 (0x6e3c): ld t2, 0(a2)             (d)
  0x0063be33#32, -- 69 (0x6e40): sltu t3, t2, t1
  0x41c00e33#32, -- 70 (0x6e44): sub t3, x0, t3
  0x40730333#32, -- 71 (0x6e48): sub t1, t1, t2
  0x01c37333#32, -- 72 (0x6e4c): and t1, t1, t3           (j = satSub top d)
  0x00431393#32, -- 73 (0x6e50): slli t2, t1, 4           (16 * j)
  0x00331e13#32, -- 74 (0x6e54): slli t3, t1, 3           (8 * j)
  0x01c383b3#32, -- 75 (0x6e58): add t2, t2, t3           (24 * j)
  0x007583b3#32, -- 76 (0x6e5c): add t2, a1, t2           (src = srcBase + 24 * j)
  0x0003be03#32, -- 77 (0x6e60): ld t3, 0(t2)
  0x0083be83#32, -- 78 (0x6e64): ld t4, 8(t2)
  0x0103bf03#32, -- 79 (0x6e68): ld t5, 16(t2)
  0x01c53023#32, -- 80 (0x6e6c): sd t3, 0(a0)
  0x01d53423#32, -- 81 (0x6e70): sd t4, 8(a0)
  0x01e53823#32, -- 82 (0x6e74): sd t5, 16(a0)
  0x00429393#32, -- 83 (0x6e78): slli t2, t0, 4           (16 * width)
  0x00329e13#32, -- 84 (0x6e7c): slli t3, t0, 3           (8 * width)
  0x01c383b3#32, -- 85 (0x6e80): add t2, t2, t3           (24 * width)
  0x007585b3#32, -- 86 (0x6e84): add a1, a1, t2           (srcBase += 24 * width)
  0x02050513#32, -- 87 (0x6e88): addi a0, a0, 32          (dst += 32)
  0x00860613#32, -- 88 (0x6e8c): addi a2, a2, 8           (digPtr += 8)
  0x00168693#32, -- 89 (0x6e90): addi a3, a3, 1           (c += 1)
  0xf8e6eee3#32, -- 90 (0x6e94): bltu a3, a4, -100 (idx 65)
  0x00008067#32  -- 91 (0x6e98): jalr x0, x1, 0           (ret)
]
theorem chains_fits : chainsCode.length ≤ 92 := by decide
namespace RvsChains
open ShrincsGolfCandidate.S2795 (nodeLo0 nodeLo1 nodeHiBit)
abbrev pcC (i : Nat) : Word := 0x1d88#64 + BitVec.ofNat 64 (4 * i)
abbrev cc (i n : Nat) := (chainsCode.drop i).take n
shrincs_block bL0     := symRun {} (cc  0 10) (pcC  0) 10
shrincs_block bL1     := symRun {} (cc 10  8) (pcC 10)  8
shrincs_block bL2     := symRun {} (cc 18  8) (pcC 18)  8
shrincs_block bL3Init := symRun {} (cc 26 12) (pcC 26) 12
shrincs_block bT3A    := symRun {} (cc 38 12) (pcC 38) 12
shrincs_block bT3B    := symRun {} (cc 50 13) (pcC 50) 13
shrincs_block bExit   := symRun {} (cc 63  2) (pcC 63)  2
shrincs_block bActA   := symRun {} (cc 65 12) (pcC 65) 12
shrincs_block bActB   := symRun {} (cc 77 14) (pcC 77) 14
private theorem blk {im : Image} {s : MachineState} {cfg : Config} {i k f : Nat} {r : Result}
    (hr : symRun cfg (cc i k) (pcC i) f = some r)
    (hc : CodeAt im 0x1d88 chainsCode) (hk : i + k ≤ 92) (hpc : s.pc = pcC i) (ho : obligsSafe r s)
    (hcs : symRunConstSafe cfg (cc i k) (pcC i) f SymState.init = true := by decide) :
    SafeSteps im s r.steps r.cycles (r.toState s) :=
  symRun_safe_sound hr (CodeAt.sub hc i k hk) s hpc ho hcs
private theorem valid_ofNat {a : Nat} (h8 : a % 8 = 0) (hhi : a + 8 ≤ VM_LO) :
    safeAccessValid (w a) 8 = true :=
  safeAccessValid_of_align8 h8 (by unfold VM_LO MEMORY_BYTES at *; omega) (Or.inl (by unfold VM_LO at *; omega))
private theorem ult_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ult (w a) (w b) = decide (a < b) := by
  simp only [BitVec.ult, w, bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb]
private theorem satSub_bv {T D : Nat} (hT : T < 2 ^ 64) (hD : D < 2 ^ 64) :
    (w T - w D) &&& (0#64 - if BitVec.ult (w D) (w T) then 1 else 0) = w (T - D) := by
  rw [ult_ofNat hD hT]
  by_cases h : D < T
  · rw [decide_eq_true h, if_pos rfl]
    change (w T - w D) &&& BitVec.allOnes 64 = w (T - D)
    rw [BitVec.and_allOnes]
    exact bv_ofNat_sub (by omega) hT
  · rw [decide_eq_false h, if_neg Bool.false_ne_true]
    simp [show T - D = 0 by omega]
private theorem width_bv {W c cut : Nat} (hW : 1 ≤ W) (hW64 : W < 2 ^ 64)
    (hc : c < 2 ^ 64) (hcut : cut < 2 ^ 64) :
    w W - (if BitVec.ult (w c) (w cut) then 1 else 0) =
      w (W - if c < cut then 1 else 0) := by
  rw [ult_ofNat hc hcut]
  by_cases h : c < cut
  · rw [decide_eq_true h, if_pos rfl, if_pos h]
    exact bv_ofNat_sub hW hW64
  · rw [decide_eq_false h, if_neg Bool.false_ne_true, if_neg h, Nat.sub_zero]
    simp
private theorem add_neg1_bv {x : Nat} (hx : 1 ≤ x) (hx64 : x < 2 ^ 64) :
    w x + 18446744073709551615#64 = w (x - 1) := by
  have h1 : (18446744073709551615#64 : Word) = -1#64 := rfl
  rw [h1, ← BitVec.sub_eq_add_neg]
  exact bv_ofNat_sub hx hx64
private theorem shl_ofNat {x k : Nat} (h : x * 2 ^ k < 2 ^ 64) :
    w x <<< k = w (x * 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  have hx : x < 2 ^ 64 := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (pow_pos (by decide) _)) h
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, w, bv_ofNat_toNat_of_lt hx,
    Nat.mod_eq_of_lt h, bv_ofNat_toNat_of_lt h]
private theorem shr_ofNat {x k : Nat} (hx : x < 2 ^ 64) :
    w x >>> k = w (x / 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  have hq : x / 2 ^ k < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) hx
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, w,
    bv_ofNat_toNat_of_lt hx, bv_ofNat_toNat_of_lt hq]
private theorem mul24_bv {x : Nat} (hx : 24 * x < 2 ^ 64) :
    (w x <<< 4) + (w x <<< 3) = w (24 * x) := by
  rw [shl_ofNat (by omega), shl_ofNat (by omega), w, w, w, bv_ofNat_add]
  congr 1; omega
private theorem div64_mul8_bv {x : Nat} (hx : x < 2 ^ 64) :
    (w x >>> 6) <<< 3 = w (8 * (x / 64)) := by
  rw [shr_ofNat hx, shl_ofNat (by omega)]
  congr 1; omega
private theorem hiBit_extract {bw : Word} {idx : Nat} {z : Node}
    (hidx : idx < 2 ^ 64) (hbit : bw.getLsbD (idx % 64) = z.getLsbD 128) :
    (bw >>> ((w idx).toNat % 64)) &&& 1#64 = w (nodeHiBit z) := by
  rw [w, bv_ofNat_toNat_of_lt hidx]
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
  by_cases h0 : i = 0
  · subst h0
    rw [Nat.add_zero, hbit]
    unfold nodeHiBit
    cases z.getLsbD 128 <;> decide
  · have h1 : (1#64 : Word).getLsbD i = false := by
      rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
      simp only [BitVec.toNat_ofNat]
      have : 1 / 2 ^ i = 0 := Nat.div_eq_of_lt (Nat.one_lt_pow h0 (by decide))
      rw [this]; decide
    have h2 : (w (nodeHiBit z)).getLsbD i = false := by
      unfold nodeHiBit
      cases z.getLsbD 128
      · simp only [Bool.false_eq_true, ↓reduceIte, w]; exact BitVec.getLsbD_zero
      · simp only [↓reduceIte, w]; exact h1
    rw [h1, Bool.and_false, h2]
private theorem memEqOutside_of_slot {s t : MachineState} {m lo hi : Nat}
    (hlo : lo ≤ m) (hhi : m < hi) (hhi200 : hi ≤ 200)
    (hmem : ∀ a : Word, a ≠ w (slotA m) → a ≠ w (slotA m + 8) → a ≠ w (slotA m + 16) →
      t.getMem a = s.getMem a) :
    MemEqOutside [(slotA lo, slotA hi)] s t := by
  intro a ha
  have hout := ha _ (List.mem_singleton_self _)
  apply hmem <;> (intro h; subst a; simp only [w, slotA,
    bv_ofNat_toNat_of_lt (by omega : 0x2000 + 32 * m < 2 ^ 64),
    bv_ofNat_toNat_of_lt (by omega : 0x2000 + 32 * m + 8 < 2 ^ 64),
    bv_ofNat_toNat_of_lt (by omega : 0x2000 + 32 * m + 16 < 2 ^ 64)] at hout; omega)
private theorem nodeAt_frame_slot {s t : MachineState} {m lo hi : Nat} {nd : Node}
    (hm : m < lo ∨ hi ≤ m) (hm200 : m < 200)
    (hfr : MemEqOutside [(slotA lo, slotA hi)] s t)
    (hnd : NodeAt s (w (slotA m)) nd) : NodeAt t (w (slotA m)) nd := by
  refine ⟨(hfr _ ?_).trans hnd.1, (hfr _ ?_).trans hnd.2.1, (hfr _ ?_).trans hnd.2.2⟩
  · intro r hr; rw [List.mem_singleton.mp hr]
    simp only [w, slotA, bv_ofNat_toNat_of_lt (by omega : 0x2000 + 32 * m < 2 ^ 64)]; omega
  · intro r hr; rw [List.mem_singleton.mp hr]
    rw [show w (slotA m) + 8#64 = w (slotA m + 8) from bv_ofNat_add _ 8]
    simp only [w, slotA, bv_ofNat_toNat_of_lt (by omega : 0x2000 + 32 * m + 8 < 2 ^ 64)]; omega
  · intro r hr; rw [List.mem_singleton.mp hr]
    rw [show w (slotA m) + 16#64 = w (slotA m + 16) from bv_ofNat_add _ 16]
    simp only [w, slotA, bv_ofNat_toNat_of_lt (by omega : 0x2000 + 32 * m + 16 < 2 ^ 64)]; omega
private theorem memEqOutside_grow {s t : MachineState} {a b c d : Nat}
    (h1 : c ≤ a) (h2 : b ≤ d) (h : MemEqOutside [(a, b)] s t) :
    MemEqOutside [(c, d)] s t :=
  h.mono fun _ hx _ hr => by
    have := hx _ (List.mem_singleton_self _)
    rw [List.mem_singleton.mp hr]; omega
private theorem layer_params (l : Fin 3) :
    47 ≤ 1 + htChainOff l ∧ 1 + htChainOff l + htL l ≤ 133 ∧
    htL l ≤ 22 ∧ htW l ≤ 54 ∧ 2 ≤ htW l ∧ PairedVerify.NewRow.cuts l ≤ 12 ∧
    Fold91.Trace.isTop (Winner.layer l) = false ∧
    (Fold91.row91 (Winner.layer l)).size = htL l := by
  fin_cases l <;> decide
private theorem offset_le_count (l : Fin 3) {c : Nat} (hc : c ≤ htL l) :
    Fold91.Trace.offset (Winner.layer l) c ≤ SFit.activeCount l := by
  have hsz := (layer_params l).2.2.2.2.2.2.2
  have hmono := Fold91.Trace.offset_mono (Winner.layer l) (i := c) (j := htL l) hc
  have hcnt := Fold91.Trace.count (Winner.layer l)
  rw [hsz] at hcnt
  exact hmono.trans (le_of_eq hcnt)
private theorem offset_succ_eq (l : Fin 3) (c : Nat) :
    Fold91.Trace.offset (Winner.layer l) (c + 1) =
      Fold91.Trace.offset (Winner.layer l) c + PairedVerify.NewRow.width l c := by
  rw [Fold91.Trace.offset, Nat.add_assoc, Fold91.Trace.width]
private theorem recorded_keep_slot {l : Fin 3} {lf : Nat} {a : Active} {s t : MachineState}
    {lo hi : Nat} (hhi : hi ≤ 133)
    (hfr : MemEqOutside [(slotA lo, slotA hi)] s t)
    (hrec : Fold91.Trace.Recorded (Winner.layer l) lf a s) :
    Fold91.Trace.Recorded (Winner.layer l) lf a t := by
  obtain ⟨_, _, _, _, _, _, htop, _⟩ := layer_params l
  obtain ⟨hroom, _, htopEnd⟩ := SFit.active_room l l.isLt
  refine ⟨hrec.len, hrec.size, fun c hc j hj => ?_⟩
  have hp := hrec.point c hc j hj
  simp only [Fold91.Trace.Point, htop, Bool.false_eq_true, ↓reduceIte,
    Fold91.Trace.first, Nat.zero_add] at hp ⊢
  change c < htL l at hc
  change j < PairedVerify.NewRow.width l c at hj
  have hoff : Fold91.Trace.offset (Winner.layer l) c + j < SFit.activeCount l := by
    have := offset_le_count l (show c + 1 ≤ htL l by omega)
    rw [offset_succ_eq] at this; omega
  have hbase : 0x28000 ≤ SFit.activeBase l := by fin_cases l <;> decide
  set addr := Fold91.Trace.wide (Winner.layer l) (Fold91.Trace.offset (Winner.layer l) c + j)
  have haddrEq : addr = SFit.activeBase l + 24 * (Fold91.Trace.offset (Winner.layer l) c + j) := rfl
  have haddrLo : 0x28000 ≤ addr := by rw [haddrEq]; omega
  have haddrHi : addr + 24 ≤ 0x3acf0 := by rw [haddrEq]; omega
  refine ⟨(hfr _ ?_).trans hp.1, (hfr _ ?_).trans hp.2.1, (hfr _ ?_).trans hp.2.2⟩
  · intro r hr; rw [List.mem_singleton.mp hr]
    simp only [Fold91.Trace.W, slotA, bv_ofNat_toNat_of_lt (by omega : addr < 2 ^ 64)]; omega
  · intro r hr; rw [List.mem_singleton.mp hr]
    rw [show Fold91.Trace.W addr + 8#64 = w (addr + 8) from bv_ofNat_add addr 8]
    simp only [w, slotA, bv_ofNat_toNat_of_lt (by omega : addr + 8 < 2 ^ 64)]; omega
  · intro r hr; rw [List.mem_singleton.mp hr]
    rw [show Fold91.Trace.W addr + 16#64 = w (addr + 16) from bv_ofNat_add addr 16]
    simp only [w, slotA, bv_ofNat_toNat_of_lt (by omega : addr + 16 < 2 ^ 64)]; omega
private theorem copyActive_step {im : Image} (hc : CodeAt im 0x1d88 chainsCode)
    (l : Fin 3) {lf c digBase : Nat} {a : Active} {ds : List Nat} {retPC : Word} {s : MachineState}
    (hclt : c < htL l)
    (hpc : s.pc = pcC 65)
    (hr1 : s.getReg .x1 = retPC)
    (h10 : s.getReg .x10 = w (slotA (1 + htChainOff l + c)))
    (h11 : s.getReg .x11 = w (SFit.activeBase l + 24 * Fold91.Trace.offset (Winner.layer l) c))
    (h12 : s.getReg .x12 = w (digBase + 8 * c))
    (h13 : s.getReg .x13 = w c)
    (h14 : s.getReg .x14 = w (htL l))
    (h15 : s.getReg .x15 = w (htW l))
    (h16 : s.getReg .x16 = w (PairedVerify.NewRow.cuts l))
    (hdigAl : digBase % 8 = 0)
    (hdigHi : digBase + 8 * htL l ≤ VM_LO)
    (hdigVal : ds.getD c 0 < htW l ∧ s.getMem (w (digBase + 8 * c)) = w (ds.getD c 0))
    (hrec : Fold91.Trace.Recorded (Winner.layer l) lf a s) :
    ∃ t, SafeSteps im s 26 26 t ∧
      t.pc = (if c + 1 < htL l then pcC 65 else pcC 91) ∧
      t.getReg .x1 = retPC ∧
      t.getReg .x10 = w (slotA (1 + htChainOff l + (c + 1))) ∧
      t.getReg .x11 = w (SFit.activeBase l + 24 * Fold91.Trace.offset (Winner.layer l) (c + 1)) ∧
      t.getReg .x12 = w (digBase + 8 * (c + 1)) ∧
      t.getReg .x13 = w (c + 1) ∧
      t.getReg .x14 = w (htL l) ∧
      t.getReg .x15 = w (htW l) ∧
      t.getReg .x16 = w (PairedVerify.NewRow.cuts l) ∧
      MemEqOutside [(slotA (1 + htChainOff l + c), slotA (1 + htChainOff l + (c + 1)))] s t ∧
      NodeAt t (w (slotA (1 + htChainOff l + c)))
        ((a.getD c []).getD (PairedVerify.NewRow.width l c - 1 - ds.getD c 0) 0) := by
  obtain ⟨hOffLo, hOffHi, hLle, hWle, hWge, hCutLe, htop, _⟩ := layer_params l
  obtain ⟨hroom, hbaseAl, hbaseHi⟩ := SFit.active_room l l.isLt
  have hWval : PairedVerify.NewRow.width l c = htW l - if c < PairedVerify.NewRow.cuts l then 1 else 0 := rfl
  have hWpos : 1 ≤ PairedVerify.NewRow.width l c := by rw [hWval]; split <;> omega
  have hWle' : PairedVerify.NewRow.width l c ≤ 54 := by rw [hWval]; omega
  set d := ds.getD c 0
  set j := PairedVerify.NewRow.width l c - 1 - d
  have hjlt : j < PairedVerify.NewRow.width l c := by omega
  have hoffNext : Fold91.Trace.offset (Winner.layer l) c + PairedVerify.NewRow.width l c ≤ SFit.activeCount l := by
    rw [← offset_succ_eq]; exact offset_le_count l (by omega)
  set idx := Fold91.Trace.offset (Winner.layer l) c + j
  have hidxLt : idx < SFit.activeCount l := by omega
  set src := SFit.activeBase l + 24 * idx
  have hsrcAl : src % 8 = 0 := by unfold src; omega
  have hsrcHi : src + 24 ≤ VM_LO := by unfold src VM_LO; omega
  set m := 1 + htChainOff l + c
  have hmLo : 47 ≤ m := by omega
  have hmHi : m < 133 := by omega
  have hdstAl : slotA m % 8 = 0 := by unfold slotA; omega
  have hdstHi : slotA m + 24 ≤ VM_LO := by unfold slotA VM_LO; omega
  have hoblA : obligsSafe bActA.res s := by
    simp only [obligsSafe, bActA.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval,
      BitVec.add_zero, h12]
    exact valid_ofNat (by omega) (by omega)
  have hstA := blk bActA hc (by decide) hpc hoblA
  set u := bActA.res.toState s
  have hu_pc : u.pc = pcC 77 := by
    simp only [u, Result.toState, SymState.toState_pc, bActA.res, E.eval]; decide
  have hu_mem : ∀ q, u.getMem q = s.getMem q := fun _ => rfl
  have hu_t0 : u.getReg .x5 = w (PairedVerify.NewRow.width l c) := by
    simp only [u, Result.toState, SymState.toState_getReg, bActA.res, RegFile.get, E.eval,
      BinOp.eval, h13, h15, h16]
    exact width_bv (by omega) (by omega) (by omega) (by omega)
  have hu_t1 : u.getReg .x6 = w j := by
    have hwEq := width_bv (W := htW l) (c := c) (cut := PairedVerify.NewRow.cuts l) (by omega) (by omega) (by omega) (by omega)
    have htopEq : w (PairedVerify.NewRow.width l c) + 18446744073709551615#64 = w (PairedVerify.NewRow.width l c - 1) :=
      add_neg1_bv hWpos (by omega)
    simp only [u, Result.toState, SymState.toState_getReg, bActA.res, RegFile.get, E.eval,
      BinOp.eval, h12, h13, h15, h16, hdigVal.2]
    rw [hwEq, ← hWval, htopEq]
    exact satSub_bv (by omega) (by omega)
  have hu_t2 : u.getReg .x7 = w src := by
    have hwEq := width_bv (W := htW l) (c := c) (cut := PairedVerify.NewRow.cuts l) (by omega) (by omega) (by omega) (by omega)
    have htopEq : w (PairedVerify.NewRow.width l c) + 18446744073709551615#64 = w (PairedVerify.NewRow.width l c - 1) :=
      add_neg1_bv hWpos (by omega)
    have hsat : (w (PairedVerify.NewRow.width l c - 1) - w d) &&&
        (0#64 - if BitVec.ult (w d) (w (PairedVerify.NewRow.width l c - 1)) then 1 else 0) = w j :=
      satSub_bv (by omega) (by omega)
    have h24 : (w j <<< 4) + (w j <<< 3) = w (24 * j) := mul24_bv (by omega)
    simp only [u, Result.toState, SymState.toState_getReg, bActA.res, RegFile.get, E.eval,
      BinOp.eval, h11, h12, h13, h15, h16, hdigVal.2,
      show (4#64 : Word).toNat % 64 = 4 from rfl,
      show (3#64 : Word).toNat % 64 = 3 from rfl]
    rw [hwEq, ← hWval, htopEq, hsat, h24, w, w, w, bv_ofNat_add]
    congr 1; unfold src idx; omega
  have hu_r1 : u.getReg .x1 = retPC := hr1
  have hu_10 : u.getReg .x10 = w (slotA m) := h10
  have hu_11 : u.getReg .x11 = w (SFit.activeBase l + 24 * Fold91.Trace.offset (Winner.layer l) c) := h11
  have hu_12 : u.getReg .x12 = w (digBase + 8 * c) := h12
  have hu_13 : u.getReg .x13 = w c := h13
  have hu_14 : u.getReg .x14 = w (htL l) := h14
  have hu_15 : u.getReg .x15 = w (htW l) := h15
  have hu_16 : u.getReg .x16 = w (PairedVerify.NewRow.cuts l) := h16
  have hoblB : obligsSafe bActB.res u := by
    simp only [obligsSafe, bActB.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval,
      BitVec.add_zero, hu_t2, hu_10,
      show w src + 8#64 = w (src + 8) from bv_ofNat_add _ 8,
      show w src + 16#64 = w (src + 16) from bv_ofNat_add _ 16,
      show w (slotA m) + 8#64 = w (slotA m + 8) from bv_ofNat_add _ 8,
      show w (slotA m) + 16#64 = w (slotA m + 16) from bv_ofNat_add _ 16]
    exact ⟨valid_ofNat (by omega) (by omega), valid_ofNat (by omega) (by omega),
      valid_ofNat (by omega) (by omega), valid_ofNat (by omega) (by omega),
      valid_ofNat (by omega) (by omega), valid_ofNat (by omega) (by omega)⟩
  have hstB := blk bActB hc (by decide) hu_pc hoblB
  set t := bActB.res.toState u
  have hpt : NodeAt s (w src) ((a.getD c []).getD j 0) := by
    have hp := hrec.point c hclt j hjlt
    simp only [Fold91.Trace.Point, htop, Bool.false_eq_true, ↓reduceIte,
      Fold91.Trace.first, Nat.zero_add, Fold91.Trace.wide, Fold91.Trace.W] at hp
    exact hp
  have hnd : NodeAt t (w (slotA m)) ((a.getD c []).getD j 0) := by
    have ha8 : w src + 8#64 = w (src + 8) := bv_ofNat_add _ 8
    have ha16 : w src + 16#64 = w (src + 16) := bv_ofNat_add _ 16
    have hb8 : w (slotA m) + 8#64 = w (slotA m + 8) := bv_ofNat_add _ 8
    have hb16 : w (slotA m) + 16#64 = w (slotA m + 16) := bv_ofNat_add _ 16
    have hne01 : w (slotA m) ≠ w (slotA m + 8) := by
      intro h; have := congrArg BitVec.toNat h
      simp only [w, slotA, bv_ofNat_toNat_of_lt (by omega : 0x2000 + 32 * m < 2 ^ 64),
        bv_ofNat_toNat_of_lt (by omega : 0x2000 + 32 * m + 8 < 2 ^ 64)] at this; omega
    have hne02 : w (slotA m) ≠ w (slotA m + 16) := by
      intro h; have := congrArg BitVec.toNat h
      simp only [w, slotA, bv_ofNat_toNat_of_lt (by omega : 0x2000 + 32 * m < 2 ^ 64),
        bv_ofNat_toNat_of_lt (by omega : 0x2000 + 32 * m + 16 < 2 ^ 64)] at this; omega
    have hne12 : w (slotA m + 8) ≠ w (slotA m + 16) := by
      intro h; have := congrArg BitVec.toNat h
      simp only [w, slotA, bv_ofNat_toNat_of_lt (by omega : 0x2000 + 32 * m + 8 < 2 ^ 64),
        bv_ofNat_toNat_of_lt (by omega : 0x2000 + 32 * m + 16 < 2 ^ 64)] at this; omega
    refine ⟨?_, ?_, ?_⟩
    · simp only [t, Result.toState, SymState.toState_getMem, bActB.res, memEval, Addr.eval, E.eval,
        BitVec.add_zero, hu_10, hu_t2, hb8, hb16, hne01, hne02, ↓reduceIte, hu_mem]
      exact hpt.1
    · rw [hb8]
      simp only [t, Result.toState, SymState.toState_getMem, bActB.res, memEval, Addr.eval, E.eval,
        hu_10, hu_t2, hb8, hb16, hne12, ↓reduceIte, hu_mem]
      exact hpt.2.1
    · rw [hb16]
      simp only [t, Result.toState, SymState.toState_getMem, bActB.res, memEval, Addr.eval, E.eval,
        hu_10, hu_t2, hb16, ↓reduceIte, hu_mem]
      exact hpt.2.2
  have hfr : MemEqOutside [(slotA m, slotA (m + 1))] s t := by
    apply memEqOutside_of_slot le_rfl (by omega) (by omega)
    intro q h0 h8 h16
    have hb8 : w (slotA m) + 8#64 = w (slotA m + 8) := bv_ofNat_add _ 8
    have hb16 : w (slotA m) + 16#64 = w (slotA m + 16) := bv_ofNat_add _ 16
    simp only [t, Result.toState, SymState.toState_getMem, bActB.res, memEval, Addr.eval, E.eval,
      BitVec.add_zero, hu_10, hb8, hb16, h0, h8, h16, ↓reduceIte, hu_mem]
  have ht_pc : t.pc = if c + 1 < htL l then pcC 65 else pcC 91 := by
    have hc1 : w c + 1#64 = w (c + 1) := bv_ofNat_add c 1
    simp only [t, Result.toState, SymState.toState_pc, bActB.res, E.eval, BinOp.eval, CmpOp.eval,
      hu_13, hu_14, hc1, ult_ofNat (by omega : c + 1 < 2 ^ 64) (by omega : htL l < 2 ^ 64)]
    by_cases hlt : c + 1 < htL l
    · rw [decide_eq_true hlt, if_pos rfl, if_pos hlt]; decide
    · rw [decide_eq_false hlt, if_neg Bool.false_ne_true, if_neg hlt]; decide
  have ht_10 : t.getReg .x10 = w (slotA (m + 1)) := by
    simp only [t, Result.toState, SymState.toState_getReg, bActB.res, RegFile.get, E.eval,
      BinOp.eval, hu_10, w, bv_ofNat_add]; congr 1
  have ht_11 : t.getReg .x11 =
      w (SFit.activeBase l + 24 * Fold91.Trace.offset (Winner.layer l) (c + 1)) := by
    have h24 : (w (PairedVerify.NewRow.width l c) <<< 4) + (w (PairedVerify.NewRow.width l c) <<< 3) = w (24 * PairedVerify.NewRow.width l c) :=
      mul24_bv (by omega)
    simp only [t, Result.toState, SymState.toState_getReg, bActB.res, RegFile.get, E.eval,
      BinOp.eval, hu_11, hu_t0, show (4#64 : Word).toNat % 64 = 4 from rfl,
      show (3#64 : Word).toNat % 64 = 3 from rfl, h24, w, bv_ofNat_add]
    congr 1; rw [offset_succ_eq]; omega
  have ht_12 : t.getReg .x12 = w (digBase + 8 * (c + 1)) := by
    simp only [t, Result.toState, SymState.toState_getReg, bActB.res, RegFile.get, E.eval,
      BinOp.eval, hu_12, w, bv_ofNat_add]; congr 1
  have ht_13 : t.getReg .x13 = w (c + 1) := by
    simp only [t, Result.toState, SymState.toState_getReg, bActB.res, RegFile.get, E.eval,
      BinOp.eval, hu_13, w, bv_ofNat_add]
  refine ⟨t, SafeSteps.of_eq (hstA.trans hstB) (by decide) (by decide), ht_pc, hu_r1,
    ht_10, ht_11, ht_12, ht_13, hu_14, hu_15, hu_16, ?_, hnd⟩
  simpa only [m, Nat.add_assoc] using hfr
private theorem copyActive_loop {im : Image} (hc : CodeAt im 0x1d88 chainsCode)
    (l : Fin 3) {lf digBase : Nat} {a : Active} {ds : List Nat} {retPC : Word}
    (hdigAl : digBase % 8 = 0)
    (hdigHi : digBase + 8 * htL l ≤ VM_LO)
    (hdigDisj : digBase + 8 * htL l ≤ slotA 47 ∨ slotA 133 ≤ digBase)
    (hret : retPC &&& ~~~1#64 = retPC) :
    ∀ rem c (s : MachineState), 1 ≤ rem → c + rem = htL l →
      s.pc = pcC 65 → s.getReg .x1 = retPC →
      s.getReg .x10 = w (slotA (1 + htChainOff l + c)) →
      s.getReg .x11 = w (SFit.activeBase l + 24 * Fold91.Trace.offset (Winner.layer l) c) →
      s.getReg .x12 = w (digBase + 8 * c) →
      s.getReg .x13 = w c → s.getReg .x14 = w (htL l) →
      s.getReg .x15 = w (htW l) → s.getReg .x16 = w (PairedVerify.NewRow.cuts l) →
      (∀ b < htL l, ds.getD b 0 < htW l ∧ s.getMem (w (digBase + 8 * b)) = w (ds.getD b 0)) →
      Fold91.Trace.Recorded (Winner.layer l) lf a s →
      ∃ t, SafeSteps im s (26 * rem + 1) (26 * rem + 1) t ∧
        t.pc = retPC ∧
        t.getReg .x10 = w (slotA (1 + htChainOff l + htL l)) ∧
        t.getReg .x11 = w (SFit.activeBase (l.val + 1)) ∧
        MemEqOutside [(slotA (1 + htChainOff l + c), slotA (1 + htChainOff l + htL l))] s t ∧
        ∀ b, c ≤ b → b < htL l → NodeAt t (w (slotA (1 + htChainOff l + b)))
          ((a.getD b []).getD (PairedVerify.NewRow.width l b - 1 - ds.getD b 0) 0) := by
  obtain ⟨hOffLo, hOffHi, _, _, _, _, _, hsz⟩ := layer_params l
  obtain ⟨hroom, _, _⟩ := SFit.active_room l l.isLt
  intro rem
  induction rem with
  | zero => intro _ _ h; omega
  | succ rem ih =>
    intro c s _ hcr hpc hr1 h10 h11 h12 h13 h14 h15 h16 hdig hrec
    obtain ⟨u, hst, hupc, hur1, hu10, hu11, hu12, hu13, hu14, hu15, hu16, hufr, hund⟩ :=
      copyActive_step hc l (by omega) hpc hr1 h10 h11 h12 h13 h14 h15 h16 hdigAl hdigHi
        (hdig c (by omega)) hrec
    cases rem with
    | zero =>
      have hce : c + 1 = htL l := by omega
      rw [if_neg (by omega)] at hupc
      have hretSt := SafeSteps.of_ret hc 91 rfl u hupc
      set t := u.setPC (u.getReg .x1 &&& ~~~1#64)
      have hcnt : Fold91.Trace.offset (Winner.layer l) (htL l) = SFit.activeCount l := by
        have := Fold91.Trace.count (Winner.layer l); rwa [hsz] at this
      refine ⟨t, SafeSteps.of_eq (hst.trans hretSt) (by omega) (by omega), ?_, ?_, ?_, ?_, ?_⟩
      · change u.getReg .x1 &&& ~~~1#64 = retPC; rw [hur1, hret]
      · simp only [t, MachineState.getReg_setPC, hu10, hce]
      · simp only [t, MachineState.getReg_setPC, hu11, hce, hcnt, hroom]
      · rw [← hce]; exact hufr
      · intro b hcb hblt
        have hbc : b = c := by omega
        subst hbc; exact hund
    | succ rem' =>
      rw [if_pos (by omega)] at hupc
      have hdig' : ∀ b < htL l, ds.getD b 0 < htW l ∧
          u.getMem (w (digBase + 8 * b)) = w (ds.getD b 0) := by
        intro b hb
        refine ⟨(hdig b hb).1, (hufr _ ?_).trans (hdig b hb).2⟩
        intro r hr; rw [List.mem_singleton.mp hr]
        have hlt64 : digBase + 8 * b < 2 ^ 64 := by unfold VM_LO at hdigHi; omega
        rw [w, bv_ofNat_toNat_of_lt hlt64]
        unfold slotA at hdigDisj ⊢; omega
      have hrec' := recorded_keep_slot (by omega) hufr hrec
      obtain ⟨t, hst2, htpc, ht10, ht11, htfr, htnd⟩ :=
        ih (c + 1) u (by omega) (by omega) hupc hur1 hu10 hu11 hu12 hu13 hu14 hu15 hu16 hdig' hrec'
      have hfrAll : MemEqOutside
          [(slotA (1 + htChainOff l + c), slotA (1 + htChainOff l + htL l))] s t :=
        (memEqOutside_grow le_rfl (by unfold slotA; omega) hufr).trans
          (memEqOutside_grow (by unfold slotA; omega) le_rfl htfr)
      refine ⟨t, SafeSteps.of_eq (hst.trans hst2) (by omega) (by omega), htpc, ht10, ht11, hfrAll, ?_⟩
      intro b hcb hblt
      by_cases hbc : b = c
      · subst hbc
        exact nodeAt_frame_slot (Or.inl (by omega)) (by omega) htfr hund
      · exact htnd b (by omega) hblt
private theorem cacheAt_keep_slot {cache : Sparse.Cache} {s t : MachineState} {lo hi : Nat}
    (hhi : hi ≤ 133)
    (hfr : MemEqOutside [(slotA lo, slotA hi)] s t)
    (hca : Fold91.Trace.TopLoop.CacheAt s cache) :
    Fold91.Trace.TopLoop.CacheAt t cache := by
  apply hca.keep
  intro a haLo _
  apply hfr
  intro r hr; rw [List.mem_singleton.mp hr]
  unfold slotA; omega
private theorem t3_step {im : Image} (hc : CodeAt im 0x1d88 chainsCode)
    {lf3 c digBase : Nat} {cache : Sparse.Cache} {ds : List Nat} {s : MachineState}
    (hlf : lf3 < 412) (hclt : c < 22)
    (hpc : s.pc = pcC 38)
    (h10 : s.getReg .x10 = w (slotA (111 + c)))
    (h11 : s.getReg .x11 = w (lf3 * 946 + c * 43))
    (h12 : s.getReg .x12 = w (digBase + 8 * c))
    (h13 : s.getReg .x13 = w c)
    (h14 : s.getReg .x14 = w 22)
    (h15 : s.getReg .x15 = w 0x100000)
    (h16 : s.getReg .x16 = w SFit.bitmap)
    (hdigAl : digBase % 8 = 0)
    (hdigHi : digBase + 8 * 22 ≤ VM_LO)
    (hdigVal : ds.getD c 0 < 43 ∧ s.getMem (w (digBase + 8 * c)) = w (ds.getD c 0))
    (hca : Fold91.Trace.TopLoop.CacheAt s cache) :
    ∃ t, SafeSteps im s 25 25 t ∧
      t.pc = (if c + 1 < 22 then pcC 38 else pcC 63) ∧
      t.getReg .x10 = w (slotA (111 + (c + 1))) ∧
      t.getReg .x11 = w (lf3 * 946 + (c + 1) * 43) ∧
      t.getReg .x12 = w (digBase + 8 * (c + 1)) ∧
      t.getReg .x13 = w (c + 1) ∧
      t.getReg .x14 = w 22 ∧
      t.getReg .x15 = w 0x100000 ∧
      t.getReg .x16 = w SFit.bitmap ∧
      MemEqOutside [(slotA (111 + c), slotA (111 + (c + 1)))] s t ∧
      NodeAt t (w (slotA (111 + c)))
        (Sparse.read (cache.getD lf3 []) c (42 - ds.getD c 0)) := by
  set d := ds.getD c 0
  set j := 42 - d
  have hjlt : j < 43 := by omega
  set idx := Fold91.Trace.TopLoop.index lf3 c j
  have hidxEq : lf3 * 946 + c * 43 + j = idx := by
    unfold idx Fold91.Trace.TopLoop.index; omega
  have hidxLt : idx < SFit.points := by
    have : SFit.points = 389752 := rfl
    omega
  obtain ⟨hdHi, hbHi, hce, hceLe⟩ := SFit.cache_room idx hidxLt
  set dAddr := Fold91.Trace.dataAddr idx
  set bAddr := Fold91.Trace.bitAddr idx
  have hdAl : dAddr % 8 = 0 := by unfold dAddr Fold91.Trace.dataAddr; omega
  have hdLt : dAddr + 16 ≤ VM_LO := by
    unfold dAddr Fold91.Trace.dataAddr VM_LO
    have : SFit.bitmap = 0x6f2780 := rfl; omega
  have hbAl : bAddr % 8 = 0 := by
    unfold bAddr Fold91.Trace.bitAddr
    have : SFit.bitmap = 0x6f2780 := rfl; omega
  have hbLt : bAddr + 8 ≤ VM_LO := by
    unfold bAddr Fold91.Trace.bitAddr VM_LO; omega
  set m := 111 + c
  have hdstAl : slotA m % 8 = 0 := by unfold slotA; omega
  have hdstHi : slotA m + 24 ≤ VM_LO := by unfold slotA VM_LO; omega
  have hoblA : obligsSafe bT3A.res s := by
    simp only [obligsSafe, bT3A.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval,
      BitVec.add_zero, h12]
    exact valid_ofNat (by omega) (by omega)
  have hstA := blk bT3A hc (by decide) hpc hoblA
  set u := bT3A.res.toState s
  have hu_pc : u.pc = pcC 50 := by
    simp only [u, Result.toState, SymState.toState_pc, bT3A.res, E.eval]; decide
  have hu_mem : ∀ q, u.getMem q = s.getMem q := fun _ => rfl
  have hsat : (42#64 - w d) &&& (0#64 - if BitVec.ult (w d) 42#64 then 1 else 0) = w j :=
    satSub_bv (T := 42) (by decide) (by omega)
  have haddIdx : w (lf3 * 946 + c * 43) + w j = w idx := by
    rw [w, w, w, bv_ofNat_add, hidxEq]
  have hu_t1 : u.getReg .x6 = w idx := by
    simp only [u, Result.toState, SymState.toState_getReg, bT3A.res, RegFile.get, E.eval,
      BinOp.eval, h11, h12, hdigVal.2]
    rw [hsat, haddIdx]
  have hu_t2 : u.getReg .x7 = w dAddr := by
    have h16m : w idx <<< 4 = w (16 * idx) := by
      rw [shl_ofNat (by omega)]; congr 1; omega
    simp only [u, Result.toState, SymState.toState_getReg, bT3A.res, RegFile.get, E.eval,
      BinOp.eval, h11, h12, h15, hdigVal.2,
      show (4#64 : Word).toNat % 64 = 4 from rfl]
    rw [hsat, haddIdx, h16m, w, w, w, bv_ofNat_add]; rfl
  have hu_t0 : u.getReg .x5 = w bAddr := by
    have hdm : (w idx >>> 6) <<< 3 = w (8 * (idx / 64)) := div64_mul8_bv (by omega)
    simp only [u, Result.toState, SymState.toState_getReg, bT3A.res, RegFile.get, E.eval,
      BinOp.eval, h11, h12, h16, hdigVal.2,
      show (6#64 : Word).toNat % 64 = 6 from rfl,
      show (3#64 : Word).toNat % 64 = 3 from rfl]
    rw [hsat, haddIdx, hdm, w, w, w, bv_ofNat_add]; rfl
  have hu_10 : u.getReg .x10 = w (slotA m) := h10
  have hu_11 : u.getReg .x11 = w (lf3 * 946 + c * 43) := h11
  have hu_12 : u.getReg .x12 = w (digBase + 8 * c) := h12
  have hu_13 : u.getReg .x13 = w c := h13
  have hu_14 : u.getReg .x14 = w 22 := h14
  have hu_15 : u.getReg .x15 = w 0x100000 := h15
  have hu_16 : u.getReg .x16 = w SFit.bitmap := h16
  have hoblB : obligsSafe bT3B.res u := by
    simp only [obligsSafe, bT3B.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval,
      BitVec.add_zero, hu_t0, hu_t2, hu_10,
      show w dAddr + 8#64 = w (dAddr + 8) from bv_ofNat_add _ 8,
      show w (slotA m) + 8#64 = w (slotA m + 8) from bv_ofNat_add _ 8,
      show w (slotA m) + 16#64 = w (slotA m + 16) from bv_ofNat_add _ 16]
    exact ⟨valid_ofNat (by omega) (by omega), valid_ofNat (by omega) (by omega),
      valid_ofNat (by omega) (by omega), valid_ofNat (by omega) (by omega),
      valid_ofNat (by omega) (by omega), valid_ofNat (by omega) (by omega)⟩
  have hstB := blk bT3B hc (by decide) hu_pc hoblB
  set t := bT3B.res.toState u
  have hcached := hca.2 lf3 hlf c hclt j hjlt
  set nd := Sparse.read (cache.getD lf3 []) c j
  have hnd : NodeAt t (w (slotA m)) nd := by
    have hd8 : w dAddr + 8#64 = w (dAddr + 8) := bv_ofNat_add _ 8
    have hb8 : w (slotA m) + 8#64 = w (slotA m + 8) := bv_ofNat_add _ 8
    have hb16 : w (slotA m) + 16#64 = w (slotA m + 16) := bv_ofNat_add _ 16
    have hne01 : w (slotA m) ≠ w (slotA m + 8) := by
      intro h; have := congrArg BitVec.toNat h
      simp only [w, slotA, bv_ofNat_toNat_of_lt (by omega : 0x2000 + 32 * m < 2 ^ 64),
        bv_ofNat_toNat_of_lt (by omega : 0x2000 + 32 * m + 8 < 2 ^ 64)] at this; omega
    have hne02 : w (slotA m) ≠ w (slotA m + 16) := by
      intro h; have := congrArg BitVec.toNat h
      simp only [w, slotA, bv_ofNat_toNat_of_lt (by omega : 0x2000 + 32 * m < 2 ^ 64),
        bv_ofNat_toNat_of_lt (by omega : 0x2000 + 32 * m + 16 < 2 ^ 64)] at this; omega
    have hne12 : w (slotA m + 8) ≠ w (slotA m + 16) := by
      intro h; have := congrArg BitVec.toNat h
      simp only [w, slotA, bv_ofNat_toNat_of_lt (by omega : 0x2000 + 32 * m + 8 < 2 ^ 64),
        bv_ofNat_toNat_of_lt (by omega : 0x2000 + 32 * m + 16 < 2 ^ 64)] at this; omega
    refine ⟨?_, ?_, ?_⟩
    · simp only [t, Result.toState, SymState.toState_getMem, bT3B.res, memEval, Addr.eval, E.eval,
        BitVec.add_zero, hu_10, hu_t2, hb8, hb16, hne01, hne02, ↓reduceIte, hu_mem]
      exact hcached.1.1
    · rw [hb8]
      simp only [t, Result.toState, SymState.toState_getMem, bT3B.res, memEval, Addr.eval, E.eval,
        BinOp.eval, hu_10, hu_t2, hb8, hb16, hne12, ↓reduceIte, hu_mem]
      rw [hd8]; exact hcached.1.2
    · rw [hb16]
      simp only [t, Result.toState, SymState.toState_getMem, bT3B.res, memEval, Addr.eval, E.eval,
        BinOp.eval, hu_10, hu_t0, hu_t1, hb16, ↓reduceIte, hu_mem]
      exact hiBit_extract (by omega) hcached.2
  have hfr : MemEqOutside [(slotA m, slotA (m + 1))] s t := by
    apply memEqOutside_of_slot le_rfl (by omega) (by omega)
    intro q h0 h8 h16
    have hb8 : w (slotA m) + 8#64 = w (slotA m + 8) := bv_ofNat_add _ 8
    have hb16 : w (slotA m) + 16#64 = w (slotA m + 16) := bv_ofNat_add _ 16
    simp only [t, Result.toState, SymState.toState_getMem, bT3B.res, memEval, Addr.eval, E.eval,
      BitVec.add_zero, hu_10, hb8, hb16, h0, h8, h16, ↓reduceIte, hu_mem]
  have ht_pc : t.pc = if c + 1 < 22 then pcC 38 else pcC 63 := by
    have hc1 : w c + 1#64 = w (c + 1) := bv_ofNat_add c 1
    simp only [t, Result.toState, SymState.toState_pc, bT3B.res, E.eval, BinOp.eval, CmpOp.eval,
      hu_13, hu_14, hc1, ult_ofNat (by omega : c + 1 < 2 ^ 64) (by decide : 22 < 2 ^ 64)]
    by_cases hlt : c + 1 < 22
    · rw [decide_eq_true hlt, if_pos rfl, if_pos hlt]; decide
    · rw [decide_eq_false hlt, if_neg Bool.false_ne_true, if_neg hlt]; decide
  have ht_10 : t.getReg .x10 = w (slotA (m + 1)) := by
    simp only [t, Result.toState, SymState.toState_getReg, bT3B.res, RegFile.get, E.eval,
      BinOp.eval, hu_10, w, bv_ofNat_add]; congr 1
  have ht_11 : t.getReg .x11 = w (lf3 * 946 + (c + 1) * 43) := by
    simp only [t, Result.toState, SymState.toState_getReg, bT3B.res, RegFile.get, E.eval,
      BinOp.eval, hu_11, w, bv_ofNat_add]; congr 1; omega
  have ht_12 : t.getReg .x12 = w (digBase + 8 * (c + 1)) := by
    simp only [t, Result.toState, SymState.toState_getReg, bT3B.res, RegFile.get, E.eval,
      BinOp.eval, hu_12, w, bv_ofNat_add]; congr 1
  have ht_13 : t.getReg .x13 = w (c + 1) := by
    simp only [t, Result.toState, SymState.toState_getReg, bT3B.res, RegFile.get, E.eval,
      BinOp.eval, hu_13, w, bv_ofNat_add]
  refine ⟨t, SafeSteps.of_eq (hstA.trans hstB) (by decide) (by decide), ht_pc,
    ht_10, ht_11, ht_12, ht_13, hu_14, hu_15, hu_16, ?_, hnd⟩
  simpa only [m, Nat.add_assoc] using hfr
private theorem t3_loop {im : Image} (hc : CodeAt im 0x1d88 chainsCode)
    {lf3 digBase : Nat} {cache : Sparse.Cache} {ds : List Nat}
    (hlf : lf3 < 412)
    (hdigAl : digBase % 8 = 0)
    (hdigHi : digBase + 8 * 22 ≤ VM_LO)
    (hdigDisj : slotA 133 ≤ digBase) :
    ∀ rem c (s : MachineState), 1 ≤ rem → c + rem = 22 →
      s.pc = pcC 38 →
      s.getReg .x10 = w (slotA (111 + c)) →
      s.getReg .x11 = w (lf3 * 946 + c * 43) →
      s.getReg .x12 = w (digBase + 8 * c) →
      s.getReg .x13 = w c → s.getReg .x14 = w 22 →
      s.getReg .x15 = w 0x100000 → s.getReg .x16 = w SFit.bitmap →
      (∀ b < 22, ds.getD b 0 < 43 ∧ s.getMem (w (digBase + 8 * b)) = w (ds.getD b 0)) →
      Fold91.Trace.TopLoop.CacheAt s cache →
      ∃ t, SafeSteps im s (25 * rem) (25 * rem) t ∧
        t.pc = pcC 63 ∧
        MemEqOutside [(slotA (111 + c), slotA 133)] s t ∧
        ∀ b, c ≤ b → b < 22 → NodeAt t (w (slotA (111 + b)))
          (Sparse.read (cache.getD lf3 []) b (42 - ds.getD b 0)) := by
  intro rem
  induction rem with
  | zero => intro _ _ h; omega
  | succ rem ih =>
    intro c s _ hcr hpc h10 h11 h12 h13 h14 h15 h16 hdig hca
    obtain ⟨u, hst, hupc, hu10, hu11, hu12, hu13, hu14, hu15, hu16, hufr, hund⟩ :=
      t3_step hc hlf (by omega) hpc h10 h11 h12 h13 h14 h15 h16 hdigAl hdigHi
        (hdig c (by omega)) hca
    cases rem with
    | zero =>
      have hce : 111 + (c + 1) = 133 := by omega
      rw [if_neg (by omega)] at hupc
      refine ⟨u, SafeSteps.of_eq hst (by omega) (by omega), hupc, ?_, ?_⟩
      · rwa [hce] at hufr
      · intro b hcb hblt
        have hbc : b = c := by omega
        subst hbc; exact hund
    | succ rem' =>
      rw [if_pos (by omega)] at hupc
      have hdig' : ∀ b < 22, ds.getD b 0 < 43 ∧
          u.getMem (w (digBase + 8 * b)) = w (ds.getD b 0) := by
        intro b hb
        refine ⟨(hdig b hb).1, (hufr _ ?_).trans (hdig b hb).2⟩
        intro r hr; rw [List.mem_singleton.mp hr]
        have hlt64 : digBase + 8 * b < 2 ^ 64 := by unfold VM_LO at hdigHi; omega
        rw [w, bv_ofNat_toNat_of_lt hlt64]
        unfold slotA at hdigDisj ⊢; omega
      have hca' := cacheAt_keep_slot (by omega) hufr hca
      obtain ⟨t, hst2, htpc, htfr, htnd⟩ :=
        ih (c + 1) u (by omega) (by omega) hupc hu10 hu11 hu12 hu13 hu14 hu15 hu16 hdig' hca'
      have hfrAll : MemEqOutside [(slotA (111 + c), slotA 133)] s t :=
        (memEqOutside_grow le_rfl (by unfold slotA; omega) hufr).trans
          (memEqOutside_grow (by unfold slotA; omega) le_rfl htfr)
      refine ⟨t, SafeSteps.of_eq (hst.trans hst2) (by omega) (by omega), htpc, hfrAll, ?_⟩
      intro b hcb hblt
      by_cases hbc : b = c
      · subst hbc
        exact nodeAt_frame_slot (Or.inl (by omega)) (by omega) htfr hund
      · exact htnd b (by omega) hblt
private theorem recordAt_bounds {l : Fin 3} {k : Nat} (hk : k < 26) :
    (Retry.recordAt l k + 8) % 8 = 0 ∧
    Retry.recordAt l k + 8 + 8 * htL (l.val + 1) ≤ VM_LO ∧
    slotA 133 ≤ Retry.recordAt l k + 8 := by
  have hroom := Retry.record_room (i := k) (by unfold REJ_CAP; omega)
  have h1 := hroom.1
  have h2 := hroom.2.1
  have h3 := hroom.2.2.1
  have h4 := hroom.2.2.2.1
  have h5 := hroom.2.2.2.2.1 l l.isLt
  have h6 := hroom.2.2.2.2.2.1
  have h7 := hroom.2.2.2.2.2.2
  have hrecLo : 0xb80000 ≤ Retry.recordAt l k := by
    unfold Retry.recordAt Retry.base SFit.retry; omega
  have hrecHi : Retry.recordAt l k + 8 * (1 + htL (l.val + 1)) ≤ 0xeda000 := by
    have hstep : Retry.recordAt (l.val + 1) k ≤ Retry.recordAt 3 k := by
      unfold Retry.recordAt; fin_cases l <;> omega
    omega
  refine ⟨?_, ?_, ?_⟩
  · unfold Retry.recordAt Retry.base SFit.retry; omega
  · unfold VM_LO; omega
  · unfold slotA; omega
private theorem winAt_digits {s : MachineState} {l : Fin 3} {k tree : Nat} {win : Selected}
    (hw : Retry.WinAt s l k tree win) :
    ∀ b < htL (l.val + 1), win.word.getD b 0 < htW (l.val + 1) ∧
      s.getMem (w (Retry.recordAt l k + 8 + 8 * b)) = w (win.word.getD b 0) := by
  intro b hb
  obtain ⟨h1, h2⟩ := hw.digit b hb
  refine ⟨h1, ?_⟩
  rw [show Retry.recordAt l k + 8 + 8 * b = Retry.recordAt l k + 8 * (1 + b) by omega]
  exact h2
private theorem wotsOK0_lt {ds : List Nat} (hok : ZeroWord ds) :
    ∀ b < htL 0, ds.getD b 0 < htW 0 := by
  intro b hb
  have hv : ds.getD b 0 < S54F.Row.SelectorClip.r.width b := hok.2.1.1 b hb
  have hw : S54F.Row.SelectorClip.r.width b ≤ htW 0 := by
    unfold S54F.Row.width
    have hlay : htW (S54F.Row.SelectorClip.r.layer : Nat) = htW 0 := rfl
    rw [hlay]; omega
  omega
private theorem mem_frame_out {s t : MachineState} {lo hi : Nat} {a : Nat}
    (hfr : MemEqOutside [(slotA lo, slotA hi)] s t) (hlo : 47 ≤ lo) (hhi : hi ≤ 133)
    (ha64 : a < 2 ^ 64) (hout : a < slotA 47 ∨ slotA 133 ≤ a) :
    t.getMem (w a) = s.getMem (w a) := by
  apply hfr
  intro r hr; rw [List.mem_singleton.mp hr]
  rw [w, bv_ofNat_toNat_of_lt ha64]
  unfold slotA at hout ⊢; omega
private theorem chains_getD_open (p : HTPos) (l : Nat) (win : Selected) (a : Active)
    (ds : List Nat) {b : Nat} (hb : b < htL l) :
    (PairedVerify.NewRow.openLayer p l win a ds).chains.getD b 0 =
      (a.getD b []).getD ((PairedVerify.row l).width b - 1 - ds.getD b 0) 0 := by
  simp [PairedVerify.NewRow.openLayer, List.getD_eq_getElem?_getD, hb]
private theorem chains_getD_top (p : HTPos) (top : Scheme.Top) (ds : List Nat)
    {b : Nat} (hb : b < htL 3) :
    (topLayer p top ds).chains.getD b 0 =
      Sparse.read (top.cache.getD (p.leafAt 3) []) b (42 - ds.getD b 0) := by
  have hw : htWidth 3 b - 1 = 42 := by unfold htWidth htW htCut; simp
  simp [topLayer, List.getD_eq_getElem?_getD, hb, hw]
end RvsChains
theorem chains_run {im : Image} (hc : CodeAt im 0x1d88 chainsCode) : ChainsSpec im := by
  open RvsChains in
  intro p gd sk msg top x fuel i j cache w2 w1 w0 a2 a1 a0 s ds hret hpc hwdig hwok
  obtain ⟨k0, hk0, hptr0, hwin0⟩ := hret.zero.record
  obtain ⟨k1, hk1, hptr1, hwin1⟩ := hret.one.record
  obtain ⟨k2, hk2, hptr2, hwin2⟩ := hret.two.record
  have hst0a := blk bL0 hc (by decide) hpc trivial
  set s0 := bL0.res.toState s
  have hs0_mem : ∀ q, s0.getMem q = s.getMem q := fun _ => rfl
  have hdig0 : ∀ b < htL 0, ds.getD b 0 < htW 0 ∧
      s0.getMem (w (0x1260 + 8 * b)) = w (ds.getD b 0) := by
    intro b hb
    refine ⟨wotsOK0_lt hwok b hb, ?_⟩
    rw [hs0_mem, show w (0x1260 + 8 * b) = ADDR_WOTS_DIGS + w (8 * b) from (bv_ofNat_add _ _).symm]
    exact hwdig b hb
  obtain ⟨s1, hst0b, hs1_pc, hs1_10, hs1_11, hs1_fr, hs1_nd0⟩ :=
    copyActive_loop hc 0 (digBase := 0x1260) (ds := ds) (retPC := pcC 10)
      (by decide) (by decide) (by unfold slotA; decide) (by decide)
      21 0 s0 (by decide) (by decide)
      (by simp only [s0, Result.toState, SymState.toState_pc, bL0.res, E.eval]; decide)
      (by simp only [s0, Result.toState, SymState.toState_getReg, bL0.res, RegFile.get, E.eval]; decide)
      (by simp only [s0, Result.toState, SymState.toState_getReg, bL0.res, RegFile.get, E.eval]; decide)
      (by simp only [s0, Result.toState, SymState.toState_getReg, bL0.res, RegFile.get, E.eval]; decide)
      (by simp only [s0, Result.toState, SymState.toState_getReg, bL0.res, RegFile.get, E.eval])
      (by simp only [s0, Result.toState, SymState.toState_getReg, bL0.res, RegFile.get, E.eval])
      (by simp only [s0, Result.toState, SymState.toState_getReg, bL0.res, RegFile.get, E.eval]; decide)
      (by simp only [s0, Result.toState, SymState.toState_getReg, bL0.res, RegFile.get, E.eval]; decide)
      (by simp only [s0, Result.toState, SymState.toState_getReg, bL0.res, RegFile.get, E.eval]; decide)
      hdig0 (recorded_keep_slot (s := s) (t := s0) (lo := 47) (hi := 47) (by decide)
        (fun _ _ => rfl) hret.zero.trace)
  have hfr01 : MemEqOutside [(slotA 47, slotA 68)] s s1 := hs1_fr
  have hst1a := blk bL1 hc (by decide) hs1_pc trivial
  set s1' := bL1.res.toState s1
  have hs1'_mem : ∀ q, s1'.getMem q = s1.getMem q := fun _ => rfl
  have hptr0_s1 : s1.getMem 0x1a048#64 = w (Retry.recordAt 0 k0) :=
    (mem_frame_out hfr01 (by decide) (by decide) (by decide) (by unfold slotA; decide)).trans hptr0
  obtain ⟨hr0Al, hr0Hi, hr0Disj⟩ := recordAt_bounds (l := 0) hk0
  have hdig1 : ∀ b < htL 1, w0.word.getD b 0 < htW 1 ∧
      s1'.getMem (w (Retry.recordAt 0 k0 + 8 + 8 * b)) = w (w0.word.getD b 0) := by
    intro b hb
    obtain ⟨h1, h2⟩ := winAt_digits (l := 0) hwin0 b hb
    refine ⟨h1, ?_⟩
    rw [hs1'_mem]
    change b < 22 at hb
    change Retry.recordAt 0 k0 + 8 + 8 * 22 ≤ VM_LO at hr0Hi
    change slotA 133 ≤ Retry.recordAt 0 k0 + 8 at hr0Disj
    exact (mem_frame_out hfr01 (by decide) (by decide)
      (by unfold VM_LO at hr0Hi; omega) (Or.inr (by omega))).trans h2
  have hrec1 : Fold91.Trace.Recorded (Winner.layer 1) (gd.pos.leafAt 1) a1 s1' :=
    recorded_keep_slot (by decide) hfr01 hret.one.trace
  obtain ⟨s2, hst1b, hs2_pc, hs2_10, hs2_11, hs2_fr, hs2_nd1⟩ :=
    copyActive_loop hc 1 (digBase := Retry.recordAt 0 k0 + 8) (ds := w0.word) (retPC := pcC 18)
      hr0Al hr0Hi (Or.inr hr0Disj) (by decide)
      22 0 s1' (by decide) (by decide)
      (by simp only [s1', Result.toState, SymState.toState_pc, bL1.res, E.eval]; decide)
      (by simp only [s1', Result.toState, SymState.toState_getReg, bL1.res, RegFile.get, E.eval]; decide)
      hs1_10 hs1_11
      (by simp only [s1', Result.toState, SymState.toState_getReg, bL1.res, RegFile.get, E.eval,
            BinOp.eval, hptr0_s1, w, bv_ofNat_add])
      (by simp only [s1', Result.toState, SymState.toState_getReg, bL1.res, RegFile.get, E.eval])
      (by simp only [s1', Result.toState, SymState.toState_getReg, bL1.res, RegFile.get, E.eval]; decide)
      (by simp only [s1', Result.toState, SymState.toState_getReg, bL1.res, RegFile.get, E.eval]; decide)
      (by simp only [s1', Result.toState, SymState.toState_getReg, bL1.res, RegFile.get, E.eval]; decide)
      hdig1 hrec1
  have hfr02 : MemEqOutside [(slotA 47, slotA 90)] s s2 :=
    (memEqOutside_grow le_rfl (by unfold slotA; decide) hfr01).trans
      (memEqOutside_grow (by unfold slotA; decide) le_rfl hs2_fr)
  have hst2a := blk bL2 hc (by decide) hs2_pc trivial
  set s2' := bL2.res.toState s2
  have hs2'_mem : ∀ q, s2'.getMem q = s2.getMem q := fun _ => rfl
  have hptr1_s2 : s2.getMem 0x1a050#64 = w (Retry.recordAt 1 k1) :=
    (mem_frame_out hfr02 (by decide) (by decide) (by decide) (by unfold slotA; decide)).trans hptr1
  obtain ⟨hr1Al, hr1Hi, hr1Disj⟩ := recordAt_bounds (l := 1) hk1
  have hdig2 : ∀ b < htL 2, w1.word.getD b 0 < htW 2 ∧
      s2'.getMem (w (Retry.recordAt 1 k1 + 8 + 8 * b)) = w (w1.word.getD b 0) := by
    intro b hb
    obtain ⟨h1, h2⟩ := winAt_digits (l := 1) hwin1 b hb
    refine ⟨h1, ?_⟩
    rw [hs2'_mem]
    change b < 21 at hb
    change Retry.recordAt 1 k1 + 8 + 8 * 21 ≤ VM_LO at hr1Hi
    change slotA 133 ≤ Retry.recordAt 1 k1 + 8 at hr1Disj
    exact (mem_frame_out hfr02 (by decide) (by decide)
      (by unfold VM_LO at hr1Hi; omega) (Or.inr (by omega))).trans h2
  have hrec2 : Fold91.Trace.Recorded (Winner.layer 2) (gd.pos.leafAt 2) a2 s2' :=
    recorded_keep_slot (by decide) hfr02 hret.two.trace
  obtain ⟨s3, hst2b, hs3_pc, hs3_10, _, hs3_fr, hs3_nd2⟩ :=
    copyActive_loop hc 2 (digBase := Retry.recordAt 1 k1 + 8) (ds := w1.word) (retPC := pcC 26)
      hr1Al hr1Hi (Or.inr hr1Disj) (by decide)
      21 0 s2' (by decide) (by decide)
      (by simp only [s2', Result.toState, SymState.toState_pc, bL2.res, E.eval]; decide)
      (by simp only [s2', Result.toState, SymState.toState_getReg, bL2.res, RegFile.get, E.eval]; decide)
      hs2_10 hs2_11
      (by simp only [s2', Result.toState, SymState.toState_getReg, bL2.res, RegFile.get, E.eval,
            BinOp.eval, hptr1_s2, w, bv_ofNat_add])
      (by simp only [s2', Result.toState, SymState.toState_getReg, bL2.res, RegFile.get, E.eval])
      (by simp only [s2', Result.toState, SymState.toState_getReg, bL2.res, RegFile.get, E.eval]; decide)
      (by simp only [s2', Result.toState, SymState.toState_getReg, bL2.res, RegFile.get, E.eval]; decide)
      (by simp only [s2', Result.toState, SymState.toState_getReg, bL2.res, RegFile.get, E.eval]; decide)
      hdig2 hrec2
  have hfr03 : MemEqOutside [(slotA 47, slotA 111)] s s3 :=
    (memEqOutside_grow le_rfl (by unfold slotA; decide) hfr02).trans
      (memEqOutside_grow (by unfold slotA; decide) le_rfl hs3_fr)
  have hst3a := blk bL3Init hc (by decide) hs3_pc trivial
  set s3' := bL3Init.res.toState s3
  have hs3'_mem : ∀ q, s3'.getMem q = s3.getMem q := fun _ => rfl
  have hlf3 : gd.pos.leafAt 3 < 412 := gd.pos.lf3.isLt
  have hlf3_s3 : s3.getMem 0x1100#64 = w (gd.pos.leafAt 3) :=
    (mem_frame_out hfr03 (by decide) (by decide) (by decide) (by unfold slotA; decide)).trans
      (hret.digest.leaf 3 (by decide))
  have hptr2_s3 : s3.getMem 0x1a058#64 = w (Retry.recordAt 2 k2) :=
    (mem_frame_out hfr03 (by decide) (by decide) (by decide) (by unfold slotA; decide)).trans hptr2
  obtain ⟨hr2Al, hr2Hi, hr2Disj⟩ := recordAt_bounds (l := 2) hk2
  have hdig3 : ∀ b < 22, w2.word.getD b 0 < 43 ∧
      s3'.getMem (w (Retry.recordAt 2 k2 + 8 + 8 * b)) = w (w2.word.getD b 0) := by
    intro b hb
    obtain ⟨h1, h2⟩ := winAt_digits (l := 2) hwin2 b hb
    refine ⟨h1, ?_⟩
    rw [hs3'_mem]
    change Retry.recordAt 2 k2 + 8 + 8 * 22 ≤ VM_LO at hr2Hi
    change slotA 133 ≤ Retry.recordAt 2 k2 + 8 at hr2Disj
    exact (mem_frame_out hfr03 (by decide) (by decide)
      (by unfold VM_LO at hr2Hi; omega) (Or.inr (by omega))).trans h2
  have hca3 : Fold91.Trace.TopLoop.CacheAt s3' top.cache :=
    cacheAt_keep_slot (by decide) hfr03 hret.saved.saves
  have hmul946 : w (gd.pos.leafAt 3) * 946#64 = w (gd.pos.leafAt 3 * 946 + 0 * 43) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, w, bv_ofNat_toNat_of_lt (by omega : gd.pos.leafAt 3 < 2 ^ 64),
      bv_ofNat_toNat_of_lt (by decide : 946 < 2 ^ 64),
      bv_ofNat_toNat_of_lt (by omega : gd.pos.leafAt 3 * 946 + 0 * 43 < 2 ^ 64)]
    rw [Nat.mod_eq_of_lt (by omega), Nat.zero_mul, Nat.add_zero]
  obtain ⟨s4, hst3b, hs4_pc, hs4_fr, hs4_nd3⟩ :=
    t3_loop hc hlf3 hr2Al hr2Hi hr2Disj 22 0 s3' (by decide) (by decide)
      (by simp only [s3', Result.toState, SymState.toState_pc, bL3Init.res, E.eval]; decide)
      hs3_10
      (by simp only [s3', Result.toState, SymState.toState_getReg, bL3Init.res, RegFile.get, E.eval,
            BinOp.eval, hlf3_s3]; exact hmul946)
      (by simp only [s3', Result.toState, SymState.toState_getReg, bL3Init.res, RegFile.get, E.eval,
            BinOp.eval, hptr2_s3, w, bv_ofNat_add]; rfl)
      (by simp only [s3', Result.toState, SymState.toState_getReg, bL3Init.res, RegFile.get, E.eval])
      (by simp only [s3', Result.toState, SymState.toState_getReg, bL3Init.res, RegFile.get, E.eval])
      (by simp only [s3', Result.toState, SymState.toState_getReg, bL3Init.res, RegFile.get, E.eval])
      (by simp only [s3', Result.toState, SymState.toState_getReg, bL3Init.res, RegFile.get, E.eval]; decide)
      hdig3 hca3
  have hstEx := blk bExit hc (by decide) hs4_pc trivial
  set t := bExit.res.toState s4
  have ht_pc : t.pc = 0x1ef8#64 := by
    simp only [t, Result.toState, SymState.toState_pc, bExit.res, E.eval]
  have hfr14 : MemEqOutside [(slotA 68, slotA 133)] s1 s4 :=
    (memEqOutside_grow le_rfl (by unfold slotA; decide) hs2_fr).trans
      ((memEqOutside_grow (by unfold slotA; decide) (by unfold slotA; decide) hs3_fr).trans
        (memEqOutside_grow (by unfold slotA; decide) le_rfl hs4_fr))
  have hfr24 : MemEqOutside [(slotA 90, slotA 133)] s2 s4 :=
    (memEqOutside_grow le_rfl (by unfold slotA; decide) hs3_fr).trans
      (memEqOutside_grow (by unfold slotA; decide) le_rfl hs4_fr)
  have hfrAll : MemEqOutside [(slotA 47, slotA 133)] s t :=
    (memEqOutside_grow le_rfl (by unfold slotA; decide) hfr03).trans
      (memEqOutside_grow (by unfold slotA; decide) le_rfl hs4_fr)
  have hfrOut : MemEqOutside chainWrites s t :=
    hfrAll.mono fun q hq r hr => by
      rw [List.mem_singleton.mp hr]
      exact hq _ (List.mem_cons_self ..)
  have hstepsAll : SafeSteps im s 2257 2260 t :=
    SafeSteps.of_eq
      (((((((hst0a.trans hst0b).trans hst1a).trans hst1b).trans hst2a).trans hst2b).trans
        hst3a).trans hst3b |>.trans hstEx)
      (by simp [bL0.res, bL1.res, bL2.res, bL3Init.res, bExit.res])
      (by simp [bL0.res, bL1.res, bL2.res, bL3Init.res, bExit.res])
  refine ⟨t, 2257, 2260, by decide, by decide, hstepsAll, ht_pc, hfrOut, ?_⟩
  intro l hl b hb
  interval_cases l
  · change b < 21 at hb
    change NodeAt t (w (slotA (47 + b))) ((PairedVerify.NewRow.openLayer gd.pos 0 w0 a0 ds).chains.getD b 0)
    rw [chains_getD_open gd.pos 0 w0 a0 ds hb]
    exact nodeAt_frame_slot (Or.inl (by omega)) (by omega) hfr14
      (hs1_nd0 b (Nat.zero_le _) hb)
  · change b < 22 at hb
    change NodeAt t (w (slotA (68 + b))) ((PairedVerify.NewRow.openLayer gd.pos 1 w1 a1 w0.word).chains.getD b 0)
    rw [chains_getD_open gd.pos 1 w1 a1 w0.word hb]
    exact nodeAt_frame_slot (Or.inl (by omega)) (by omega) hfr24
      (hs2_nd1 b (Nat.zero_le _) hb)
  · change b < 21 at hb
    change NodeAt t (w (slotA (90 + b))) ((PairedVerify.NewRow.openLayer gd.pos 2 w2 a2 w1.word).chains.getD b 0)
    rw [chains_getD_open gd.pos 2 w2 a2 w1.word hb]
    exact nodeAt_frame_slot (Or.inl (by omega)) (by omega) hs4_fr
      (hs3_nd2 b (Nat.zero_le _) hb)
  · change NodeAt t (w (slotA (111 + b))) ((topLayer gd.pos top w2.word).chains.getD b 0)
    rw [chains_getD_top gd.pos top w2.word hb]
    exact hs4_nd3 b (Nat.zero_le _) hb
end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final
end
section
namespace ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795 (Node nodeLo0 nodeLo1)
open ShrincsGolfCandidate.S2769.Machine.SignVmSafe
open Sr Sr.Packed Sr.UO Sr.UO.Guard.Grid
open Ntt.Pass (w)
open Starts (Parts)
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
namespace RvsHeaderP
def saltCode : List (BitVec 32) := [
  0x0001a2b7#32,  -- lui  x5, 0x1a
  0x0002b303#32,  -- ld   x6, 0(x5)
  0x0082b383#32,  -- ld   x7, 8(x5)
  0x000012b7#32,  -- lui  x5, 0x1
  0x0662b023#32,  -- sd   x6, 0x60(x5)
  0x0672b423#32   -- sd   x7, 0x68(x5)
]
def stripCode : List (BitVec 32) := [
  0x00003337#32,  --  0: lui  x6, 0x3
  0x52033383#32,  --  1: ld   x7, 0x520(x6)
  0x52833403#32,  --  2: ld   x8, 0x528(x6)
  0x0133d393#32,  --  3: srli x7, x7, 19
  0x02d41493#32,  --  4: slli x9, x8, 45
  0x009383b3#32,  --  5: add  x7, x7, x9
  0x01345413#32,  --  6: srli x8, x8, 19
  0x000784b7#32,  --  7: lui  x9, 0x78
  0xa1048493#32,  --  8: addi x9, x9, -1520
  0x02945533#32,  --  9: divu x10, x8, x9
  0x029475b3#32,  -- 10: remu x11, x8, x9
  0x02059593#32,  -- 11: slli x11, x11, 32
  0x0203d613#32,  -- 12: srli x12, x7, 32
  0x00c585b3#32,  -- 13: add  x11, x11, x12
  0x0295d633#32,  -- 14: divu x12, x11, x9
  0x0295f5b3#32,  -- 15: remu x11, x11, x9
  0x02059593#32,  -- 16: slli x11, x11, 32
  0x02039393#32,  -- 17: slli x7, x7, 32
  0x0203d393#32,  -- 18: srli x7, x7, 32
  0x007585b3#32,  -- 19: add  x11, x11, x7
  0x0295d5b3#32,  -- 20: divu x11, x11, x9
  0x02061613#32,  -- 21: slli x12, x12, 32
  0x00b605b3#32,  -- 22: add  x11, x12, x11
  0x08b2b823#32,  -- 23: sd   x11, 0x90(x5)
  0x08a2bc23#32   -- 24: sd   x10, 0x98(x5)
]
def strip0 : List (BitVec 32) := stripCode.take 11
def strip1 : List (BitVec 32) := (stripCode.drop 11).take 5
def strip2 : List (BitVec 32) := (stripCode.drop 16).take 9
shrincs_block saltBlk       := symRun {} saltCode       0x1000#64 6
shrincs_block strip0Blk     := symRun {} strip0         0x1000#64 11
shrincs_block strip1Blk     := symRun {} strip1         0x1000#64 5
shrincs_block strip2Blk     := symRun {} strip2         0x1000#64 9
theorem salt_words_of_spill {s : MachineState} {x : BitVec 256} {fuel i j : Nat} {pos : HTPos}
    (hspill : Resume.Spill s x fuel i j pos) :
    let r := saltAt (saltSeed x) i
    s.getMem 0x1a000#64 = r.extractLsb' 0 64 ∧
    s.getMem 0x1a008#64 = (r.extractLsb' 64 SALT_HI).setWidth 64 := by
  intro r
  have he : StrideRun.value (s.getMem 0x1a000#64) (s.getMem 0x1a008#64) = r.toNat :=
    hspill.salt.trans (StrideRun.salt_eq x i).symm
  have hl := (s.getMem 0x1a000#64).isLt
  have hr : r.toNat < 2 ^ 91 := r.isLt
  unfold StrideRun.value at he
  constructor <;> apply BitVec.eq_of_toNat_eq <;>
    simp only [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
      SALT_HI, SALT_BITS] <;> omega
theorem salt_run {im : Image} {pc : Word} (hc : CodeAt im pc saltCode)
    {s : MachineState} (hpc : s.pc = pc)
    {x : BitVec 256} {fuel i j : Nat} {pos : HTPos} (hspill : Resume.Spill s x fuel i j pos) :
    let r := saltAt (saltSeed x) i
    ∃ t, SafeSteps im s 6 6 t ∧ t.pc = pc + 24#64 ∧ t.getReg .x5 = 0x1000#64 ∧
      t.getMem ADDR_R97 = r.extractLsb' 0 64 ∧
      t.getMem (ADDR_R97 + 8#64) = (r.extractLsb' 64 SALT_HI).setWidth 64 ∧
      MemEqOutside [(0x1060, 0x1070)] s t := by
  intro r
  obtain ⟨hw0, hw1⟩ := salt_words_of_spill hspill
  have hst := symRun_safe_reloc saltBlk rfl hc s hpc (by
    simp only [obligsSafe, saltBlk.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval]; try decide)
  set t := saltBlk.res.st.toState s (saltBlk.res.pc.eval s + (pc - 0x1000#64))
  have hm : MemEqOutside [(0x1060, 0x1070)] s t := by
    intro a ha
    have hout := ha (0x1060, 0x1070) List.mem_cons_self
    rw [show t = _ from rfl, SymState.toState_getMem, memEval_eq_of_ne]
    intro kv hkv heq
    simp only [saltBlk.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;> (subst a; simp [Addr.eval] at hout)
  refine ⟨t, hst, bv_reloc_pc0 pc 24#64, rfl, ?_, ?_, hm⟩
  · simpa [t, SymState.toState_getMem, saltBlk.res, memEval, Addr.eval, E.eval, ADDR_R97] using hw0
  · simpa [t, SymState.toState_getMem, saltBlk.res, memEval, Addr.eval, E.eval, ADDR_R97] using hw1
private theorem getLastD_indep {α : Type} (y : α) (ys : List α) (d₁ d₂ : α) :
    (y :: ys).getLastD d₁ = (y :: ys).getLastD d₂ := by
  induction ys generalizing y d₁ d₂ with
  | nil => rfl
  | cons z zs ih => exact ih z y d₂
private theorem getD_last_eq_getLastD {α : Type} (xs : List α) (d : α) (hne : xs ≠ []) :
    xs.getD (xs.length - 1) d = xs.getLastD d ∧ xs.getLastD d ∈ xs := by
  induction xs generalizing d with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
    cases xs with
    | nil => simp [List.getLastD]
    | cons y ys =>
      obtain ⟨h1, h2⟩ := ih d (List.cons_ne_nil y ys)
      have hsame := getLastD_indep y ys x d
      change (y :: ys).getD ((y :: ys).length - 1) d = (y :: ys).getLastD x ∧
        (y :: ys).getLastD x ∈ x :: y :: ys
      rw [hsame]
      exact ⟨h1, List.mem_cons_of_mem x h2⟩
theorem top_slot_of_layers {s : MachineState} {gd : PairedVerify.Item} {f : FtsOut} {os : Nat → LayerOut}
    (hlim : Limits gd f os) (hl : ∀ l < 4, LayerInMem s gd.pos l (os l)) :
    NodeAt s 0x3520#64 ((os 3).path.getLastD 0) ∧ InMerkle ((os 3).path.getLastD 0) := by
  have h0 : shallow 0 gd.pos.lf0.val = 0 := if_neg (Nat.not_le.mpr gd.pos.lf0.isLt)
  have h2 : shallow 2 gd.pos.lf2.val = 0 := if_neg (Nat.not_le.mpr gd.pos.lf2.isLt)
  have flags (l x : Nat) : shallow l x = 0 ∨ shallow l x = 1 := by unfold shallow; split <;> simp
  have hslot : laySlot gd.pos 3 + layLen gd.pos 3 = 36 ∧ 8 ≤ pathLen 3 (gd.pos.leafAt 3) := by
    simp only [laySlot, layLen, pathLen, HTPos.uLog, HTPos.sh, HTPos.leafAt, h0, h2]
    rcases flags 1 gd.pos.lf1.val with h1 | h1 <;> rcases flags 3 gd.pos.lf3.val with h3 | h3 <;>
      rw [h1, h3] <;> decide
  have hlen : (os 3).path.length = pathLen 3 (gd.pos.leafAt 3) := hlim.lengths 3 (by decide)
  have hne : (os 3).path ≠ [] := by
    intro hemp; rw [hemp] at hlen; simp at hlen; omega
  have hidx_lt : layLen gd.pos 3 < pathLen 3 (gd.pos.leafAt 3) - 1 := by
    unfold layLen; simp; omega
  have hidx_last : layLen gd.pos 3 + 1 = (os 3).path.length - 1 := by
    rw [hlen]; unfold layLen; simp; omega
  obtain ⟨hgetLast0, hmem⟩ := getD_last_eq_getLastD (os 3).path 0 hne
  have hgetLast : (os 3).path.getD (layLen gd.pos 3 + 1) 0 = (os 3).path.getLastD 0 := by
    rw [hidx_last]; exact hgetLast0
  have hnode := (hl 3 (by decide)).path (layLen gd.pos 3) hidx_lt
  rw [hslot.1, hgetLast] at hnode
  exact ⟨hnode, hlim.values 3 (by decide) _ hmem⟩
private theorem strip_div_math (nd : Node) (hnd : InMerkle nd) :
    let lo := (nodeLo0 nd).toNat
    let hi := (nodeLo1 nd).toNat
    let xLo := lo / 2 ^ 19 + (hi % 2 ^ 19) * 2 ^ 45
    let xHi := hi / 2 ^ 19
    let D := 490000
    let qHi := xHi / D
    let rHi := xHi % D
    let v1 := rHi * 2 ^ 32 + xLo / 2 ^ 32
    let q1 := v1 / D
    let r1 := v1 % D
    let v0 := r1 * 2 ^ 32 + xLo % 2 ^ 32
    let q0 := v0 / D
    xLo < 2 ^ 64 ∧ xHi < 2 ^ 64 ∧ v1 < 2 ^ 64 ∧ v0 < 2 ^ 64 ∧
    qHi < 2 ^ 64 ∧ q1 < 2 ^ 32 ∧ q0 < 2 ^ 32 ∧
    (authTopStrip nd).1 % 2 ^ 64 = q1 * 2 ^ 32 + q0 ∧
    (authTopStrip nd).1 / 2 ^ 64 = qHi := by
  intro lo hi xLo xHi D qHi rHi v1 q1 r1 v0 q0
  have h128 : nd.toNat < 2 ^ 128 := lt_of_lt_of_le hnd (by decide)
  have hlo : lo = nd.toNat % 2 ^ 64 := by
    simp [lo, nodeLo0, BitVec.extractLsb'_toNat]
  have hhi : hi = nd.toNat / 2 ^ 64 := by
    simp only [hi, nodeLo1, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by exact h128))
  have hlo_lt : lo < 2 ^ 64 := (nodeLo0 nd).isLt
  have hhi_lt : hi < 2 ^ 64 := (nodeLo1 nd).isLt
  have hDpos : 0 < D := by decide
  have hxLo_lt : xLo < 2 ^ 64 := by
    have h1 : lo / 2 ^ 19 < 2 ^ 45 := Nat.div_lt_of_lt_mul (lt_of_lt_of_le hlo_lt (by decide))
    have h2 : hi % 2 ^ 19 < 2 ^ 19 := Nat.mod_lt _ (by decide)
    have h3 : (hi % 2 ^ 19 + 1) * 2 ^ 45 ≤ 2 ^ 19 * 2 ^ 45 := Nat.mul_le_mul_right _ h2
    have h4 : (2 : Nat) ^ 19 * 2 ^ 45 = 2 ^ 64 := by decide
    dsimp only [xLo]; linarith
  have hxHi_lt : xHi < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) hhi_lt
  have hrHi_lt : rHi < D := Nat.mod_lt _ hDpos
  have hr1_lt : r1 < D := Nat.mod_lt _ hDpos
  have hr0_lt : v0 % D < D := Nat.mod_lt _ hDpos
  have hxLo_div : xLo / 2 ^ 32 < 2 ^ 32 := Nat.div_lt_of_lt_mul (lt_of_lt_of_le hxLo_lt (by decide))
  have hxLo_mod : xLo % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hv1_ltD : v1 < D * 2 ^ 32 := by
    have h1 : (rHi + 1) * 2 ^ 32 ≤ D * 2 ^ 32 := Nat.mul_le_mul_right _ hrHi_lt
    dsimp only [v1]; linarith
  have hv0_ltD : v0 < D * 2 ^ 32 := by
    have h1 : (r1 + 1) * 2 ^ 32 ≤ D * 2 ^ 32 := Nat.mul_le_mul_right _ hr1_lt
    dsimp only [v0]; linarith
  have hv1_64 : v1 < 2 ^ 64 := lt_of_lt_of_le hv1_ltD (by decide)
  have hv0_64 : v0 < 2 ^ 64 := lt_of_lt_of_le hv0_ltD (by decide)
  have hqHi_64 : qHi < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) hxHi_lt
  have hq1_32 : q1 < 2 ^ 32 := Nat.div_lt_of_lt_mul hv1_ltD
  have hq0_32 : q0 < 2 ^ 32 := Nat.div_lt_of_lt_mul hv0_ltD
  have hX : nd.toNat / 2 ^ 19 = xHi * 2 ^ 64 + xLo := by
    have hsplit : nd.toNat = 2 ^ 19 * (xHi * 2 ^ 64 + xLo) + lo % 2 ^ 19 := by
      have hdm := Nat.div_add_mod nd.toNat (2 ^ 64)
      have hdm_lo := Nat.div_add_mod lo (2 ^ 19)
      have hdm_hi := Nat.div_add_mod hi (2 ^ 19)
      have hp1 : (2 : Nat) ^ 64 = 2 ^ 45 * 2 ^ 19 := by decide
      dsimp only [xHi, xLo]
      rw [← hlo, ← hhi] at hdm
      nlinarith
    rw [hsplit, Nat.mul_add_div (by decide), Nat.div_eq_of_lt (Nat.mod_lt _ (by decide)), Nat.add_zero]
  have hQ_eq : (authTopStrip nd).1 = qHi * 2 ^ 64 + (q1 * 2 ^ 32 + q0) := by
    have hstrip : (authTopStrip nd).1 = (nd.toNat / 2 ^ 19) / D := by
      unfold authTopStrip
      dsimp only
      rw [Nat.div_div_eq_div_mul]
      rfl
    rw [hstrip, hX]
    have hdm_hi := Nat.div_add_mod xHi D
    have hdm_v1 := Nat.div_add_mod v1 D
    have hdm_v0 := Nat.div_add_mod v0 D
    have hdm_xLo := Nat.div_add_mod xLo (2 ^ 32)
    have hp64 : (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 := by decide
    have hdecomp : xHi * 2 ^ 64 + xLo = D * (qHi * 2 ^ 64 + (q1 * 2 ^ 32 + q0)) + v0 % D := by
      have hv1_def : v1 = rHi * 2 ^ 32 + xLo / 2 ^ 32 := rfl
      have hv0_def : v0 = r1 * 2 ^ 32 + xLo % 2 ^ 32 := rfl
      have hqHi_def : D * qHi + rHi = xHi := hdm_hi
      have hq1_def : D * q1 + r1 = v1 := hdm_v1
      have hq0_def : D * q0 + v0 % D = v0 := hdm_v0
      nlinarith
    rw [hdecomp, Nat.mul_add_div hDpos, Nat.div_eq_of_lt hr0_lt, Nat.add_zero]
  have hlow_lt : q1 * 2 ^ 32 + q0 < 2 ^ 64 := by
    have h1 : (q1 + 1) * 2 ^ 32 ≤ 2 ^ 32 * 2 ^ 32 := Nat.mul_le_mul_right _ hq1_32
    have h2 : (2 : Nat) ^ 32 * 2 ^ 32 = 2 ^ 64 := by decide
    linarith
  refine ⟨hxLo_lt, hxHi_lt, hv1_64, hv0_64, hqHi_64, hq1_32, hq0_32, ?_, ?_⟩
  · rw [hQ_eq, Nat.add_comm (qHi * 2 ^ 64), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlow_lt]
  · rw [hQ_eq, Nat.add_comm (qHi * 2 ^ 64), Nat.add_mul_div_right _ _ (by positivity),
      Nat.div_eq_of_lt hlow_lt, Nat.zero_add]
private theorem bv_shl_toNat' (x : Word) (k : Nat) (hk : k < 64) :
    (x <<< k).toNat = (x.toNat % 2 ^ (64 - k)) * 2 ^ k := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have h64 : (2 : Nat) ^ 64 = 2 ^ (64 - k) * 2 ^ k := by rw [← pow_add]; congr 1; omega
  rw [h64, Nat.mul_mod_mul_right]
private theorem bv_shr_toNat' (x : Word) (k : Nat) :
    (x >>> k).toNat = x.toNat / 2 ^ k := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
theorem strip_run {im : Image} {pc : Word} (hc : CodeAt im pc stripCode)
    {s : MachineState} (hpc : s.pc = pc) (hx5 : s.getReg .x5 = 0x1000#64)
    {nd : Node} (hnd : InMerkle nd) (hnode : NodeAt s 0x3520#64 nd) :
    ∃ t, SafeSteps im s 25 40 t ∧ t.pc = pc + 100#64 ∧
      W2At t ADDR_CARRY (authTopStrip nd).1 ∧
      MemEqOutside [(0x1090, 0x10a0)] s t := by
  set lo := (nodeLo0 nd).toNat
  set hi := (nodeLo1 nd).toNat
  set xLo := lo / 2 ^ 19 + (hi % 2 ^ 19) * 2 ^ 45
  set xHi := hi / 2 ^ 19
  set D : Nat := 490000
  set qHi := xHi / D
  set rHi := xHi % D
  set v1 := rHi * 2 ^ 32 + xLo / 2 ^ 32
  set q1 := v1 / D
  set r1 := v1 % D
  set v0 := r1 * 2 ^ 32 + xLo % 2 ^ 32
  set q0 := v0 / D
  obtain ⟨hxLo_64, hxHi_64, hv1_64, hv0_64, hqHi_64, hq1_32, hq0_32, hQ_mod, hQ_div⟩ :=
    strip_div_math nd hnd
  have hDne : (BitVec.ofNat 64 D : Word) ≠ 0#64 := by decide
  have hrHi_64 : rHi < 2 ^ 64 := lt_trans (Nat.mod_lt _ (by decide : 0 < D)) (by decide)
  have hr1_64 : r1 < 2 ^ 64 := lt_trans (Nat.mod_lt _ (by decide : 0 < D)) (by decide)
  have hq1_64 : q1 < 2 ^ 64 := lt_trans hq1_32 (by decide)
  have hq0_64 : q0 < 2 ^ 64 := lt_trans hq0_32 (by decide)
  have hc0 : CodeAt im pc strip0 := by simpa [strip0] using CodeAt.sub hc 0 11 (by decide)
  have hs0 := symRun_safe_reloc strip0Blk rfl hc0 s hpc (by
    simp only [obligsSafe, strip0Blk.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval]; try decide)
  set u1 := strip0Blk.res.st.toState s (strip0Blk.res.pc.eval s + (pc - 0x1000#64)) with hu1_def
  have hu1_pc : u1.pc = pc + 44#64 := bv_reloc_pc0 pc 44#64
  have hu1_mem : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have hu1_x5 : u1.getReg .x5 = 0x1000#64 :=
    (SymState.regsPreserved (clob := [.x6, .x7, .x8, .x9, .x10, .x11]) rfl s _ .x5 (by decide)).trans hx5
  have hxLo_bv : (nodeLo0 nd >>> 19) + (nodeLo1 nd <<< 45) = w xLo := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, bv_shr_toNat', bv_shl_toNat' _ 45 (by decide), w,
      bv_ofNat_toNat_of_lt hxLo_64, Nat.mod_eq_of_lt hxLo_64]
  have hxHi_bv : nodeLo1 nd >>> 19 = w xHi := by
    apply BitVec.eq_of_toNat_eq
    rw [bv_shr_toNat', w, bv_ofNat_toNat_of_lt hxHi_64]
  have hu1_x7 : u1.getReg .x7 = w xLo := by
    have h0 := hnode.1; have h1 := hnode.2.1
    change s.getMem 0x3520#64 = nodeLo0 nd at h0
    change s.getMem 0x3528#64 = nodeLo1 nd at h1
    simp only [hu1_def, SymState.toState_getReg, strip0Blk.res, RegFile.get, E.eval, BinOp.eval,
      Addr.eval, h0, h1]
    exact hxLo_bv
  have hu1_x9 : u1.getReg .x9 = w D := rfl
  have hu1_x10 : u1.getReg .x10 = w qHi := by
    have h1 := hnode.2.1; change s.getMem 0x3528#64 = nodeLo1 nd at h1
    simp only [hu1_def, SymState.toState_getReg, strip0Blk.res, RegFile.get, E.eval, BinOp.eval,
      Addr.eval, h1]
    change rv64_divu (nodeLo1 nd >>> 19) (w D) = w qHi
    rw [hxHi_bv]
    apply BitVec.eq_of_toNat_eq
    simp only [w]
    rw [rv64_divu_toNat _ _ hDne, bv_ofNat_toNat_of_lt hxHi_64,
      bv_ofNat_toNat_of_lt (by decide : D < 2 ^ 64), bv_ofNat_toNat_of_lt hqHi_64]
  have hu1_x11 : u1.getReg .x11 = w rHi := by
    have h1 := hnode.2.1; change s.getMem 0x3528#64 = nodeLo1 nd at h1
    simp only [hu1_def, SymState.toState_getReg, strip0Blk.res, RegFile.get, E.eval, BinOp.eval,
      Addr.eval, h1]
    change rv64_remu (nodeLo1 nd >>> 19) (w D) = w rHi
    rw [hxHi_bv]
    apply BitVec.eq_of_toNat_eq
    simp only [w]
    rw [rv64_remu_toNat _ _ hDne, bv_ofNat_toNat_of_lt hxHi_64,
      bv_ofNat_toNat_of_lt (by decide : D < 2 ^ 64), bv_ofNat_toNat_of_lt hrHi_64]
  have hc1 : CodeAt im (pc + 44#64) strip1 := by simpa [strip1] using CodeAt.sub hc 11 5 (by decide)
  have hs1 := symRun_safe_reloc strip1Blk rfl hc1 u1 hu1_pc (by simp [obligsSafe, strip1Blk.res, obligAllSafe])
  set u2 := strip1Blk.res.st.toState u1 (strip1Blk.res.pc.eval u1 + ((pc + 44#64) - 0x1000#64)) with hu2_def
  have hu2_pc : u2.pc = pc + 64#64 := by
    simp only [hu2_def, SymState.toState_pc, strip1Blk.res, E.eval]
    exact bv_reloc_off pc 44#64 _ 64#64 rfl
  have hu2_reg : RegsPreserved [.x11, .x12] u1 u2 := SymState.regsPreserved rfl u1 _
  have hu2_mem : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil rfl u1 _
  have hv1_bv : (w rHi <<< 32) + (w xLo >>> 32) = w v1 := by
    apply BitVec.eq_of_toNat_eq
    simp only [w]
    rw [BitVec.toNat_add, bv_shl_toNat' _ 32 (by decide), bv_shr_toNat',
      bv_ofNat_toNat_of_lt hrHi_64, bv_ofNat_toNat_of_lt hxLo_64, bv_ofNat_toNat_of_lt hv1_64,
      Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide : 0 < D)) (by decide)),
      Nat.mod_eq_of_lt hv1_64]
  have hu2_x12 : u2.getReg .x12 = w q1 := by
    simp only [hu2_def, SymState.toState_getReg, strip1Blk.res, RegFile.get, E.eval, BinOp.eval,
      hu1_x7, hu1_x9, hu1_x11]
    change rv64_divu ((w rHi <<< 32) + (w xLo >>> 32)) (w D) = w q1
    rw [hv1_bv]
    apply BitVec.eq_of_toNat_eq
    simp only [w]
    rw [rv64_divu_toNat _ _ hDne, bv_ofNat_toNat_of_lt hv1_64,
      bv_ofNat_toNat_of_lt (by decide : D < 2 ^ 64), bv_ofNat_toNat_of_lt hq1_64]
  have hu2_x11 : u2.getReg .x11 = w r1 := by
    simp only [hu2_def, SymState.toState_getReg, strip1Blk.res, RegFile.get, E.eval, BinOp.eval,
      hu1_x7, hu1_x9, hu1_x11]
    change rv64_remu ((w rHi <<< 32) + (w xLo >>> 32)) (w D) = w r1
    rw [hv1_bv]
    apply BitVec.eq_of_toNat_eq
    simp only [w]
    rw [rv64_remu_toNat _ _ hDne, bv_ofNat_toNat_of_lt hv1_64,
      bv_ofNat_toNat_of_lt (by decide : D < 2 ^ 64), bv_ofNat_toNat_of_lt hr1_64]
  have hu2_x5 : u2.getReg .x5 = 0x1000#64 := (hu2_reg .x5 (by decide)).trans hu1_x5
  have hu2_x7 : u2.getReg .x7 = w xLo := (hu2_reg .x7 (by decide)).trans hu1_x7
  have hu2_x9 : u2.getReg .x9 = w D := (hu2_reg .x9 (by decide)).trans hu1_x9
  have hu2_x10 : u2.getReg .x10 = w qHi := (hu2_reg .x10 (by decide)).trans hu1_x10
  have hc2 : CodeAt im (pc + 64#64) strip2 := by simpa [strip2] using CodeAt.sub hc 16 9 (by decide)
  have hs2 := symRun_safe_reloc strip2Blk rfl hc2 u2 hu2_pc (by
    simp only [obligsSafe, strip2Blk.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval, hu2_x5]; try decide)
  set u3 := strip2Blk.res.st.toState u2 (strip2Blk.res.pc.eval u2 + ((pc + 64#64) - 0x1000#64)) with hu3_def
  have hu3_pc : u3.pc = pc + 100#64 := by
    simp only [hu3_def, SymState.toState_pc, strip2Blk.res, E.eval]
    exact bv_reloc_off pc 64#64 _ 100#64 rfl
  have hv0_bv : (w r1 <<< 32) + ((w xLo <<< 32) >>> 32) = w v0 := by
    apply BitVec.eq_of_toNat_eq
    simp only [w]
    rw [BitVec.toNat_add, bv_shl_toNat' _ 32 (by decide), bv_shr_toNat', bv_shl_toNat' _ 32 (by decide),
      bv_ofNat_toNat_of_lt hr1_64, bv_ofNat_toNat_of_lt hxLo_64, bv_ofNat_toNat_of_lt hv0_64,
      Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide : 0 < D)) (by decide)),
      Nat.mul_div_cancel _ (by decide), Nat.mod_eq_of_lt hv0_64]
  have hq0_bv : rv64_divu ((w r1 <<< 32) + ((w xLo <<< 32) >>> 32)) (w D) = w q0 := by
    rw [hv0_bv]
    apply BitVec.eq_of_toNat_eq
    simp only [w]
    rw [rv64_divu_toNat _ _ hDne, bv_ofNat_toNat_of_lt hv0_64,
      bv_ofNat_toNat_of_lt (by decide : D < 2 ^ 64), bv_ofNat_toNat_of_lt hq0_64]
  have hQLo_bv : (w q1 <<< 32) + w q0 = BitVec.ofNat 64 (authTopStrip nd).1 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, bv_shl_toNat' _ 32 (by decide), w, w,
      bv_ofNat_toNat_of_lt hq1_64, bv_ofNat_toNat_of_lt hq0_64,
      Nat.mod_eq_of_lt hq1_32, BitVec.toNat_ofNat, hQ_mod]
    have hlow : q1 * 2 ^ 32 + q0 < 2 ^ 64 := by
      have hq0' : q0 < 2 ^ 32 := hq0_32
      have h1 : (q1 + 1) * 2 ^ 32 ≤ 2 ^ 32 * 2 ^ 32 := Nat.mul_le_mul_right _ hq1_32
      have h2 : (2 : Nat) ^ 32 * 2 ^ 32 = 2 ^ 64 := by decide
      linarith [hq0']
    exact Nat.mod_eq_of_lt hlow
  have hW2 : W2At u3 ADDR_CARRY (authTopStrip nd).1 := by
    constructor
    · simp only [hu3_def, SymState.toState_getMem, strip2Blk.res, memEval, Addr.eval, E.eval,
        BinOp.eval, hu2_x5, hu2_x7, hu2_x9, hu2_x11, hu2_x12, ADDR_CARRY]
      change (if (0x1090#64 : Word) = 0x1098#64 then _ else if (0x1090#64 : Word) = 0x1090#64 then
        (w q1 <<< 32) + rv64_divu ((w r1 <<< 32) + ((w xLo <<< 32) >>> 32)) (w D) else _) = _
      rw [if_neg (by decide), if_pos rfl, hq0_bv, hQLo_bv]
    · simp only [hu3_def, SymState.toState_getMem, strip2Blk.res, memEval, Addr.eval, E.eval,
        BinOp.eval, hu2_x5, hu2_x10, ADDR_CARRY]
      change (if (0x1098#64 : Word) = 0x1098#64 then w qHi else _) = BitVec.ofNat 64 ((authTopStrip nd).1 / 2 ^ 64)
      rw [if_pos rfl, hQ_div]
  have hm : MemEqOutside [(0x1090, 0x10a0)] s u3 := by
    intro a ha
    have hout := ha (0x1090, 0x10a0) List.mem_cons_self
    rw [hu3_def, SymState.toState_getMem, memEval_eq_of_ne]
    · exact (hu2_mem a).trans (hu1_mem a)
    · intro kv hkv heq
      simp only [strip2Blk.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl <;>
        (simp only [Addr.eval, E.eval, hu2_x5] at heq; subst a; revert hout; decide)
  exact ⟨u3, SafeSteps.of_eq ((hs0.trans hs1).trans hs2)
    (by simp [strip0Blk.res, strip1Blk.res, strip2Blk.res])
    (by simp [strip0Blk.res, strip1Blk.res, strip2Blk.res]), hu3_pc, hW2, hm⟩
def packSetup : List (BitVec 32) := [0x00fa0137,0x074000ef]
def haltPrep : List (BitVec 32) := [0x00100293,0x00000513]
def code := saltCode ++ stripCode ++ packSetup ++ haltPrep ++ [0x00000073#32]
theorem length : code.length = 36 := rfl
shrincs_block setupBlk := symRun {} packSetup 0x1f74#64 2
shrincs_block haltBlk := symRun {} haltPrep 0x1f7c#64 2
end RvsHeaderP
def headerCode : List (BitVec 32) := RvsHeaderP.code
theorem header_fits : headerCode.length ≤ 278 := by decide
open RvsHeaderP in
theorem header_run {im : Image} (hc : CodeAt im 0x1ef8 headerCode) : HeaderSpec im := by
  intro hfields hpack s gd f os x fuel i j hpc hro hrt hspill hdig hlim hfts hlayers
  have hsalt : CodeAt im 0x1ef8#64 saltCode := CodeAt.sub hc 0 6 (by decide)
  have hstrip : CodeAt im 0x1f10#64 stripCode := CodeAt.sub hc 6 25 (by decide)
  have hsetup : CodeAt im 0x1f74#64 RvsHeaderP.packSetup := CodeAt.sub hc 31 2 (by decide)
  have hhalt : CodeAt im 0x1f7c#64 haltPrep := CodeAt.sub hc 33 2 (by decide)
  have hecall : CodeAt im 0x1f84#64 [0x73#32] := CodeAt.sub hc 35 1 (by decide)
  obtain ⟨s1, hs1, hs1_pc, hs1_x5, hs1_r0, hs1_r1, hs1_fr⟩ :=
    RvsHeaderP.salt_run hsalt hpc hspill
  obtain ⟨htop_node, htop_merkle⟩ := RvsHeaderP.top_slot_of_layers hlim hlayers
  have htop_node1 : NodeAt s1 0x3520#64 ((os 3).path.getLastD 0) :=
    ⟨(hs1_fr _ (by simp)).trans htop_node.1,
     (hs1_fr _ (by simp)).trans htop_node.2.1,
     (hs1_fr _ (by simp)).trans htop_node.2.2⟩
  obtain ⟨s2, hs2, hs2_pc, hs2_carry, hs2_fr⟩ :=
    RvsHeaderP.strip_run hstrip hs1_pc hs1_x5 htop_merkle htop_node1
  let s3 := setupBlk.res.toState s2
  have hs3 : SafeSteps im s2 2 2 s3 := symRun_safe_sound setupBlk hsetup s2 hs2_pc trivial
  have hs3_x2 : s3.getReg .x2 = 0xfa0000#64 := rfl
  have hs3_x1 : s3.getReg .x1 = 0x1f7c#64 := by
    simp only [s3,Result.toState_getReg,setupBlk.res,RegFile.get,E.eval,BinOp.eval]
    try decide
  have hfr_all : MemEqOutside [(0x1060, 0x1070), (0x1090, 0x10a0)] s s3 :=
    across hs1_fr hs2_fr
  have hkeep_ge (a : Word) (ha : 0x1578 ≤ a.toNat) : s3.getMem a = s.getMem a :=
    hfr_all a (by intro rng hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                  rcases hrng with rfl | rfl <;> omega)
  have hnode_ge {n : Nat} {y : Node} (hn : 0x1578 ≤ n) (hhi : n + 16 < 2 ^ 64)
      (h : NodeAt s (BitVec.ofNat 64 n) y) : NodeAt s3 (BitVec.ofNat 64 n) y := by
    have h0 : (BitVec.ofNat 64 n).toNat = n := bv_ofNat_toNat_of_lt (by omega)
    have h8 : (BitVec.ofNat 64 n + 8#64).toNat = n + 8 := by
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]
    have h16 : (BitVec.ofNat 64 n + 16#64).toNat = n + 16 := by
      rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]
    exact ⟨(hkeep_ge _ (by omega)).trans h.1, (hkeep_ge _ (by omega)).trans h.2.1,
           (hkeep_ge _ (by omega)).trans h.2.2⟩
  have hro3 : Survive.RodataAt s3 := by
    intro idx hidx
    have hlen : verifyData.length = 50032 := verifyData_length
    rw [hlen] at hidx
    refine (hkeep_ge _ ?_).trans (hro idx (by rw [hlen]; exact hidx))
    rw [bv_ofNat_toNat_of_lt (by unfold RO_FOLD_ODD; omega)]
    unfold RO_FOLD_ODD; omega
  have hrt3 : RouteTabAt s3 := fun f => by
    have hf := f.isLt
    refine ⟨fun j hj => (hkeep_ge _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans ((hrt f).1 j hj),
      (hkeep_ge _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hrt f).2⟩
  have hfts3 : FtsInMem s3 (PairedVerify.old gd) f := by
    have hlg := FtsSignP.uLog_mem (PairedVerify.old gd).pos
    refine ⟨hnode_ge (by decide) (by decide) hfts.guard,
      fun idx hidx => hnode_ge (by unfold slotA; omega) (by unfold slotA; omega) (hfts.edges idx hidx),
      fun k hk => hnode_ge (by unfold mnodeA; omega) (by unfold mnodeA; omega) (hfts.path k hk),
      ?_⟩
    unfold NonceAt
    exact (hkeep_ge _ (by decide)).trans hfts.nonce
  have hlayers3 : ∀ l < 4, LayerInMem s3 gd.pos l (os l) := by
    intro l hl
    have hl_s := hlayers l hl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · refine (hfr_all _ ?_).trans hl_s.ctr
      have ha : (ADDR_CTRS + BitVec.ofNat 64 (8 * l)).toNat = 0x1070 + 8 * l := by
        rw [show (ADDR_CTRS : Word) = BitVec.ofNat 64 0x1070 from rfl, bv_ofNat_add]
        exact bv_ofNat_toNat_of_lt (by omega)
      simp [ha]; omega
    · unfold NonceAt
      refine (hkeep_ge _ ?_).trans hl_s.nonce
      rw [show (ADDR_SMALL_DIGS : Word) = BitVec.ofNat 64 0x1a00 from rfl, bv_ofNat_add,
        bv_ofNat_toNat_of_lt (by omega)]
      omega
    · have ha0 : (ADDR_CARRY + BitVec.ofNat 64 (16 * (l + 1))).toNat = 0x1090 + 16 * (l + 1) := by
        rw [show (ADDR_CARRY : Word) = BitVec.ofNat 64 0x1090 from rfl, bv_ofNat_add]
        exact bv_ofNat_toNat_of_lt (by omega)
      have ha8 : (ADDR_CARRY + BitVec.ofNat 64 (16 * (l + 1)) + 8#64).toNat = 0x1090 + 16 * (l + 1) + 8 := by
        rw [show (ADDR_CARRY : Word) = BitVec.ofNat 64 0x1090 from rfl,
          show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add, bv_ofNat_add]
        exact bv_ofNat_toNat_of_lt (by omega)
      exact ⟨(hfr_all _ (by simp [ha0]; omega)).trans hl_s.rem.1,
             (hfr_all _ (by simp [ha8]; omega)).trans hl_s.rem.2⟩
    · intro c hc_lt
      have hbound : 1 + htChainOff l + c < 200 := by
        interval_cases l <;> simp only [htL, htChainOff] at hc_lt ⊢ <;> omega
      exact hnode_ge (by unfold slotA; omega) (by unfold slotA; omega) (hl_s.chains c hc_lt)
    · intro k hk
      have hlg := FtsSignP.uLog_mem gd.pos
      have hbound : laySlot gd.pos l + k < 64 := by
        interval_cases l <;> simp [laySlot, layLen, pathLen, htHeight] at hk ⊢ <;> omega
      exact hnode_ge (by unfold mnodeA; omega) (by unfold mnodeA; omega) (hl_s.path k hk)
  have hdig3 : PackLeaves s3 (PairedVerify.old gd) := by
    constructor
    intro l hl
    have ha : (ADDR_POS + BitVec.ofNat 64 (8 + 8 * l)).toNat = 0x10e0 + (8 + 8 * l) := by
      rw [show (ADDR_POS : Word) = BitVec.ofNat 64 0x10e0 from rfl, bv_ofNat_add]
      exact bv_ofNat_toNat_of_lt (by omega)
    exact (hfr_all _ (by simp [ha]; omega)).trans (hdig.leaf l hl)
  obtain ⟨henc, hmerkle, hpackmem⟩ :=
    hfields hlim (saltAt_lt (saltSeed x) i) hfts3 hlayers3
      ((hs2_fr _ (by decide)).trans hs1_r0) ((hs2_fr _ (by decide)).trans hs1_r1) hs2_carry
  have hsp3 : SFit.stack s3 80 := by
    unfold SFit.stack; rw [hs3_x2]; decide
  obtain ⟨u, kp, cp, hkp, hcp, hpack_steps, hret, hbuf⟩ :=
    hpack.mkSig_run s3 (saltAt (saltSeed x) i) (PairedVerify.old gd) f os rfl
      henc hmerkle hro3 hrt3 hpackmem hdig3 hsp3
  have pu : u.pc = 0x1f7c#64 := by rw [hret.1,hs3_x1]; decide
  let t := haltBlk.res.toState u
  have ut : SafeSteps im u 2 2 t := symRun_safe_sound haltBlk hhalt u pu trivial
  exact ⟨t,6+25+2+kp+2,6+40+2+cp+2,by omega,by omega,
    (((hs1.trans hs2).trans hs3).trans hpack_steps).trans ut,
    (hecall.fetch t rfl).trans decode_ecall,rfl,rfl,fun sig hsig => Option.some.inj hsig ▸ hbuf⟩
end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final
end
section
namespace ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795 (Node)
open Sr Sr.Packed Sr.UO Sr.UO.Guard.Grid
open Ntt.Pass (w)
open Starts (Parts)
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
def searchCode : List (BitVec 32) :=
  [0xe25ff06f#32, 0x0040006f#32, 0xd98fe1ef#32, 0x97cfe06f#32]
theorem search_fits : searchCode.length ≤ 4 := by decide
namespace RvsSearch
private abbrev hitIdxCode : List (BitVec 32) :=
  [0x419a82b3#32, 0x01800313#32, 0x0262d2b3#32, 0xfff28293#32,
   0x080db303#32, 0x088db383#32, 0x020d8e13#32, 0x01c38863#32]
private abbrev hitSwapCode : List (BitVec 32) :=
  [0x00028393#32, 0x00030293#32, 0x00038313#32]
private abbrev hitIncCode : List (BitVec 32) :=
  [0x00128c93#32, 0x00130c13#32]
shrincs_block hitIdxBlk := symRun {} hitIdxCode 0x1ac4#64 8
shrincs_block hitSwapBlk := symRun {} hitSwapCode 0x1ae4#64 3
shrincs_block hitIncBlk := symRun {} hitIncCode 0x1af0#64 2
private theorem searchHit_idx_eq :
    (Parts.searchHitCode.drop 0).take 8 = hitIdxCode := by decide
private theorem searchHit_swap_eq :
    (Parts.searchHitCode.drop 8).take 3 = hitSwapCode := by decide
private theorem searchHit_inc_eq :
    (Parts.searchHitCode.drop 11).take 2 = hitIncCode := by decide
private theorem exhaust_jump {im : Image} (hc : CodeAt im 0x393c searchCode)
    {s : MachineState} (pc : s.pc = 0x393c) :
    Steps im s 1 1 (s.setPC 0x3760) := by
  have hf : fetch im s = some (.base (.JAL .x0 0x1ffe24#21)) :=
    (CodeAt.fetch_at hc 0 0xe25ff06f#32 rfl s (by rw [pc]; rfl)).trans rfl
  have run := Steps.of_j hf
  rw [pc] at run
  exact run
private theorem hit_jump {im : Image} (hc : CodeAt im 0x393c searchCode)
    {s : MachineState} (pc : s.pc = 0x3948) :
    Steps im s 1 1 (s.setPC 0x1ac4) := by
  have hf : fetch im s = some (.base (.JAL .x0 0x1fe17c#21)) :=
    (CodeAt.fetch_at hc 3 0x97cfe06f#32 rfl s (by rw [pc]; rfl)).trans rfl
  have run := Steps.of_j hf
  rw [pc] at run
  exact run
private theorem offer_enter {im : Image} (hc : CodeAt im 0x393c searchCode)
    {s : MachineState} (pc : s.pc = 0x3940) :
    Steps im s 2 2 ((s.setReg .x3 0x3948).setPC rootPC) := by
  have hf1 : fetch im s = some (.base (.JAL .x0 0x000004#21)) :=
    (CodeAt.fetch_at hc 1 0x0040006f#32 rfl s (by rw [pc]; rfl)).trans rfl
  have st1 : Steps im s 1 1 (s.setPC 0x3944) := by
    have run := Steps.of_j hf1
    rw [pc] at run
    exact run
  let u := s.setPC 0x3944
  have hpcu : u.pc = 0x3944 := rfl
  have hf2 : fetch im u = some (.base (.JAL .x3 0x1fe598#21)) :=
    (CodeAt.fetch_at hc 2 0xd98fe1ef#32 rfl u hpcu).trans rfl
  have hs2 : ordinaryStep u (.base (.JAL .x3 0x1fe598#21)) =
      some ((s.setReg .x3 0x3948).setPC rootPC) := by
    simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, hpcu]
    rfl
  exact st1.trans (Steps.step hf2 hs2 (Steps.refl _))
private theorem index_eq {p b : Word} {B y : Nat}
    (base : b + 24#64 = BitVec.ofNat 64 B)
    (ptr : p = BitVec.ofNat 64 (B + 24 * y)) (hy : y < 65536) :
    (p - b) / 24#64 + 18446744073709551615#64 = BitVec.ofNat 64 y := by
  have h : p - b = BitVec.ofNat 64 (24 * (y + 1)) := by
    rw [ptr, BitVec.ofNat_add, ← base, Nat.mul_add, Nat.mul_one, BitVec.ofNat_add]
    rw [BitVec.add_assoc, BitVec.add_comm (24#64), BitVec.add_comm b, BitVec.add_sub_cancel]
  have div : (p - b) / 24#64 = BitVec.ofNat 64 (y + 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [h, BitVec.toNat_udiv, bv_ofNat_toNat_of_lt (by omega),
      bv_ofNat_toNat_of_lt (by omega : y + 1 < 2 ^ 64)]
    exact Nat.mul_div_cancel_left _ (by decide : 0 < 24)
  rw [div, ofN_dec]
private theorem hit_exit {im : Image} (hc : CodeAt im 0x393c searchCode)
    (hcHit : CodeAt im 0x1ac4 Parts.searchHitCode) (rd : Reader im)
    {s : MachineState} (pc : s.pc = hitPC) (link : s.getReg .x3 = 0x3948) {B st e y : Nat}
    (base : s.getReg .x25 + 24#64 = BitVec.ofNat 64 B)
    (ptr : s.getReg .x21 = BitVec.ofNat 64 (B + 24 * y)) (hy : y < 65536)
    (ubase : s.getReg .x27 = BitVec.ofNat 64 UB)
    (fixed : ub s 128 = BitVec.ofNat 64 e) (dest : ub s 136 = BitVec.ofNat 64 (ptU st)) :
    ∃ t n, n ≤ 16 ∧ Steps im s n (n + 3) t ∧ t.pc = 0x1af8 ∧
      t.getReg .x24 = w ((prU st e y).1 + 1) ∧ t.getReg .x25 = w ((prU st e y).2 + 1) ∧
      RegsPreserved Retry.hitClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have pre : Steps im s 3 3 (s.setPC 0x1ac4) :=
    (rd.hit s pc link).trans (hit_jump hc (s := s.setPC 0x3948) rfl)
  have cIdx : CodeAt im 0x1ac4 hitIdxCode := by
    have h := CodeAt.sub hcHit 0 8 (by decide)
    rw [searchHit_idx_eq] at h
    exact h
  have cSwap : CodeAt im 0x1ae4 hitSwapCode := by
    have h := CodeAt.sub hcHit 8 3 (by decide)
    rw [searchHit_swap_eq] at h
    exact h
  have cInc : CodeAt im 0x1af0 hitIncCode := by
    have h := CodeAt.sub hcHit 11 2 (by decide)
    rw [searchHit_inc_eq] at h
    exact h
  have ubase' : (s.setPC 0x1ac4).getReg .x27 = BitVec.ofNat 64 UB := ubase
  have run : Steps im s 11 14 (hitIdxBlk.res.toState (s.setPC 0x1ac4)) :=
    pre.trans (symRun_sound hitIdxBlk cIdx (s.setPC 0x1ac4) rfl (by
      simp only [Result.obligs, hitIdxBlk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, ubase']
      decide))
  let u := hitIdxBlk.res.toState (s.setPC 0x1ac4)
  have ys : u.getReg .x5 = BitVec.ofNat 64 y := index_eq base ptr hy
  have es : u.getReg .x6 = BitVec.ofNat 64 e := by
    change s.getMem (s.getReg .x27 + 128#64) = _
    rw [ubase]; exact fixed
  have side : u.pc = if st % 2 = 1 then 0x1af0 else 0x1ae4 := by
    simp only [u, Result.toState_pc, hitIdxBlk.res, E.eval, CmpOp.eval, beq_iff_eq]
    change (if s.getMem (s.getReg .x27 + 136#64) = s.getReg .x27 + 32#64 then _ else _) = _
    rw [ubase]
    change (if ub s 136 = _ then _ else _) = _
    rw [dest]
    unfold ptU
    split <;> decide
  have g : RegsPreserved Retry.hitClob s u := SymState.regsPreserved rfl (s.setPC 0x1ac4) _
  have mem : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl (s.setPC 0x1ac4) _
  change Steps im s 11 14 u at run
  generalize u = v at ys es side g mem run
  by_cases odd : st % 2 = 1
  · rw [if_pos odd] at side
    have finish := symRun_sound hitIncBlk cInc v side trivial
    refine ⟨_, 13, by decide, run.trans finish, rfl, ?_, ?_,
      g.trans (SymState.regsPreserved (clob := Retry.hitClob) rfl v _) (by decide) (by decide),
      fun a => mem a⟩
    · change v.getReg .x6 + 1#64 = _
      rw [es, prU, if_pos odd, w, BitVec.ofNat_add]
    · change v.getReg .x5 + 1#64 = _
      rw [ys, prU, if_pos odd, w, BitVec.ofNat_add]
  · rw [if_neg odd] at side
    have swap := symRun_sound hitSwapBlk cSwap v side trivial
    have finish := symRun_sound hitIncBlk cInc _
      (show (hitSwapBlk.res.toState v).pc = 0x1af0 from rfl) trivial
    have g' : RegsPreserved Retry.hitClob v (hitSwapBlk.res.toState v) :=
      SymState.regsPreserved rfl v _
    refine ⟨_, 16, le_rfl, (run.trans swap).trans finish, rfl, ?_, ?_,
      (g.trans (c := Retry.hitClob) g' (by decide) (by decide)).trans
        (SymState.regsPreserved (clob := Retry.hitClob) rfl _ _) (by decide) (by decide),
      fun a => mem a⟩
    · change v.getReg .x5 + 1#64 = _
      rw [ys, prU, if_neg odd, w, BitVec.ofNat_add]
    · change v.getReg .x6 + 1#64 = _
      rw [es, prU, if_neg odd, w, BitVec.ofNat_add]
private theorem frame_writes {s t : MachineState} (h : Route.Frame s t) :
    MemEqOutside searchWrites s t := by
  intro a ha
  apply h.mem
  simp only [searchWrites, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true] at ha
  rintro (h1 | h2 | ⟨k, hk, h3, h4⟩)
  · omega
  · omega
  · unfold stateAddr at h3 h4; omega
private theorem root_writes {s t : MachineState} (h : MemEqOutside (rootRange 0xf90000) s t) :
    MemEqOutside searchWrites s t := by
  intro a ha
  apply h
  simp only [searchWrites, rootRange, UB, stateAddr, List.forall_mem_cons, List.not_mem_nil,
    false_implies, implies_true, and_true] at ha ⊢
  omega
private theorem frame_ub {s t : MachineState} (h : Route.Frame s t) {k : Nat} (hk : k ≤ 120) :
    ub t k = ub s k := by
  apply h.mem
  rw [bv_ofNat_toNat_of_lt (by unfold UB; omega)]
  rintro (h1 | h2 | ⟨j, hj, h3, h4⟩) <;> simp only [UB, stateAddr] at * <;> omega
private theorem frame_offerFix {U : Up} {s t : MachineState}
    (h : Route.Frame s t) (fx : OfferFix U s) : OfferFix U t := by
  obtain ⟨ro,tab,clip⟩ := Retry.Job.readonly_frame fx (frame_writes h) (by
    simp only [searchWrites, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true]
    decide)
  refine ⟨(frame_ub h (by decide)).trans fx.hd, (frame_ub h (by decide)).trans fx.tree,
    (frame_ub h (by decide)).trans fx.z6, (frame_ub h (by decide)).trans fx.z7,
    (frame_ub h (by decide)).trans fx.cr, (frame_ub h (by decide)).trans fx.m, fx.addr, ro, tab, clip⟩
private theorem root_offerFix {U : Up} {s t : MachineState}
    (mem : MemEqOutside (rootRange 0xf90000) s t) (fx : OfferFix U s) : OfferFix U t := by
  have keep (z : Nat) (hz : z < 16 ∨ 48 ≤ z ∧ z < 64 ∨ 96 ≤ z ∧ z < 112) :
      ub t z = ub s z := by
    apply mem
    rw [bv_ofNat_toNat_of_lt (by unfold UB; omega)]
    simp only [UB, rootRange, stateAddr, List.forall_mem_cons, List.not_mem_nil,
      false_implies, implies_true, and_true]
    omega
  obtain ⟨ro,tab,clip⟩ := Retry.Job.readonly_frame fx mem (by
    simp only [UB, rootRange, stateAddr, List.forall_mem_cons, List.not_mem_nil,
      false_implies, implies_true, and_true]
    decide)
  refine ⟨(keep _ (by decide)).trans fx.hd, (keep _ (by decide)).trans fx.tree,
    (keep _ (by decide)).trans fx.z6, (keep _ (by decide)).trans fx.z7,
    (keep _ (by decide)).trans fx.cr, (keep _ (by decide)).trans fx.m, fx.addr, ro, tab, clip⟩
private theorem root_desc {u : Nat} {s t : MachineState} (hu : 4 ≤ u) (hv : u ≤ 6)
    (desc : Descriptors u s) (mem : MemEqOutside (rootRange 0xf90000) s t) :
    Descriptors u t := by
  refine Walk.rows_keep hu hv desc fun k hk n hn => ?_
  apply Route.offer_mem mem
  unfold stateAddr; omega
private theorem root_children {u m n₀ : Nat} {l r : Tr} {s t : MachineState} {h : HalfP}
    (hu : 4 ≤ u) (hv : u ≤ 6) (shape : Guard.Describes u 0 (.join m n₀ l r))
    (live : Route.Live u m n₀ l r 1 [] s h)
    (mem : MemEqOutside (rootRange 0xf90000) s t) :
    Route.StateAt u t l 2 h.l ∧ Route.StateAt u t r 3 h.r := by
  have keep := Route.offer_mem mem
  obtain ⟨kids, same⟩ := Route.high_from (first := 2) (s := s) (t := t) (by decide) le_rfl hu hv
    (fun z zl zh => keep z (by unfold stateAddr; omega))
  have lim : 4 ≤ 2 ^ (u + 4) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ u + 4)
  have sl : Guard.Describes u (2 * 1).log2 l := shape.2.2.1
  have sr : Guard.Describes u (2 * 1 + 1).log2 r := shape.2.2.2
  obtain ⟨⟨_, _, _, _, al, ar⟩, ev, ix⟩ := live
  exact ⟨al.move hu hv (by decide) sl ev.2.2.2.1 ix.2.2.1 (kids _ le_rfl (by omega))
      (fun j sub => same j sub.geZ),
    ar.move hu hv (by decide) sr ev.2.2.2.2 ix.2.2.2 (kids _ (by decide) (by omega))
      (fun j sub => same j (by have := sub.geZ; omega))⟩
private theorem upOK_parentF (gd : PairedVerify.Item) {cr : Nat} (hcr : cr < htCarryT 0) :
    UpOK (parentF gd cr) := by
  refine ⟨show 0 ≤ 0 ∧ 0 < 4 by decide, ?_, ?_,
    show RO_META % 8 = 0 ∧ RO_META + 128 ≤ 2 ^ 24 by decide⟩
  · change gd.pos.lf0.val < 4096
    have := gd.pos.lf0.isLt
    have : htN 0 = 512 := rfl
    omega
  · change cr < 2 ^ 64
    have : htCarryT 0 < 2 ^ 64 := by decide
    omega
private theorem even_step_le {m n₀ : Nat} {l r : Tr} {h : HalfP}
    (ev : Even (.join m n₀ l r) (.join [] h.l h.r h.s h.q)) :
    h.s ≤ l.cap + r.cap := by
  obtain ⟨_, ll, lr, el, er⟩ := ev
  have hl := Z.Even.capZ el
  have hr := Z.Even.capZ er
  omega
private theorem rem_step {u m n₀ : Nat} {l r : Tr} {h b : HalfP} {fee : Nat}
    (evh : Even (.join m n₀ l r) (.join [] h.l h.r h.s h.q))
    (evb : Even (.join m n₀ l r) (.join [] b.l b.r b.s b.q))
    (hfee : fee + Route.amount Route.price (u + 3) h ≤ Route.amount Route.price (u + 3) b + 32) :
    fee + (Route.remaining (u + 2) l b.l + Route.remaining (u + 2) r b.r) ≤
      Route.remaining (u + 2) l h.l + Route.remaining (u + 2) r h.r + 32 := by
  have hlh := Route.paid_le (w := Route.price) (k := u + 2) evh.2.2.2.1
  have hrh := Route.paid_le (w := Route.price) (k := u + 2) evh.2.2.2.2
  have hlb := Route.paid_le (w := Route.price) (k := u + 2) evb.2.2.2.1
  have hrb := Route.paid_le (w := Route.price) (k := u + 2) evb.2.2.2.2
  simp only [Route.remaining, Route.amount, show u + 3 - 1 = u + 2 by omega] at hfee ⊢
  omega
private def tryBudget (u : Nat) (l r : Tr) (f n j : Nat) (h : HalfP) : Nat :=
  Route.remaining (u + 2) l h.l + Route.remaining (u + 2) r h.r +
  80 * f + 58 * n + 13800 * (j + 1) + 58 * max l.cap r.cap + 300
private def TryPost (u m n₀ : Nat) (l r : Tr) (cr : Nat) (s : MachineState) (n : Nat) (h : HalfP)
    (t : MachineState) (z : Answer) (_cost blocks : Nat) : Prop :=
  MemEqOutside searchWrites s t ∧
  blocks + Route.amount ftsWeight (u + 3) h ≤ (Tr.join m n₀ l r).lazyHard ftsWeight (u + 3) + n ∧
  ((t.pc = 0x3760 ∧ z = none) ∨ ∃ a b x y ans,
    Candidate u t a b x y ∧ z = chosen a b x y ans ∧
    WDigs t ((HT0.checked cr ans).getD []) (htL 0))
private theorem try_run {im : Image} (hc : CodeAt im 0x393c searchCode)
    (hcHit : CodeAt im 0x1ac4 Parts.searchHitCode) (rd : Reader im)
    (hw : Walk.At im) (hr : Route.At im) (hb : Guard.Blocks im)
    {gd : PairedVerify.Item} {o : Mid.Sign.OwnerOut} {cr m n₀ : Nat} {l r : Tr}
    (eq : ftsShape gd.pos.uLog = .join m n₀ l r)
    (shape : Guard.Describes gd.pos.uLog 0 (.join m n₀ l r))
    (hcr : cr < htCarryT 0) :
    ∀ (f : Nat) {s : MachineState} {n j : Nat} {h : HalfP},
      Walk.Env s gd.pos.uLog gd.pos.nat o.1 (PairedVerify.digits PairedVerify.books gd 0) →
      s.pc = 0x36fc → Here s 1 →
      Route.Live gd.pos.uLog m n₀ l r 1 [] s h → h.q = [] →
      OfferFix (parentF gd cr) s →
      ub s 112 = w n → ub s 120 = w j →
      1 ≤ n → n < 2 ^ 32 → j < 2 ^ 32 →
      l.cap + r.cap < f + h.s →
      let u := gd.pos.uLog
      let ctx := Route.context u gd.pos.nat o.1 (PairedVerify.digits PairedVerify.books gd 0)
        (htTree 0 gd.pos.nat) (gd.pos.leafAt 0)
      Amt im s (tryP ctx (PairedVerify.choose0 cr) m l r (u + 3) f n j h)
        (tryBudget u l r f n j h)
        (TryPost u m n₀ l r cr s n h) := by
  intro f
  induction f with
  | zero =>
    intro s n j h _ _ _ live _ _ _ _ _ _ _ fuel
    have := even_step_le live.even
    omega
  | succ f ih =>
    intro s n j h env pc here live empty fix offers skips nz hn hj fuel
    dsimp only
    set u := gd.pos.uLog
    set ctx := Route.context u gd.pos.nat o.1 (PairedVerify.digits PairedVerify.books gd 0)
      (htTree 0 gd.pos.nat) (gd.pos.leafAt 0)
    rw [tryP]
    have rrun := Route.root_run (tree := htTree 0 gd.pos.nat) (lf := gd.pos.leafAt 0)
      hr hw hb shape env pc here live empty
    change Amt im s (fillP m (nextP ctx l (u + 3 - 1) 0) (nextP ctx r (u + 3 - 1) 1)
      (l.cap + r.cap) h) (Route.fillCost u l r h) (Route.RootResult u m n₀ l r s h) at rrun
    refine Amt.bind rrun (by unfold Route.fillCost tryBudget; omega) ?_
    rintro u₁ ⟨ok, b⟩ fee₁ blocks₁ le₁ post₁
    have hblk := post₁.2.1
    dsimp only at hblk
    have htr := post₁.1
    have w1 : MemEqOutside searchWrites s u₁ := frame_writes htr.frame
    have env₁ := htr.frame.env env
    have fix₁ := frame_offerFix htr.frame fix
    have off₁ : ub u₁ 112 = w n := (frame_ub htr.frame (by decide)).trans offers
    have sk₁ : ub u₁ 120 = w j := (frame_ub htr.frame (by decide)).trans skips
    cases ok with
    | false =>
      have res := post₁.2.2
      simp only [Bool.false_eq_true, if_false, restUP] at res ⊢
      obtain ⟨pu, _, live₁⟩ := res
      have blkLe : blocks₁ + Route.amount ftsWeight (u + 3) h ≤
          (Tr.join m n₀ l r).lazyHard ftsWeight (u + 3) := by
        simpa using Route.RootResult.blocks post₁
      refine (Amt.steps (k1 := 1) (K := 0) (exhaust_jump hc pu) le_rfl le_rfl (Amt.pure ?_)).mono
        (by unfold Route.fillCost at le₁; unfold tryBudget; omega) (fun _ _ _ _ _ g => g)
      exact ⟨w1, by omega, Or.inl ⟨rfl, rfl⟩⟩
    | true =>
      have res := post₁.2.2
      simp only [if_true] at res ⊢
      obtain ⟨hfee₁, hadv, wait⟩ := res
      have remStep := rem_step live.even wait.live.even hfee₁
      dsimp only at remStep
      have step_enter := offer_enter hc wait.pc
      have upOk := upOK_parentF gd hcr
      have offRun := wait.offers rd.code 0x3948 env₁ rfl upOk fix₁ off₁ sk₁ nz hn hj
      change Amt im ((u₁.setReg .x3 0x3948).setPC rootPC)
        (offP ctx (PairedVerify.choose0 cr) (u + 3) b.l b.r b.q n j)
        (43 + 58 * b.q.length + 13800 * (j + 1))
        (RootPost (parentF gd cr) 0xf90000 ((plan u).entry (2 + b.s % 2)) n j b
          ((u₁.setReg .x3 0x3948).setPC rootPC)) at offRun
      have qshort := wait.short
      have hrem_bound : fee₁ ≤ Route.remaining (u + 2) l h.l + Route.remaining (u + 2) r h.r + 32 :=
        by omega
      refine (Amt.steps (k1 := 2) (K := tryBudget u l r (f + 1) n j h - fee₁ - 2)
        step_enter le_rfl le_rfl ?_).mono
        (by unfold tryBudget; omega) (fun _ _ _ _ _ g => g)
      refine Amt.bind offRun (by unfold tryBudget; omega) ?_
      rintro t₁ y κ m₁ hκ ⟨regs, mem₁, ml, H⟩
      have link : t₁.getReg .x3 = 0x3948 := regs .x3 (by decide)
      have mem_u1 : MemEqOutside (rootRange 0xf90000) u₁ t₁ := mem₁
      have w2 : MemEqOutside searchWrites s t₁ := w1.trans (root_writes mem_u1)
      have blkB : blocks₁ + Route.amount ftsWeight (u + 3) h ≤
          (Tr.join m n₀ l r).lazyHard ftsWeight (u + 3) := by
        simpa using Route.RootResult.blocks post₁
      rcases y with (_ | ⟨p, ans⟩) | ⟨n', j'⟩
      · obtain ⟨pc₁, bill⟩ := H
        have stLost : Steps im t₁ 3 3 (t₁.setPC 0x3760) :=
          (rd.lost t₁ pc₁ link).trans (exhaust_jump hc (s := t₁.setPC 0x393c) rfl)
        refine (Amt.steps (k1 := 3) (K := 0) stLost le_rfl le_rfl (Amt.pure ?_)).mono
          (by unfold tryBudget; omega) (fun _ _ _ _ _ g => g)
        exact ⟨w2, by omega, Or.inl ⟨rfl, rfl⟩⟩
      · obtain ⟨pc₁, bill, hp, base, ubase, dest, ⟨e, yIdx, eqp, fixed, ptr⟩, ds, dec, _, digs⟩ := H
        have valid := wait.valid p hp
        have hy : yIdx < 65536 := by
          have sl := wait.left.short
          have sr := wait.right.short
          rw [eqp, prU] at valid
          split at valid <;> simp only at valid <;> omega
        obtain ⟨t₂, n₂, hn₂, stHit, pc₂, xl, xr, gr, mr⟩ :=
          hit_exit hc hcHit rd pc₁ link base ptr hy ubase fixed dest
        have mem_u1' : MemEqOutside (rootRange 0xf90000) u₁ t₂ :=
          fun a ha => (mr a).trans (mem_u1 a ha)
        have w3 : MemEqOutside searchWrites s t₂ := fun a ha => (mr a).trans (w2 a ha)
        have sp₂ : t₂.getReg .x2 = 0xf90000 :=
          (gr .x2 (by decide)).trans ((regs .x2 (by decide)).trans (env₁.args 0 (by decide)).sp)
        have desc₂ : Descriptors u t₂ := root_desc env₁.lo env₁.hi env₁.desc mem_u1'
        have kids₂ := root_children env₁.lo env₁.hi shape wait.live mem_u1'
        have cand : Candidate u t₂ b.l b.r p.1 p.2 :=
          ⟨pc₂, sp₂, desc₂, ⟨m, n₀, l, r, eq, kids₂.1, kids₂.2,
            wait.live.even.2.2.2.1, wait.live.even.2.2.2.2,
            wait.live.refs.2.2.1, wait.live.refs.2.2.2⟩,
            valid.1, valid.2, by rw [eqp]; exact xl, by rw [eqp]; exact xr⟩
        have digs₂ : WDigs t₂ ((HT0.checked cr ans).getD []) (htL 0) := by
          change HT0.checked cr ans = some ds at dec
          rw [dec, Option.getD_some]
          exact fun i hi => (mr _).trans (digs i hi)
        refine (Amt.steps (k1 := n₂ + 3) (K := 0) stHit (by omega) le_rfl (Amt.pure ?_)).mono
          (by unfold tryBudget; omega) (fun _ _ _ _ _ g => g)
        exact ⟨w3, by omega, Or.inr ⟨b.l, b.r, p.1, p.2, ans, cand, rfl, digs₂⟩⟩
      · obtain ⟨pc₁, v8, v9, v23, vq, vn, vj, n1, n2, _, j2, bill⟩ := H
        have stMore : Steps im t₁ 1 1 (t₁.setPC 0x36fc) :=
          rd.more t₁ pc₁ link
        let t₂ := t₁.setPC 0x36fc
        have regs_ch : RegsPreserved Retry.changed u₁ t₂ := by
          intro r hr
          refine (regs r (fun hr' => hr (by simp [Retry.changed, hr']))).trans ?_
          cases r <;> first | rfl | exact False.elim (hr (by decide))
        have mem_u1₂ : MemEqOutside (rootRange 0xf90000) u₁ t₂ := mem_u1
        have env₂ := Route.restart_env env₁ regs_ch v23 mem_u1₂
        have here₂ : Here t₂ 1 :=
          ⟨v8, v9, (regs .x18 (by decide)).trans wait.here.base⟩
        have live₂ := wait.restart env₁.lo env₁.hi shape mem_u1₂ vq
        have fix₂ := root_offerFix mem_u1₂ fix₁
        have rec' := ih env₂ rfl here₂ live₂ rfl fix₂ vn vj n1 (by omega) (by omega)
          (by change l.cap + r.cap < f + b.s; omega)
        refine (Amt.steps (k1 := 1) (K := tryBudget u l r f n' j' {b with q := []})
          stMore le_rfl le_rfl ?_).mono
          (by unfold tryBudget; dsimp only; omega) (fun _ _ _ _ _ g => g)
        refine rec'.mono le_rfl ?_
        rintro out z cost' m₂ _ ⟨frame', blks', exit'⟩
        refine ⟨w2.trans frame', ?_, exit'⟩
        change m₂ + Route.amount ftsWeight (u + 3) b ≤ _ at blks'
        omega
private theorem fts_shape_spec {u : Nat} (hu : 4 ≤ u) (hv : u ≤ 6) :
    ∃ m l r, ftsShape u = .join m (mTop 4) l r ∧
      l.cap = 9559 ∧ r.cap = 9559 ∧ Wk.listBudget u ≤ 52395196 := by
  interval_cases u
  · exact ⟨mMod 4 1, _, _, rfl, rfl, rfl, by decide⟩
  · exact ⟨mMod 4 1, _, _, rfl, rfl, rfl, by decide⟩
  · exact ⟨mMod 4 1, _, _, rfl, rfl, rfl, by decide⟩
end RvsSearch
theorem search_run {im : Image} (hc : CodeAt im 0x393c searchCode)
    (hcHit : CodeAt im 0x1ac4 Parts.searchHitCode) : SearchSpec im := by
  intro rd hw hr hb gd o s cr ready hcr fix hcnt hskip
  have env := ready.env
  obtain ⟨m, l, r, eq, lcap, rcap, hbud⟩ := RvsSearch.fts_shape_spec env.lo env.hi
  have shape : Guard.Describes gd.pos.uLog 0 (.join m (mTop 4) l r) := by
    rw [← eq]; exact Guard.describes_fts env.lo
  have live₀ : Route.Live gd.pos.uLog m (mTop 4) l r 1 [] s (Route.initial l r) := by
    have tree := ready.tree
    rw [eq] at tree
    exact ⟨Route.StateAt.initial tree, Z.even_init (.join m (mTop 4) l r),
      indexed_init (.join m (mTop 4) l r)⟩
  have run := RvsSearch.try_run hc hcHit rd hw hr hb eq shape hcr (l.cap + r.cap + 1)
    env ready.pc ready.here live₀ rfl fix hcnt hskip (by decide) (by decide) (by decide)
    (by simp [Route.initial])
  dsimp only at run
  unfold query fullUP
  dsimp only
  rw [eq]
  have room := Route.room_first env.lo env.hi eq
  have init_rem : Route.remaining (gd.pos.uLog + 2) l (PSt.init l) +
      Route.remaining (gd.pos.uLog + 2) r (PSt.init r) + 272 =
      Route.fillCost gd.pos.uLog l r (Route.initial l r) := rfl
  have init_amt : Route.amount ftsWeight (gd.pos.uLog + 3) (Route.initial l r) = 0 := by
    simp [Route.amount, Route.initial, Route.paid_init]
  have hK : RvsSearch.tryBudget gd.pos.uLog l r (l.cap + r.cap + 1) (mTop 4) SKIP_K
      (Route.initial l r) + 130 * ((ftsShape gd.pos.uLog).lazyHard ftsWeight (gd.pos.uLog + 3) +
        mTop 4) + SFit.sortBelow false (ftsShape gd.pos.uLog) ≤ 290000000 := by
    simp only [RvsSearch.tryBudget, Route.initial]
    rw [lcap, rcap] at *
    have : mTop 4 = 1129759 := rfl
    have : SKIP_K = 13 := rfl
    omega
  refine SimRun.conseq run (by omega) ?_
  rintro t z c ⟨k, hk, _, hcyc, frame, blks, exit⟩ _
  rw [init_amt, Nat.add_zero, ← eq] at blks
  rw [← eq]
  unfold ORACLE_QUERY_RISCV_CYCLES at hcyc
  refine ⟨by omega, frame, exit⟩
end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final
end
