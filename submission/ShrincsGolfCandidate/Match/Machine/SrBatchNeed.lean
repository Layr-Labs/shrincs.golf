import ShrincsGolfCandidate.Match.SignerSearch
import ShrincsGolfCandidate.Match.SearchUP
import ShrincsGolfCandidate.Match.Machine.SrTwins
import ShrincsGolfCandidate.Match.Machine.ImgKeygen
import ShrincsGolfCandidate.Match.Machine.SrChain
import ShrincsGolfCandidate.S2795.Machine.Base

section E1SrBatch

/-!
# Second phase of the tree search: pure part (`SrBatch.lean`)

What the loops of `m2_more`, `m2_hl`, `ms_mark`, `m2_x` and `m2_y` need to know about `moreP`, `useP` and `pairsP`.

* `MoreI`: the index pairs of a list and of the pairs that wait are different, and all were found before half-step `s`. So `MS_MARK`, which keeps the last entry with
  given indices, agrees with `findIdx?`, which takes the first.
* `useP_append`, `pairsP_cons`, `take_pairs`: the two nested loops over left and right entries, with the cap.
* `UseI`: the indices in `MS_ES` are different and in range, so every usable entry is linked once.
-/

namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769

/-- The indices of an entry. -/
def ixs (e : PEnt) : Nat × Nat := (e.li, e.ri)
/-- Half-step that finds the index pair `p`. -/
def tm (p : Nat × Nat) : Nat := max (2 * p.1) (2 * p.2 + 1)

/-! ### One half-step -/

theorem mem_newP {b : Nat} {X Y : List PEnt} {s : Nat} {p : Nat × Nat} (h : p ∈ newP b X Y s) :
    tm p = s ∧ p.1 < X.length ∧ p.2 < Y.length := by
  unfold newP at h
  split_ifs at h with hs
  · split at h
    · cases h
    · rename_i x hx
      have hx := (List.getElem?_eq_some_iff.1 hx).1
      simp only [List.mem_map, List.mem_filter, List.mem_range] at h
      obtain ⟨j, ⟨hj, -⟩, rfl⟩ := h
      refine ⟨?_, hx, ?_⟩ <;> (try unfold tm) <;> dsimp only <;> omega
  · split at h
    · cases h
    · rename_i y hy
      have hy := (List.getElem?_eq_some_iff.1 hy).1
      simp only [List.mem_map, List.mem_filter, List.mem_range] at h
      obtain ⟨j, ⟨hj, -⟩, rfl⟩ := h
      refine ⟨?_, ?_, hy⟩ <;> (try unfold tm) <;> dsimp only <;> omega

theorem nodup_newP (b : Nat) (X Y : List PEnt) (s : Nat) : (newP b X Y s).Nodup := by
  unfold newP
  split_ifs <;> split <;> first
    | exact List.nodup_nil
    | exact (List.nodup_range.filter _).map fun a b h => by simpa using h

/-- A half-step past the end of its list finds nothing [`m2_side`]. -/
theorem newP_past {b : Nat} {X Y : List PEnt} {s : Nat} (h : (if s % 2 = 0 then X.length else Y.length) ≤ s / 2) : newP b X Y s = [] := by
  unfold newP
  split_ifs at h ⊢
  all_goals rw [List.getElem?_eq_none h]

/-! ### The complete list -/

/-- Entries `es` and waiting pairs `q` after `s` half-steps over lists of `nx` and `ny` entries. -/
structure MoreI (n nx ny : Nat) (es : List PEnt) (s : Nat) (q : List (Nat × Nat)) : Prop where
  len : es.length ≤ n
  nodup : (es.map ixs ++ q).Nodup
  rng : ∀ p ∈ es.map ixs ++ q, tm p < s ∧ p.1 < nx ∧ p.2 < ny

theorem MoreI.init (n nx ny : Nat) : MoreI n nx ny [] 0 [] := ⟨Nat.zero_le _, List.nodup_nil, by simp⟩
/-- The waiting pair `p` becomes an entry. -/
theorem MoreI.ask {n nx ny : Nat} {es : List PEnt} {s : Nat} {p : Nat × Nat} {q : List (Nat × Nat)} (h : MoreI n nx ny es s (p :: q)) (hn : es.length < n) {e : PEnt}
    (he : ixs e = p) : MoreI n nx ny (es ++ [e]) s q := by
  have e1 : (es ++ [e]).map ixs ++ q = es.map ixs ++ p :: q := by simp [he]
  exact ⟨by simpa using hn, e1 ▸ h.nodup, e1 ▸ h.rng⟩
/-- One more half-step. -/
theorem MoreI.read {n : Nat} {b : Nat} {X Y es : List PEnt} {s : Nat} (h : MoreI n X.length Y.length es s []) : MoreI n X.length Y.length es (s + 1) (newP b X Y s) := by
  have h2 := h.nodup; have h3 := h.rng
  rw [List.append_nil] at h2 h3
  refine ⟨h.len, List.nodup_append'.2 ⟨h2, nodup_newP _ _ _ _, fun p hp hq => ?_⟩, fun p hp => ?_⟩
  · have := (h3 p hp).1; have := (mem_newP hq).1; omega
  · rcases List.mem_append.1 hp with hp | hp
    · have := h3 p hp; exact ⟨by omega, this.2⟩
    · have := mem_newP hp; exact ⟨by omega, this.2⟩
/-- Children only grow. -/
theorem MoreI.mono {n nx ny nx' ny' : Nat} {es : List PEnt} {s : Nat} {q : List (Nat × Nat)} (h : MoreI n nx ny es s q) (hx : nx ≤ nx') (hy : ny ≤ ny') :
    MoreI n nx' ny' es s q := ⟨h.len, h.nodup, fun p hp => by have := h.rng p hp; omega⟩

/-- Steps that `m2_more` still makes, at most: the fuel of `moreP`. -/
def left (n nx ny : Nat) (es : List PEnt) (s : Nat) : Nat := (n - es.length) + (nx + ny - s)

/-! ### Known pairs: `MS_HL`, `MS_HN`, `MS_MARK` -/

/-- Entries with left index `x`, in list order: the chain that starts at `MS_HL[x]`. -/
def withL (F : List PEnt) (x : Nat) : List Nat := (List.range F.length).filter fun j => (F.getD j default).li == x
/-- What `MS_MARK` holds for right index `y` while left entry `x` is in work. -/
def mark (F : List PEnt) (x y : Nat) : Nat := match F.findIdx? fun e => e.li == x && e.ri == y with | some j => j + 1 | none => 0

theorem mem_withL {F : List PEnt} {x j : Nat} : j ∈ withL F x ↔ j < F.length ∧ (F.getD j default).li = x := by simp [withL]

theorem mark_of_mem {F : List PEnt} (hF : (F.map ixs).Nodup) {j : Nat} (hj : j < F.length) : mark F (F.getD j default).li (F.getD j default).ri = j + 1 := by
  have e : F.findIdx? (fun e => e.li == (F.getD j default).li && e.ri == (F.getD j default).ri) = some j := by
    rw [List.findIdx?_eq_some_iff_getElem]
    refine ⟨hj, by rw [List.getD_eq_getElem _ _ hj]; simp, fun i hi hh => ?_⟩
    rw [List.getD_eq_getElem _ _ hj] at hh
    simp only [Bool.and_eq_true, beq_iff_eq] at hh
    have : (F.map ixs)[i]'(by simp; omega) = (F.map ixs)[j]'(by simpa using hj) := by simp [ixs, hh.1, hh.2]
    have := (hF.getElem_inj_iff).1 this
    omega
  rw [mark, e]
theorem mark_zero {F : List PEnt} {x y : Nat} (h : ∀ j ∈ withL F x, (F.getD j default).ri ≠ y) : mark F x y = 0 := by
  have e : F.findIdx? (fun e => e.li == x && e.ri == y) = none := by
    rw [List.findIdx?_eq_none_iff]
    intro e he
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    by_contra hh
    simp only [Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at hh
    exact h j (mem_withL.2 ⟨hj, by rw [List.getD_eq_getElem _ _ hj]; exact hh.1⟩) (by rw [List.getD_eq_getElem _ _ hj]; exact hh.2)
  rw [mark, e]

/-- **The loop of `ms_mark`**: writing `j + 1` at the right index of every entry with left index `x` gives `mark F x`. -/
theorem mark_loop {F : List PEnt} (hF : (F.map ixs).Nodup) (x y : Nat) :
    (withL F x).foldl (fun (m : Nat → Nat) j => Function.update m (F.getD j default).ri (j + 1)) (fun _ => 0) y = mark F x y := by
  have key : ∀ (l : List Nat) (m : Nat → Nat), (∀ j ∈ l, j ∈ withL F x) → l.foldl (fun (m : Nat → Nat) j => Function.update m (F.getD j default).ri (j + 1)) m y =
      if ∃ j ∈ l, (F.getD j default).ri = y then mark F x y else m y := by
    intro l
    induction l with
    | nil => intro m _; simp
    | cons j l ih =>
      intro m hl
      rw [List.foldl_cons, ih _ fun i hi => hl i (List.mem_cons_of_mem _ hi)]
      by_cases h1 : ∃ i ∈ l, (F.getD i default).ri = y
      · obtain ⟨i, hi, e⟩ := h1
        rw [if_pos ⟨i, hi, e⟩, if_pos ⟨i, List.mem_cons_of_mem _ hi, e⟩]
      · rw [if_neg h1]
        by_cases h2 : (F.getD j default).ri = y
        · obtain ⟨j1, j2⟩ := mem_withL.1 (hl j List.mem_cons_self)
          have := mark_of_mem hF j1
          rw [j2, h2] at this
          rw [if_pos ⟨j, List.mem_cons_self, h2⟩, this, ← h2, Function.update_self]
        · rw [if_neg (by rintro ⟨i, hi, e⟩; rcases List.mem_cons.1 hi with rfl | hi; exacts [h2 e, h1 ⟨i, hi, e⟩]), Function.update_of_ne (Ne.symm h2)]
  rw [key _ _ fun _ h => h]
  split_ifs with h
  · rfl
  · exact (mark_zero fun j hj e => h ⟨j, hj, e⟩).symm

/-! ### The two loops over usable entries -/

theorem useP_append (c : Ctx) (k i : Nat) (l r : PSt) (F : List PEnt) : ∀ (ps qs : List (Nat × Nat)) (es : List PEnt) (out : List Nat),
    useP c k i l r F (ps ++ qs) es out = useP c k i l r F ps es out >>= fun x => useP c k i l r F qs x.1 x.2
  | [], qs, es, out => by rw [List.nil_append]; simp only [useP, pure_bind]
  | p :: ps, qs, es, out => by
    rw [List.cons_append, useP, useP]
    cases F.findIdx? fun e => e.li == p.1 && e.ri == p.2 with
    | some j => exact useP_append c k i l r F ps qs _ _
    | none =>
      dsimp only
      rw [bind_assoc]
      congr 1; funext e
      exact useP_append c k i l r F ps qs _ _

/-- One pair, by the mark [`m2_y`]. -/
theorem useP_cons (c : Ctx) (k i : Nat) (l r : PSt) (F : List PEnt) (x y : Nat) (ps : List (Nat × Nat)) (es : List PEnt) (out : List Nat) :
    useP c k i l r F ((x, y) :: ps) es out = if mark F x y = 0 then askP c k i l r (x, y) >>= fun e => useP c k i l r F ps (es ++ [e]) (out ++ [es.length])
      else useP c k i l r F ps es (out ++ [mark F x y - 1]) := by
  rw [useP, mark]
  cases F.findIdx? fun e => e.li == x && e.ri == y <;> simp

/-- Partners of the left entry `x`. -/
def parts (b : Nat) (l r : PSt) (R : List Nat) (x : Nat) : List Nat := R.filter fun y => agree b (l.at' x) (r.at' y)
theorem pairsP_cons (b : Nat) (l r : PSt) (x : Nat) (L R : List Nat) : pairsP b l r (x :: L) R = (parts b l r R x).map (fun y => (x, y)) ++ pairsP b l r L R := rfl

/-- Pairs still to do at left entry `x` with partners `ys` left, when `m` places are left. -/
theorem take_pairs (b : Nat) (l r : PSt) (x : Nat) (ys L R : List Nat) (m : Nat) : (ys.map (fun y => (x, y)) ++ pairsP b l r L R).take m =
    (ys.take m).map (fun y => (x, y)) ++ (pairsP b l r L R).take (m - ys.length) := by
  rw [List.take_append, List.map_take, List.length_map]

theorem nodup_pairsP {b : Nat} {l r : PSt} {L R : List Nat} (hL : L.Nodup) (hR : R.Nodup) : (pairsP b l r L R).Nodup := by
  unfold pairsP
  refine List.nodup_flatMap.2 ⟨fun x _ => (hR.filter _).map fun a b h => by simpa using h, hL.imp fun {x x'} hne => ?_⟩
  intro p hp hq
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 hp
  obtain ⟨_, _, e⟩ := List.mem_map.1 hq
  exact hne (congrArg Prod.fst e).symm
theorem mem_pairsP {b : Nat} {l r : PSt} {L R : List Nat} {p : Nat × Nat} (h : p ∈ pairsP b l r L R) : p.1 ∈ L ∧ p.2 ∈ R := by
  obtain ⟨x, hx, h⟩ := List.mem_flatMap.1 h
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
  exact ⟨hx, (List.mem_filter.1 hy).1⟩

/-! ### The used entries -/

/-- `es` extends the complete list `F` by used pairs only; every index in `out` names the entry of one used pair, in order. -/
structure UseI (F : List PEnt) (done : List (Nat × Nat)) (es : List PEnt) (out : List Nat) : Prop where
  pre : F <+: es
  ndp : (es.map ixs).Nodup
  out : out.map (fun j => (es[j]?).map ixs) = done.map some
  new : ∀ e ∈ es.drop F.length, Sr.ixs e ∈ done

theorem UseI.init {F : List PEnt} (h : (F.map ixs).Nodup) : UseI F [] F [] := ⟨List.prefix_rfl, h, rfl, by simp⟩
theorem UseI.lt {F es : List PEnt} {done : List (Nat × Nat)} {out : List Nat} (h : UseI F done es out) {j : Nat} (hj : j ∈ out) : j < es.length := by
  have : (es[j]?).map Sr.ixs ∈ done.map some := h.out ▸ List.mem_map_of_mem hj
  obtain ⟨p, -, e⟩ := List.mem_map.1 this
  obtain ⟨x, hx, -⟩ := Option.map_eq_some_iff.1 e.symm
  exact (List.getElem?_eq_some_iff.1 hx).1
theorem UseI.len {F es : List PEnt} {done : List (Nat × Nat)} {out : List Nat} (h : UseI F done es out) : out.length = done.length := by
  simpa using congrArg List.length h.out
/-- **Every used entry is linked once.** -/
theorem UseI.nodup {F es : List PEnt} {done : List (Nat × Nat)} {out : List Nat} (h : UseI F done es out) (hd : done.Nodup) : out.Nodup := by
  refine List.Nodup.of_map (fun j => (es[j]?).map Sr.ixs) ?_
  rw [h.out]; exact hd.map (Option.some_injective _)
/-- A list has at most `F.length + done.length` entries. -/
theorem UseI.size {F es : List PEnt} {done : List (Nat × Nat)} {out : List Nat} (h : UseI F done es out) : es.length ≤ F.length + done.length := by
  have h1 : ((es.drop F.length).map Sr.ixs).Nodup := by rw [List.map_drop]; exact h.ndp.sublist (List.drop_sublist _ _)
  have h2 := (h1.subperm fun p hp => by obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp; exact h.new e he).length_le
  simp only [List.length_map, List.length_drop] at h2
  omega

theorem UseI.known {F es : List PEnt} {done : List (Nat × Nat)} {out : List Nat} (h : UseI F done es out) {x y : Nat} (hm : mark F x y ≠ 0) :
    UseI F (done ++ [(x, y)]) es (out ++ [mark F x y - 1]) := by
  refine ⟨h.pre, h.ndp, ?_, fun e he => List.mem_append_left _ (h.new e he)⟩
  rw [List.map_append, List.map_append, h.out]
  congr 1
  unfold mark at hm ⊢
  split at hm
  · rename_i j hj
    obtain ⟨hl, hh, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hj
    simp only [Bool.and_eq_true, beq_iff_eq] at hh
    simp only [Nat.add_sub_cancel, List.map_cons, List.map_nil, List.cons.injEq, and_true]
    rw [(List.prefix_iff_getElem?.1 h.pre) j hl]
    simp [Sr.ixs, hh.1, hh.2]
  · exact absurd rfl hm
theorem UseI.ask {F es : List PEnt} {done : List (Nat × Nat)} {out : List Nat} (h : UseI F done es out) {x y : Nat} (hm : mark F x y = 0) (hd : (x, y) ∉ done) {e : PEnt}
    (he : Sr.ixs e = (x, y)) : UseI F (done ++ [(x, y)]) (es ++ [e]) (out ++ [es.length]) := by
  have hF : (x, y) ∉ F.map Sr.ixs := fun hh => by
    obtain ⟨f, hf, e1⟩ := List.mem_map.1 hh
    have : F.findIdx? (fun e => e.li == x && e.ri == y) = none := by
      unfold mark at hm; split at hm
      · omega
      · assumption
    have := List.findIdx?_eq_none_iff.1 this f hf
    simp only [Sr.ixs, Prod.mk.injEq] at e1
    simp [e1.1, e1.2] at this
  refine ⟨h.pre.trans (List.prefix_append _ _), ?_, ?_, fun f hf => ?_⟩
  · rw [List.map_append, List.nodup_append']
    refine ⟨h.ndp, by simp, fun p hp hq => ?_⟩
    simp only [List.map_cons, List.map_nil, List.mem_singleton, he] at hq
    subst hq
    obtain ⟨f, hf, e1⟩ := List.mem_map.1 hp
    rw [← List.take_append_drop F.length es, List.prefix_iff_eq_take.1 h.pre |>.symm] at hf
    rcases List.mem_append.1 hf with hf | hf
    · exact hF (e1 ▸ List.mem_map_of_mem hf)
    · exact hd (e1 ▸ h.new f hf)
  · rw [List.map_append, List.map_append]
    congr 1
    · rw [← h.out]
      refine List.map_congr_left fun j hj => ?_
      rw [List.getElem?_append_left (h.lt hj)]
    · simp [he]
  · rw [List.drop_append_of_le_length h.pre.length_le] at hf
    rcases List.mem_append.1 hf with hf | hf
    · exact List.mem_append_left _ (h.new f hf)
    · rw [List.mem_singleton.1 hf, he]; simp

end ShrincsGolfCandidate.S2769.Machine.Sr

end E1SrBatch

section E1SrBatchBlk

/-! # Tree search, second phase: blocks of the loops without a call

Indices count from `ms_search` (`bs`) or from `ms_mark` (`bm`). -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base

set_option maxRecDepth 8000

abbrev bs (i n : Nat) : List (BitVec 32) := (CODE_ms_search.drop i).take n
/-- Batch starts after word 101. Leave that earlier dispatch word arbitrary
so all batch slices and call offsets reduce in both images. -/
abbrev batchCode (patch : BitVec 32) := CODE_ms_search.set 101 patch

structure BatchAt (image : Image) (b : Word) (patch : BitVec 32) (dead : Prop := True) : Prop extends SrCold image b dead where
  search : CodeAt1 image b (batchCode patch)

theorem SrAt.batch {image : Image} {b : Word} (h : SrAt image b) : BatchAt image b 0x000fb823#32 :=
  ⟨h.toSrShared.toSrCold, CodeAt.toCodeAt1 h.search⟩

theorem SrColdSign.batch {image : Image} {b : Word} {dead : Prop} (h : SrColdSign image b dead) : BatchAt image b 0x3e40306f#32 dead :=
  ⟨h.toSrCold, h.search⟩

theorem SrAtSign.batch {image : Image} {b : Word} (h : SrAtSign image b) : BatchAt image b 0x3e40306f#32 :=
  h.toSrColdSign.batch

theorem batchSub {image : Image} {b : Word} {patch : BitVec 32}
    (hc : CodeAt1 image b (batchCode patch)) (i n : Nat) (hl : i + n ≤ CODE_ms_search.length)
    (hi : 1 ≤ i := by decide)
    (he : ((batchCode patch).drop i).take n = bs i n := by rfl) :
    CodeAt image (ad b i) (bs i n) := by
  rw [← he]
  exact hc.sub i n hi (by simpa only [batchCode, List.length_set] using hl)

abbrev bm (i n : Nat) : List (BitVec 32) := (CODE_ms_mark.drop i).take n

shrincs_block ms2F := symRun {} (bs 132 4) 0x1000#64 9
shrincs_block ms2Z := symRun {} (bs 175 3) 0x1000#64 9
shrincs_block ms2T := symRun {} (bs 284 3) 0x1000#64 9
shrincs_block ms2H := symRun {} (bs 188 1) 0x1000#64 9
shrincs_block ms2H1 := symRun {} (bs 189 11) 0x1000#64 11
shrincs_block ms2M := symRun {} (bm 9 1) 0x1000#64 9
shrincs_block ms2M1 := symRun { noAlias := true } (bm 10 17) 0x1000#64 17

variable {image : Image} {b : Word} {patch : BitVec 32}

/-- `m2_fill`. -/
theorem lF {M : MemPred} (hlo : LoM M) (hc : CodeAt1 image b (batchCode patch)) (s : MachineState) (hpc : s.pc = ad b 132) (h : OkM M (s.getReg .x5)) :
    ∃ t, StpM M image b 4 (if (s.getReg .x26 + 1#64).toNat < (s.getReg .x25).toNat then 132 else 136) [.x5, .x26] s t ∧
      t.getReg .x5 = s.getReg .x5 + 8#64 ∧
      t.getReg .x26 = s.getReg .x26 + 1#64 ∧
      ∀ a, t.getMem a = if a = s.getReg .x5 then s.getReg .x26 else s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc_sr hlo ms2F rfl (batchSub hc 132 4 (by decide)) s hpc (by simp only [Result.obligsM, ms2F.res, Oblig.allM, Oblig.holdsM, Addr.eval, E.eval, BitVec.add_zero]; exact h), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), fun a => by simp only [SymState.toState_getMem, ms2F.res, memEval, Addr.eval, E.eval, BitVec.add_zero]⟩
  rw [SymState.toState_pc]; dsimp only [ms2F.res, E.eval]; exact pcT (by sr_c) rfl rfl

/-- `m2_zhl`. -/
theorem lZ {M : MemPred} (hlo : LoM M) (hc : CodeAt1 image b (batchCode patch)) (s : MachineState) (hpc : s.pc = ad b 175) (h : OkM M (s.getReg .x6)) :
    ∃ t, StpM M image b 3 (if (s.getReg .x6 + 8#64).toNat < (s.getReg .x5).toNat then 175 else 178) [.x6] s t ∧
      t.getReg .x6 = s.getReg .x6 + 8#64 ∧
      ∀ a, t.getMem a = if a = s.getReg .x6 then 0#64 else s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc_sr hlo ms2Z rfl (batchSub hc 175 3 (by decide)) s hpc (by simp only [Result.obligsM, ms2Z.res, Oblig.allM, Oblig.holdsM, Addr.eval, E.eval, BitVec.add_zero]; exact h), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), fun a => by simp only [SymState.toState_getMem, ms2Z.res, memEval, Addr.eval, E.eval, BitVec.add_zero]⟩
  rw [SymState.toState_pc]; dsimp only [ms2Z.res, E.eval]; exact pcT (by sr_c) rfl rfl

/-- `m2_zt`. -/
theorem lT {M : MemPred} (hlo : LoM M) (hc : CodeAt1 image b (batchCode patch)) (s : MachineState) (hpc : s.pc = ad b 284) (h : OkM M (s.getReg .x5)) :
    ∃ t, StpM M image b 3 (if (s.getReg .x6).toNat < (s.getReg .x5 + 8#64).toNat then 287 else 284) [.x5] s t ∧
      t.getReg .x5 = s.getReg .x5 + 8#64 ∧
      ∀ a, t.getMem a = if a = s.getReg .x5 then 0#64 else s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc_sr hlo ms2T rfl (batchSub hc 284 3 (by decide)) s hpc (by simp only [Result.obligsM, ms2T.res, Oblig.allM, Oblig.holdsM, Addr.eval, E.eval, BitVec.add_zero]; exact h), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), fun a => by simp only [SymState.toState_getMem, ms2T.res, memEval, Addr.eval, E.eval, BitVec.add_zero]⟩
  rw [SymState.toState_pc]; dsimp only [ms2T.res, E.eval]; exact pcF (by sr_c) rfl rfl

/-- `m2_hl`: end test. -/
theorem lH {M : MemPred} (hlo : LoM M) (hc : CodeAt1 image b (batchCode patch)) (s : MachineState) (hpc : s.pc = ad b 188) :
    ∃ t, StpM M image b 1 (if s.getReg .x5 = 0#64 then 200 else 189) [] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc_sr hlo ms2H rfl (batchSub hc 188 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [ms2H.res, E.eval]; exact pcT (by sr_c) rfl rfl

/-- Address in `MS_HL` of the left index in a last word. -/
abbrev hlA (w : Word) : Word := (w <<< 48) >>> 45

/-- Last word of the entry before number `x`, as `mm_loop` finds it. -/
abbrev mwA (a3 x : Word) : Word := a3 + ((x + 18446744073709551615#64) <<< 1 + x + 18446744073709551615#64) <<< 3 + 16#64
/-- Offset in `MS_MARK` of the right index in a last word. -/
abbrev riA (w : Word) : Word := ((w <<< 32) >>> 48) <<< 3

theorem evA (x y : Word) : BinOp.add.eval x y = x + y := rfl
theorem evN (x y : Word) : BinOp.and.eval x y = x &&& y := rfl
theorem evL (x : Word) (k : Nat) (hk : k < 64) : BinOp.sll.eval x (BitVec.ofNat 64 k) = x <<< k := by
  show x <<< (_ % 64) = _; rw [bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt hk]
theorem evR (x : Word) (k : Nat) (hk : k < 64) : BinOp.srl.eval x (BitVec.ofNat 64 k) = x >>> k := by
  show x >>> (_ % 64) = _; rw [bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt hk]
macro "sr_ev" b:ident : tactic => `(tactic| simp only [Result.obligs, Result.obligsM, SymState.toState_getMem, $b:ident, Oblig.all, Oblig.holds, Oblig.allM, Oblig.holdsM, memEval, Addr.eval, E.eval, evA, evN,
  evL _ 48 (by decide), evL _ 32 (by decide), evL _ 3 (by decide), evL _ 1 (by decide), evR _ 45 (by decide), evR _ 48 (by decide), hlA, riA, mwA, BitVec.add_zero])

/-- `m2_hl`: one entry. The word before `x6` is the last word of the entry. -/
theorem lH1 {M : MemPred} (hlo : LoM M) (hc : CodeAt1 image b (batchCode patch)) (s : MachineState) (hpc : s.pc = ad b 189) {w e : Word} (hw : s.getMem (s.getReg .x6 + 18446744073709551608#64) = w)
    (he : s.getReg .x31 + hlA w = e) (h1 : OkM M (s.getReg .x6 + 18446744073709551608#64)) (h2 : OkM M e) (h3 : OkM M (s.getReg .x30 + 18446744073709551608#64)) :
    ∃ t, StpM M image b 11 188 [.x5, .x6, .x7, .x28, .x29, .x30] s t ∧
      t.getReg .x5 = s.getReg .x5 + 18446744073709551615#64 ∧
      t.getReg .x6 = s.getReg .x6 + 18446744073709551592#64 ∧
      t.getReg .x30 = s.getReg .x30 + 18446744073709551608#64 ∧
      ∀ a, t.getMem a = if a = e then s.getReg .x5 else if a = s.getReg .x30 + 18446744073709551608#64 then s.getMem e else s.getMem a := by
  subst hw; subst he
  refine ⟨_, ⟨symRun_msteps_reloc_sr hlo ms2H1 rfl (batchSub hc 189 11 (by decide)) s hpc (by
      sr_ev ms2H1.res; exact ⟨h3, h2, h1⟩), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), (rfl), fun a => by sr_ev ms2H1.res⟩
  rw [SymState.toState_pc]; dsimp only [ms2H1.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

/-- `mm_loop`: end test. -/
theorem lM {M : MemPred} (hlo : LoM M) (hc : CodeAt image b CODE_ms_mark) (s : MachineState) (hpc : s.pc = ad b 9) :
    ∃ t, StpM M image b 1 (if s.getReg .x5 = 0#64 then 27 else 10) [] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc_sr hlo ms2M rfl (CodeAt.sub hc 9 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩, SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [ms2M.res, E.eval]; exact pcT (by sr_c) rfl rfl

/-- `mm_loop`: one entry. -/
theorem lM1 {M : MemPred} (hlo : LoM M) (hc : CodeAt image b CODE_ms_mark) (s : MachineState) (hpc : s.pc = ad b 10) {wa w e n : Word} (ha : mwA (s.getReg .x13) (s.getReg .x5) = wa) (hw : s.getMem wa = w)
    (he : s.getReg .x31 + riA w = e) (hn : (s.getReg .x5 + 18446744073709551615#64) <<< 3 + 0x172000#64 = n) (h1 : OkM M wa) (h2 : OkM M e) (h3 : OkM M n) (hne : n ≠ e) :
    ∃ t, StpM M image b 17 9 [.x5, .x6, .x7, .x28, .x29] s t ∧
      t.getReg .x5 = s.getMem n ∧
      ∀ a, t.getMem a = if a = e then s.getReg .x5 &&& s.getReg .x14 else s.getMem a := by
  subst hw; subst he; subst hn; subst ha
  refine ⟨_, ⟨symRun_msteps_reloc_sr hlo ms2M1 rfl (CodeAt.sub hc 10 17 (by decide)) s hpc (by
      sr_ev ms2M1.res; exact ⟨hne, h3, h2, h1⟩), ?_, SymState.regsPreserved rfl s _⟩,
    by
      refine (SymState.toState_getReg _ s _ .x5).trans ?_
      refine Eq.trans (b := E.eval s (E.ld (E.bin .add (E.bin .sll (E.bin .add (E.reg .x5) (E.c 18446744073709551615#64)) (E.c 3#64)) (E.c 0x172000#64)))) rfl ?_
      sr_ev ms2M1.res, fun a => by sr_ev ms2M1.res⟩
  rw [SymState.toState_pc]; dsimp only [ms2M1.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

end ShrincsGolfCandidate.S2769.Machine.Sr

end E1SrBatchBlk

section E1SrBatchLoop

/-! # Tree search, second phase: the loops without a call

`m2_fill`, `m2_zhl`, `m2_zt`, `m2_hl` (known pairs by left index) and `mm_loop` (known pairs of one left entry). -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

variable {image : Image} {b : Word} {patch : BitVec 32}

/-- `n` words at `a` hold `f 0`, `f 1`, .. -/
def Wds (s : MachineState) (a n : Nat) (f : Nat → Nat) : Prop := ∀ i < n, s.getMem (BitVec.ofNat 64 (a + 8 * i)) = BitVec.ofNat 64 (f i)

theorem Wds.out {s t : MachineState} {a n x y : Nat} {f : Nat → Nat} (h : Wds s a n f) (hm : MemEqOutside [(x, y)] s t) (hb : a + 8 * n ≤ MEMORY_BYTES) (hd : a + 8 * n ≤ x ∨ y ≤ a) :
    Wds t a n f := fun i hi => by
  rw [hm _ (fun r hr => by rw [List.mem_singleton.mp hr, tn (by omega)]; dsimp only; omega)]; exact h i hi

/-- One written word. -/
theorem out1 {s t : MachineState} {r : Nat} {w : Word} (hm : ∀ a, t.getMem a = if a = BitVec.ofNat 64 r then w else s.getMem a) (hr : r + 8 ≤ MEMORY_BYTES) {x y : Nat} (hx : x ≤ r)
    (hy : r + 8 ≤ y) : MemEqOutside [(x, y)] s t := fun a ha => by
  rw [hm, if_neg]
  rintro rfl
  have := ha (x, y) (by simp)
  rw [tn (by omega)] at this; dsimp only at this; omega

/-! ### Clearing and filling -/

/-- **`m2_zhl`** clears `m + 1` words: the loop tests at its end. -/
theorem zhlS {M : MemPred} (hlo : LoM M) (hc : CodeAt1 image b (batchCode patch)) : ∀ (m : Nat) {s : MachineState} {a e : Nat}, s.pc = ad b 175 → s.getReg .x6 = BitVec.ofNat 64 a → s.getReg .x5 = BitVec.ofNat 64 e →
    (m = 0 ∧ e ≤ a + 8 ∨ e = a + 8 * (m + 1)) → a % 8 = 0 → a + 8 * (m + 1) ≤ srTabHi →
    ∃ t, StpM M image b (3 * (m + 1)) 178 [.x6] s t ∧ Wds t a (m + 1) (fun _ => 0) ∧ MemEqOutside [(a, a + 8 * (m + 1))] s t := by
  intro m
  have hMem : MEMORY_BYTES = 2 ^ 24 := rfl
  induction m with
  | zero =>
    intro s a e hpc r6 r5 he h8 hb
    obtain ⟨t, h, e6, m1⟩ := lZ hlo hc s hpc (by rw [r6]; exact okM_lo hlo h8 (by omega))
    rw [r6, r5, ad8, tn (by omega), tn (by omega), if_neg (by omega)] at h
    rw [r6] at m1
    refine ⟨t, h, fun i hi => ?_, out1 m1 (by omega) le_rfl (by omega)⟩
    obtain rfl : i = 0 := by omega
    rw [m1]; exact if_pos rfl
  | succ m ih =>
    intro s a e hpc r6 r5 he h8 hb
    obtain ⟨t, h, e6, m1⟩ := lZ hlo hc s hpc (by rw [r6]; exact okM_lo hlo h8 (by omega))
    rw [r6, r5, ad8, tn (by omega), tn (by omega), if_pos (by omega)] at h
    rw [r6] at m1 e6
    rw [ad8] at e6
    obtain ⟨u, h', w', o'⟩ := ih (a := a + 8) (e := e) h.pc e6 (by rw [h.keep .x5, r5]) (by omega) (by omega) (by omega)
    refine ⟨u, by have := h.trans h' [.x6]; rwa [show 3 + 3 * (m + 1) = 3 * (m + 1 + 1) by ring] at this, fun i hi => ?_,
      (out1 m1 (by omega) le_rfl (by omega)).trans (outMono o' (by omega) (by omega))⟩
    cases i with
    | zero => rw [o' _ (fun r hr => by rw [List.mem_singleton.mp hr, tn (by omega)]; dsimp only; omega), m1]; exact if_pos rfl
    | succ i => rw [show a + 8 * (i + 1) = a + 8 + 8 * i by ring]; exact w' i (by omega)

/-- **`m2_zt`** clears `m + 1` buckets; `x6` is the last. -/
theorem ztS {M : MemPred} (hlo : LoM M) (hc : CodeAt1 image b (batchCode patch)) : ∀ (m : Nat) {s : MachineState} {a : Nat}, s.pc = ad b 284 → s.getReg .x5 = BitVec.ofNat 64 a → s.getReg .x6 = BitVec.ofNat 64 (a + 8 * m) →
    a % 8 = 0 → a + 8 * (m + 1) ≤ srTabHi →
    ∃ t, StpM M image b (3 * (m + 1)) 287 [.x5] s t ∧ Wds t a (m + 1) (fun _ => 0) ∧ MemEqOutside [(a, a + 8 * (m + 1))] s t := by
  intro m
  have hMem : MEMORY_BYTES = 2 ^ 24 := rfl
  induction m with
  | zero =>
    intro s a hpc r5 r6 h8 hb
    obtain ⟨t, h, e5, m1⟩ := lT hlo hc s hpc (by rw [r5]; exact okM_lo hlo h8 (by omega))
    rw [r6, r5, ad8, tn (by omega), tn (by omega), if_pos (by omega)] at h
    rw [r5] at m1
    refine ⟨t, h, fun i hi => ?_, out1 m1 (by omega) le_rfl (by omega)⟩
    obtain rfl : i = 0 := by omega
    rw [m1]; exact if_pos rfl
  | succ m ih =>
    intro s a hpc r5 r6 h8 hb
    obtain ⟨t, h, e5, m1⟩ := lT hlo hc s hpc (by rw [r5]; exact okM_lo hlo h8 (by omega))
    rw [r6, r5, ad8, tn (by omega), tn (by omega), if_neg (by omega)] at h
    rw [r5] at m1 e5
    rw [ad8] at e5
    obtain ⟨u, h', w', o'⟩ := ih (a := a + 8) h.pc e5 (by rw [h.keep .x6, r6]; congr 1; ring) (by omega) (by omega)
    refine ⟨u, by have := h.trans h' [.x5]; rwa [show 3 + 3 * (m + 1) = 3 * (m + 1 + 1) by ring] at this, fun i hi => ?_,
      (out1 m1 (by omega) le_rfl (by omega)).trans (outMono o' (by omega) (by omega))⟩
    cases i with
    | zero => rw [o' _ (fun r hr => by rw [List.mem_singleton.mp hr, tn (by omega)]; dsimp only; omega), m1]; exact if_pos rfl
    | succ i => rw [show a + 8 * (i + 1) = a + 8 + 8 * i by ring]; exact w' i (by omega)

/-- **`m2_fill`**: a nonce node uses all its entries. -/
theorem fillES {M : MemPred} (hlo : LoM M) (hc : CodeAt1 image b (batchCode patch)) : ∀ (m : Nat) {s : MachineState} {a i n : Nat}, s.pc = ad b 132 → s.getReg .x5 = BitVec.ofNat 64 a → s.getReg .x26 = BitVec.ofNat 64 i →
    s.getReg .x25 = BitVec.ofNat 64 n → n = i + m + 1 → a % 8 = 0 → a + 8 * (m + 1) ≤ srTabHi → n < 2 ^ 16 →
    ∃ t, StpM M image b (4 * (m + 1)) 136 [.x5, .x26] s t ∧ t.getReg .x26 = BitVec.ofNat 64 n ∧ Wds t a (m + 1) (fun j => i + j) ∧ MemEqOutside [(a, a + 8 * (m + 1))] s t := by
  intro m
  have hMem : MEMORY_BYTES = 2 ^ 24 := rfl
  induction m with
  | zero =>
    intro s a i n hpc r5 r26 r25 hn h8 hb h16
    obtain ⟨t, h, e5, e26, m1⟩ := lF hlo hc s hpc (by rw [r5]; exact okM_lo hlo h8 (by omega))
    rw [r26, r25, ad8, tn (by omega), tn (by omega), if_neg (by omega)] at h
    rw [r5, r26] at m1
    refine ⟨t, h, by rw [e26, r26, ad8, hn], fun j hj => ?_, out1 m1 (by omega) le_rfl (by omega)⟩
    obtain rfl : j = 0 := by omega
    rw [m1]; exact if_pos rfl
  | succ m ih =>
    intro s a i n hpc r5 r26 r25 hn h8 hb h16
    obtain ⟨t, h, e5, e26, m1⟩ := lF hlo hc s hpc (by rw [r5]; exact okM_lo hlo h8 (by omega))
    rw [r26, r25, ad8, tn (by omega), tn (by omega), if_pos (by omega)] at h
    rw [r5, r26] at m1
    rw [r5, ad8] at e5
    rw [r26, ad8] at e26
    obtain ⟨u, h', g26, w', o'⟩ := ih (a := a + 8) (i := i + 1) h.pc e5 e26 (by rw [h.keep .x25, r25]) (by omega) (by omega) (by omega) h16
    refine ⟨u, by have := h.trans h' [.x5, .x26]; rwa [show 4 + 4 * (m + 1) = 4 * (m + 1 + 1) by ring] at this, g26, fun j hj => ?_,
      (out1 m1 (by omega) le_rfl (by omega)).trans (outMono o' (by omega) (by omega))⟩
    cases j with
    | zero => rw [o' _ (fun r hr => by rw [List.mem_singleton.mp hr, tn (by omega)]; dsimp only; omega), m1]; exact if_pos rfl
    | succ j => rw [show a + 8 * (j + 1) = a + 8 + 8 * j by ring, w' j (by omega)]; dsimp only; congr 1; ring

/-! ### Known pairs -/

abbrev aHL : Nat := 0x118000
abbrev aMK : Nat := 0x124000
abbrev aES : Nat := 0x130000
abbrev aHN : Nat := 0x172000

/-- The list `l` of entry numbers, from the head `h` on, through the links in `MS_HN`. -/
def Lk (s : MachineState) : Nat → List Nat → Prop
  | h, [] => h = 0
  | h, j :: l => h = j + 1 ∧ Lk s (s.getMem (BitVec.ofNat 64 (aHN + 8 * j))).toNat l

theorem Lk.congr {s t : MachineState} : ∀ {l : List Nat} {h : Nat}, Lk s h l → (∀ j ∈ l, t.getMem (BitVec.ofNat 64 (aHN + 8 * j)) = s.getMem (BitVec.ofNat 64 (aHN + 8 * j))) → Lk t h l
  | [], _, h, _ => h
  | j :: l, _, h, e => ⟨h.1, by rw [e j List.mem_cons_self]; exact h.2.congr fun i hi => e i (List.mem_cons_of_mem _ hi)⟩

/-- Entries from `m` on with left index `x`. -/
def wl (F : List PEnt) (x m : Nat) : List Nat := (List.range' m (F.length - m)).filter fun j => (F.getD j default).li == x
theorem wl_zero (F : List PEnt) (x : Nat) : wl F x 0 = withL F x := by rw [wl, withL, Nat.sub_zero, List.range_eq_range']
theorem wl_end (F : List PEnt) (x : Nat) : wl F x F.length = [] := by simp [wl]
theorem wl_step {F : List PEnt} {m : Nat} (h : m < F.length) (x : Nat) : wl F x m = if (F.getD m default).li = x then m :: wl F x (m + 1) else wl F x (m + 1) := by
  rw [wl, show F.length - m = F.length - (m + 1) + 1 by omega, List.range'_succ, List.filter_cons]
  simp only [beq_iff_eq]; rfl
theorem mem_wl {F : List PEnt} {x m j : Nat} (h : j ∈ wl F x m) : m ≤ j ∧ j < F.length := by
  have := List.mem_range'_1.1 (List.mem_filter.1 h).1; omega

/-- `MS_HL` and `MS_HN` hold the entries from `m` on by left index. -/
def HlI (s : MachineState) (F : List PEnt) (nx m : Nat) : Prop := ∀ x < nx, Lk s (s.getMem (BitVec.ofNat 64 (aHL + 8 * x))).toNat (wl F x m)

/-- Last words of the entries: both indices. -/
def Lws (s : MachineState) (eb : Nat) (F : List PEnt) : Prop := ∀ j < F.length, lw s eb j % 2 ^ 32 = (F.getD j default).li + 2 ^ 16 * (F.getD j default).ri ∧
  (F.getD j default).li < 2 ^ 16 ∧ (F.getD j default).ri < 2 ^ 16
theorem EntsAt.lws {s : MachineState} {eb : Nat} {F : List PEnt} (h : EntsAt s eb F) : Lws s eb F := fun j hj => (h j hj).2

theorem hlA_eq (w : Word) : hlA w = BitVec.ofNat 64 (8 * (w.toNat % 2 ^ 16)) := by
  apply BitVec.eq_of_toNat_eq
  rw [hlA, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega
theorem riA_eq (w : Word) : riA w = BitVec.ofNat 64 (8 * (w.toNat % 2 ^ 32 / 2 ^ 16)) := by
  apply BitVec.eq_of_toNat_eq
  rw [riA, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

theorem sub8 {x k : Nat} (c : Word) (hc : c = -BitVec.ofNat 64 k) : BitVec.ofNat 64 (x + k) + c = BitVec.ofNat 64 x := by
  rw [hc, ← ad8, BitVec.add_assoc, BitVec.add_right_neg, BitVec.add_zero]

/-- **`m2_hl`.** From the last entry to the first. -/
theorem hlS {M : MemPred} (hlo : LoM M) (hc : CodeAt1 image b (batchCode patch)) {F : List PEnt} {eb nx : Nat} (e8 : eb % 8 = 0) (e0 : 0x190000 ≤ eb) (eB : eb + 24 * F.length ≤ srTabHi) (hnx : nx ≤ 6144)
    (hF : F.length ≤ 11776) (hli : ∀ e ∈ F, e.li < nx) : ∀ (m : Nat) {s : MachineState}, m ≤ F.length → s.pc = ad b 188 → s.getReg .x5 = BitVec.ofNat 64 m →
    s.getReg .x6 = BitVec.ofNat 64 (eb + 24 * m) → s.getReg .x30 = BitVec.ofNat 64 (aHN + 8 * m) → s.getReg .x31 = BitVec.ofNat 64 aHL → Lws s eb F → HlI s F nx m →
    ∃ t, StpM M image b (12 * m + 1) 200 [.x5, .x6, .x7, .x28, .x29, .x30] s t ∧ HlI t F nx 0 ∧ MemEqOutside [(aHL, aHL + 8 * nx), (aHN, aHN + 8 * F.length)] s t := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have q1 : aHL = 0x118000 := rfl
  have q2 : aMK = 0x124000 := rfl
  have q3 : aHN = 0x172000 := rfl
  intro m
  induction m with
  | zero =>
    intro s _ hpc r5 _ _ _ _ hI
    obtain ⟨t, h, m1⟩ := lH hlo hc s hpc
    rw [r5, if_pos rfl] at h
    refine ⟨t, ⟨h.run, h.pc, fun r _ => h.keep r (by simp)⟩, fun x hx => ?_, fun a _ => m1 a⟩
    rw [m1]; exact (hI x hx).congr fun j _ => m1 _
  | succ m ih =>
    intro s hm hpc r5 r6 r30 r31 hL hI
    obtain ⟨s1, h1, m1⟩ := lH hlo hc s hpc
    rw [r5, if_neg (fun e => by have := congrArg BitVec.toNat e; rw [tn (by omega)] at this; simp at this)] at h1
    obtain ⟨l1, l2, l3⟩ := hL m (by omega)
    set x0 := (F.getD m default).li with hx0
    have hx : x0 < nx := hli _ (by rw [List.getD_eq_getElem _ _ (by omega : m < F.length)]; exact List.getElem_mem _)
    have a6 : s1.getReg .x6 + 18446744073709551608#64 = BitVec.ofNat 64 (eb + 24 * m + 16) := by
      rw [h1.keep .x6, r6, show eb + 24 * (m + 1) = eb + 24 * m + 16 + 8 by ring]; exact sub8 _ (by decide)
    have a30 : s1.getReg .x30 + 18446744073709551608#64 = BitVec.ofNat 64 (aHN + 8 * m) := by
      rw [h1.keep .x30, r30, show aHN + 8 * (m + 1) = aHN + 8 * m + 8 by ring]; exact sub8 _ (by decide)
    obtain ⟨t, h2, t5, t6, t30, m2⟩ := lH1 hlo hc s1 h1.pc (w := s.getMem (BitVec.ofNat 64 (eb + 24 * m + 16))) (e := BitVec.ofNat 64 (aHL + 8 * x0)) (by rw [a6, m1])
      (by rw [h1.keep .x31, r31, hlA_eq, ad8]; congr 3; unfold lw at l1; omega)
      (by rw [a6]; exact okM_lo hlo (by omega) (by omega)) (okM_lo hlo (by omega) (by omega)) (by rw [a30]; exact okM_lo hlo (by omega) (by omega))
    rw [a30, h1.keep .x5, r5] at m2
    have nHL : ∀ x < nx, x ≠ x0 → t.getMem (BitVec.ofNat 64 (aHL + 8 * x)) = s.getMem (BitVec.ofNat 64 (aHL + 8 * x)) := fun x h h' => by
      rw [m2, if_neg (ne' (by omega) (by omega) (by omega)), if_neg (ne' (by omega) (by omega) (by omega)), m1]
    have nHN : ∀ j < F.length, j ≠ m → t.getMem (BitVec.ofNat 64 (aHN + 8 * j)) = s.getMem (BitVec.ofNat 64 (aHN + 8 * j)) := fun x h h' => by
      rw [m2, if_neg (ne' (by omega) (by omega) (by omega)), if_neg (ne' (by omega) (by omega) (by omega)), m1]
    have o2 : MemEqOutside [(aHL, aHL + 8 * nx), (aHN, aHN + 8 * F.length)] s t := fun a ha => by
      rw [m2, if_neg, if_neg, m1]
      · rintro rfl; have := ha (aHN, aHN + 8 * F.length) (by simp); rw [tn (by omega)] at this; dsimp only at this; omega
      · rintro rfl; have := ha (aHL, aHL + 8 * nx) (by simp); rw [tn (by omega)] at this; dsimp only at this; omega
    obtain ⟨u, h3, hu, o3⟩ := ih (s := t) (by omega) h2.pc
      (by rw [t5, h1.keep .x5, r5]; exact sub8 _ (by decide)) (by rw [t6, h1.keep .x6, r6, show eb + 24 * (m + 1) = eb + 24 * m + 24 by ring]; exact sub8 _ (by decide)) (by rw [t30, a30])
      (by rw [h2.keep .x31, h1.keep .x31, r31])
      (fun j hj => by
        have : lw t eb j = lw s eb j := by
          unfold lw; rw [o2 _ fun r hr => by rw [tn (by omega)]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> dsimp only <;> omega]
        rw [this]; exact hL j hj)
      (fun x h => by
        rw [wl_step (by omega) x]
        split_ifs with e
        · have e : x = x0 := e.symm
          subst e
          refine ⟨by rw [m2, if_pos rfl, tn (by omega)], ?_⟩
          rw [m2, if_neg (ne' (by omega) (by omega) (by omega)), if_pos rfl, m1]
          exact (hI _ h).congr fun j hj => nHN j (mem_wl hj).2 (by have := (mem_wl hj).1; omega)
        · rw [nHL x h (Ne.symm e)]
          exact (hI _ h).congr fun j hj => nHN j (mem_wl hj).2 (by have := (mem_wl hj).1; omega))
    refine ⟨u, ?_, hu, o2.trans o3⟩
    have := (h1.trans h2 [.x5, .x6, .x7, .x28, .x29, .x30]).trans h3 [.x5, .x6, .x7, .x28, .x29, .x30]
    rwa [show 1 + 11 + (12 * m + 1) = 12 * (m + 1) + 1 by ring] at this

/-- **`mm_loop`.** `v = -1` writes the numbers (+ 1) of the entries in `l` at their right indices, `v = 0` clears these places. -/
theorem markS {M : MemPred} (hlo : LoM M) (hc : CodeAt image b CODE_ms_mark) {F : List PEnt} {eb ny : Nat} (e8 : eb % 8 = 0) (e0 : 0x190000 ≤ eb) (eB : eb + 24 * F.length ≤ srTabHi) (hny : ny ≤ 6144)
    (hF : F.length ≤ 11776) (hri : ∀ e ∈ F, e.ri < ny) {on : Bool} : ∀ (l : List Nat) {s : MachineState} {h : Nat} {f : Nat → Nat}, (∀ j ∈ l, j < F.length) → s.pc = ad b 9 →
    s.getReg .x5 = BitVec.ofNat 64 h → h < 2 ^ 64 → s.getReg .x13 = BitVec.ofNat 64 eb → s.getReg .x14 = (if on then -1#64 else 0#64) → s.getReg .x31 = BitVec.ofNat 64 aMK → Lws s eb F → Lk s h l →
    Wds s aMK ny f →
    ∃ t, StpM M image b (18 * l.length + 1) 27 [.x5, .x6, .x7, .x28, .x29] s t ∧
      Wds t aMK ny (l.foldl (fun m j => Function.update m (F.getD j default).ri (if on then j + 1 else 0)) f) ∧ MemEqOutside [(aMK, aMK + 8 * ny)] s t := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have q1 : aHL = 0x118000 := rfl
  have q2 : aMK = 0x124000 := rfl
  have q3 : aHN = 0x172000 := rfl
  intro l
  induction l with
  | nil =>
    intro s h f _ hpc r5 hh _ _ _ _ hl hf
    obtain ⟨t, h1, m1⟩ := lM hlo hc s hpc
    obtain rfl : h = 0 := hl
    rw [r5, if_pos rfl] at h1
    exact ⟨t, ⟨h1.run, h1.pc, fun r _ => h1.keep r (by simp)⟩, fun i hi => (m1 _).trans (hf i hi), fun a _ => m1 a⟩
  | cons j l ih =>
    intro s h f hjl hpc r5 hh r13 r14 r31 hL hl hf
    obtain ⟨rfl, hl⟩ := hl
    have hj : j < F.length := hjl j List.mem_cons_self
    obtain ⟨s1, h1, m1⟩ := lM hlo hc s hpc
    rw [r5, if_neg (fun e => by have := congrArg BitVec.toNat e; rw [tn (by omega)] at this; simp at this)] at h1
    obtain ⟨l1, l2, l3⟩ := hL j hj
    set y0 := (F.getD j default).ri with hy0
    have hy : y0 < ny := hri _ (by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem _)
    have a5 : BitVec.ofNat 64 (j + 1) + 18446744073709551615#64 = BitVec.ofNat 64 j := sub8 _ (by decide)
    obtain ⟨t, h2, t5, m2⟩ := lM1 hlo hc s1 h1.pc (wa := BitVec.ofNat 64 (eb + 24 * j + 16)) (w := s.getMem (BitVec.ofNat 64 (eb + 24 * j + 16))) (e := BitVec.ofNat 64 (aMK + 8 * y0))
      (n := BitVec.ofNat 64 (aHN + 8 * j))
      (by rw [h1.keep .x13, h1.keep .x5, r13, r5, mwA, BitVec.add_assoc _ (BitVec.ofNat 64 (j + 1)), a5, bv_shl_ofNat_eq _ 1 (by omega) (by omega), ad8, bv_shl_ofNat_eq _ 3 (by omega) (by omega), ad8, ad8]
          congr 1; ring) (m1 _)
      (by rw [h1.keep .x31, r31, riA_eq, ad8]; congr 3; unfold lw at l1; omega)
      (by rw [h1.keep .x5, r5, a5, bv_shl_ofNat_eq _ 3 (by omega) (by omega), show (0x172000#64 : Word) = BitVec.ofNat 64 aHN from rfl, ad8]; congr 1; ring)
      (okM_lo hlo (by omega) (by omega)) (okM_lo hlo (by omega) (by omega)) (okM_lo hlo (by omega) (by omega)) (ne' (by omega) (by omega) (by omega))
    have ev : s1.getReg .x5 &&& s1.getReg .x14 = BitVec.ofNat 64 (if on then j + 1 else 0) := by
      rw [h1.keep .x5, h1.keep .x14, r5, r14]; cases on
      · exact BitVec.and_zero
      · exact BitVec.and_allOnes
    rw [ev] at m2
    have o2 : MemEqOutside [(aMK, aMK + 8 * ny)] s t := fun a ha => by
      rw [m2, if_neg, m1]
      rintro rfl; have := ha (aMK, aMK + 8 * ny) (by simp); rw [tn (by omega)] at this; dsimp only at this; omega
    have out : ∀ x, 0x172000 ≤ x → x ≤ MEMORY_BYTES → t.getMem (BitVec.ofNat 64 x) = s.getMem (BitVec.ofNat 64 x) := fun x h1 h2 =>
      o2 _ fun r hr => by rw [List.mem_singleton.mp hr, tn h2]; dsimp only; omega
    obtain ⟨u, h3, hu, o3⟩ := ih (s := t) (h := (s.getMem (BitVec.ofNat 64 (aHN + 8 * j))).toNat) (f := Function.update f y0 (if on then j + 1 else 0))
      (fun i hi => hjl i (List.mem_cons_of_mem _ hi)) h2.pc (by rw [t5, m1, BitVec.ofNat_toNat, BitVec.setWidth_eq]) (BitVec.isLt _)
      (by rw [h2.keep .x13, h1.keep .x13, r13]) (by rw [h2.keep .x14, h1.keep .x14, r14]) (by rw [h2.keep .x31, h1.keep .x31, r31])
      (fun i hi => by have : lw t eb i = lw s eb i := by { unfold lw; rw [out _ (by omega) (by omega)] }
                      rw [this]; exact hL i hi)
      (hl.congr fun i hi => by have := hjl i (List.mem_cons_of_mem _ hi); exact out _ (by omega) (by omega))
      (fun i hi => by
        rw [m2]
        by_cases e : i = y0
        · rw [e, if_pos rfl, Function.update_self]
        · rw [if_neg (ne' (by omega) (by omega) (by omega)), m1, hf i hi, Function.update_of_ne e])
    refine ⟨u, ?_, hu, o2.trans o3⟩
    have := (h1.trans h2 [.x5, .x6, .x7, .x28, .x29]).trans h3 [.x5, .x6, .x7, .x28, .x29]
    rwa [show 1 + 17 + (18 * l.length + 1) = 18 * (j :: l).length + 1 by rw [List.length_cons]; ring] at this

end ShrincsGolfCandidate.S2769.Machine.Sr

end E1SrBatchLoop

section E1SrBatchMark

/-! # Tree search, second phase: `ms_mark`, and from `m2_full` to `m2_go` (the known pairs of a node) -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

variable {image : Image} {b : Word} {patch : BitVec 32}

/-- Clearing the same places makes `MS_MARK` 0 again. -/
theorem unmark_loop (F : List PEnt) (x y : Nat) : (withL F x).foldl (fun (m : Nat → Nat) j => Function.update m (F.getD j default).ri 0) (mark F x) y = 0 := by
  have key : ∀ (l : List Nat) (m : Nat → Nat), l.foldl (fun (m : Nat → Nat) j => Function.update m (F.getD j default).ri 0) m y = if ∃ j ∈ l, (F.getD j default).ri = y then 0 else m y := by
    intro l
    induction l with
    | nil => intro m; simp
    | cons j l ih =>
      intro m
      rw [List.foldl_cons, ih]
      by_cases h1 : ∃ i ∈ l, (F.getD i default).ri = y
      · obtain ⟨i, hi, e⟩ := h1
        rw [if_pos ⟨i, hi, e⟩, if_pos ⟨i, List.mem_cons_of_mem _ hi, e⟩]
      · rw [if_neg h1]
        by_cases h2 : (F.getD j default).ri = y
        · rw [if_pos ⟨j, List.mem_cons_self, h2⟩, ← h2, Function.update_self]
        · rw [if_neg (by rintro ⟨i, hi, e⟩; rcases List.mem_cons.1 hi with rfl | hi; exacts [h2 e, h1 ⟨i, hi, e⟩]), Function.update_of_ne (Ne.symm h2)]
  rw [key]
  split_ifs with h
  · rfl
  · exact mark_zero fun j hj e => h ⟨j, hj, e⟩

shrincs_block mk0 := symRun {} (bm 0 1) 0x1000#64 1
shrincs_block mk1 := symRun {} (bm 2 7) 0x1000#64 7

/-- `ms_mark` for a list `l` of entries. -/
theorem mark_core {M : MemPred} {dead : Prop} (hc : BatchAt image b patch dead) {T : Tab} (h : TabOK T) (hM : TabM M T) {s : MachineState} {i x ny : Nat} {F : List PEnt} (e : Env T s) (hi : T.Nd i) (hA : AtN T s i) (hpc : s.pc = ad b 467)
    (hx : x < 6144) (r27 : s.getReg .x27 = BitVec.ofNat 64 (x + 1)) {on : Bool} (r14 : s.getReg .x14 = if on then 1#64 else 0#64) (hny : ny ≤ 6144) (hF : F.length ≤ 11776)
    (hR : F.length ≤ T.room i) (hri : ∀ e ∈ F, e.ri < ny) (hL : Lws s (T.eb i) F) {l : List Nat} (hl : ∀ j ∈ l, j < F.length)
    (hk : Lk s (s.getMem (BitVec.ofNat 64 (aHL + 8 * x))).toNat l) {f : Nat → Nat} (hf : Wds s aMK ny f) :
    ∃ t n k, n ≤ k ∧ k ≤ 18 * l.length + 20 ∧ MSteps M image s n k t ∧
      Wds t aMK ny (l.foldl (fun m j => Function.update m (F.getD j default).ri (if on then j + 1 else 0)) f) ∧ Ret s t leafClob [(T.F + 120, T.F + 128), (aMK, aMK + 8 * ny)] := by
  have hMem : MEMORY_BYTES = 2 ^ 24 := rfl
  have q1 : aHL = 0x118000 := rfl
  have q2 : aMK = 0x124000 := rfl
  have q3 : aHN = 0x172000 := rfl
  obtain ⟨F8, F0, F1⟩ := h.F
  obtain ⟨-, e8, e0, e1⟩ := h.eb i hi
  -- save ra
  have r0 := symRun_msteps_reloc_sr hM.lo mk0 rfl (CodeAt.sub hc.mark 0 1 (by decide)) s (hpc.trans (BitVec.add_zero _).symm)
    (by simp only [Result.obligsM, mk0.res, Oblig.allM, Oblig.holdsM, Addr.eval, E.eval]; rw [e.sp]; exact (ad8 T.F 120).symm ▸ hM.okF h (by omega) (by omega))
  have p0 : mk0.res.pc.eval s + (ad b 467 + BitVec.ofNat 64 (4 * 0) - 0x1000#64) = ad (ad b 467) 1 := by dsimp only [mk0.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  rw [p0] at r0
  have g0 : RegsPreserved [] s (mk0.res.st.toState s (ad (ad b 467) 1)) := SymState.regsPreserved rfl s _
  have m0 : ∀ a, (mk0.res.st.toState s (ad (ad b 467) 1)).getMem a = if a = BitVec.ofNat 64 (T.F + 120) then s.getReg .x1 else s.getMem a := fun a => by
    rw [← ad8, ← e.sp]; rfl
  have q0 : (mk0.res.st.toState s (ad (ad b 467) 1)).pc = ad (ad b 467) 1 := rfl
  generalize mk0.res.st.toState s (ad (ad b 467) 1) = s0 at *
  have o0 : MemEqOutside [(T.F + 120, T.F + 128)] s s0 := memOut m0 (by omega) (by omega)
  -- ms_base
  obtain ⟨s1, r1, q1, ra1, g1, m1⟩ := callSM (M := M) (i := 1) hc.mark rfl rfl s0 q0
  have k1 : ∀ r, r ≠ .x1 → s1.getReg r = s.getReg r := fun r hr => (g1 r (by simpa using hr)).trans (g0 r (by simp))
  have o1 : MemEqOutside [(T.F + 120, T.F + 128)] s s1 := fun a ha => (m1 a).trans (o0 a ha)
  have e1' : ∀ k < 8, s1.getMem (BitVec.ofNat 64 (T.row i + 8 * k)) = T.w i.log2 k := fun k hk => by
    have h1 := log2_lt h hi
    have h2 := h.tb
    have h3 := (h.tbo (T.row i + 8 * k) (by unfold Tab.row; omega) (by unfold Tab.row; omega)).1
    unfold Scr at h3
    rw [o1 _ (fun r hr => by rw [List.mem_singleton.mp hr, tn (by unfold Tab.row; omega)]; dsimp only; omega)]
    exact rowW h e hi hk
  have q1' : s1.pc = ad b 361 := by
    rw [q1]; unfold ad; rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  obtain ⟨s2, r2, x13, q2, g2, m2⟩ := sharedBaseM hc.toSrCold h hM hi (e1' 0 (by omega)) (e1' 1 (by omega)) ⟨(k1 _ (by decide)).trans hA.1, (k1 _ (by decide)).trans hA.2⟩ q1'
  rw [ra1, adEven hc.mark] at q2
  have k2 : ∀ r ∉ [Reg.x1, .x5, .x6, .x13], s2.getReg r = s.getReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    exact (g2 r (by simp [hr])).trans (k1 r hr.1)
  have o2 : MemEqOutside [(T.F + 120, T.F + 128)] s s2 := fun a ha => (m2 a).trans (o1 a ha)
  have l2 : s2.getMem (s2.getReg .x2 + 120#64) = s.getReg .x1 := by rw [k2 _ (by decide), e.sp]; exact (congrArg s2.getMem (ad8 T.F 120)).trans (by rw [m2, m1, m0, if_pos rfl])
  -- head of the list
  have a5 : s2.getReg .x27 <<< 3 + 0x117ff8#64 = BitVec.ofNat 64 (aHL + 8 * x) := by
    rw [k2 _ (by decide), r27, bv_shl_ofNat_eq _ 3 (by omega) (by omega), show (0x117ff8#64 : Word) = BitVec.ofNat 64 0x117ff8 from rfl, ad8]; congr 1; omega
  have r3 := symRun_msteps_reloc_sr hM.lo mk1 rfl (CodeAt.sub hc.mark 2 7 (by decide)) s2 q2
    (by
      simp only [Result.obligsM, mk1.res, Oblig.allM, Oblig.holdsM, Addr.eval, E.eval, evL _ 3 (by decide)]; rw [a5, k2 .x2 (by decide), e.sp]
      exact ⟨hM.okLo (by omega) (by omega), (ad8 T.F 120).symm ▸ hM.okF h (by omega) (by omega)⟩)
  have p3 : mk1.res.pc.eval s2 + (ad b 467 + BitVec.ofNat 64 (4 * 2) - 0x1000#64) = ad (ad b 467) 9 := by dsimp only [mk1.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  rw [p3] at r3
  have g3 : RegsPreserved [.x1, .x5, .x6, .x14, .x31] s2 (mk1.res.st.toState s2 (ad (ad b 467) 9)) := SymState.regsPreserved rfl s2 _
  have m3 : ∀ a, (mk1.res.st.toState s2 (ad (ad b 467) 9)).getMem a = s2.getMem a := fun a => rfl
  have x1 : (mk1.res.st.toState s2 (ad (ad b 467) 9)).getReg .x1 = s.getReg .x1 := Eq.trans rfl l2
  have x5 : (mk1.res.st.toState s2 (ad (ad b 467) 9)).getReg .x5 = s2.getMem (BitVec.ofNat 64 (aHL + 8 * x)) := by rw [← a5]; rfl
  have x14 : (mk1.res.st.toState s2 (ad (ad b 467) 9)).getReg .x14 = 0#64 - s2.getReg .x14 := rfl
  have x31 : (mk1.res.st.toState s2 (ad (ad b 467) 9)).getReg .x31 = BitVec.ofNat 64 aMK := rfl
  have q3 : (mk1.res.st.toState s2 (ad (ad b 467) 9)).pc = ad (ad b 467) 9 := rfl
  generalize mk1.res.st.toState s2 (ad (ad b 467) 9) = s3 at *
  have o3 : MemEqOutside [(T.F + 120, T.F + 128)] s s3 := fun a ha => (m3 a).trans (o2 a ha)
  have hE : ∀ y < T.F, s3.getMem (BitVec.ofNat 64 y) = s.getMem (BitVec.ofNat 64 y) := fun y h1 =>
    o3 _ (fun r hr => by rw [List.mem_singleton.mp hr, tn (by omega)]; dsimp only; omega)
  -- the loop and the return
  obtain ⟨s4, r4, w4, o4⟩ := markS hM.lo hc.mark (F := F) (eb := T.eb i) (ny := ny) e8 e0 (by omega) hny hF hri (on := on) l (s := s3) (h := (s.getMem (BitVec.ofNat 64 (aHL + 8 * x))).toNat) (f := f) hl q3
    (by rw [x5, ← m3, hE _ (by omega), BitVec.ofNat_toNat, BitVec.setWidth_eq]) (BitVec.isLt _) (by rw [g3 _ (by decide), x13])
    (by rw [x14, k2 _ (by decide), r14]; cases on <;> rfl) x31 (fun j hj => by unfold lw; rw [hE _ (by omega)]; exact hL j hj)
    (hk.congr fun j hj => hE _ (by have := hl j hj; omega)) (fun j hj => by rw [hE _ (by omega)]; exact hf j hj)
  refine ⟨_, _, _, ?_, ?_, (((r0.trans r1).trans r2).trans r3).trans (r4.run.trans (MSteps.of_ret hc.mark 27 rfl s4 r4.pc)), fun j hj => ?_, ?_, fun r hr => ?_, fun a ha => ?_⟩
  · simp only [mk0.res, mk1.res]; omega
  · simp only [mk0.res, mk1.res]; omega
  · rw [MachineState.getMem_setPC]; exact w4 j hj
  · rw [← x1, ← r4.keep .x1]; rfl
  · rw [MachineState.getReg_setPC]
    simp only [leafClob, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [r4.keep r (by simp [hr])]
    by_cases c : r = .x1
    · rw [c, x1]
    · rw [g3 r (by simp [hr, c]), k2 r (by simp [hr, c])]
  · have a1 := ha (T.F + 120, T.F + 128) (by simp)
    have a2 := ha (aMK, aMK + 8 * ny) (by simp)
    rw [MachineState.getMem_setPC, o4 a (fun r hr => by rw [List.mem_singleton.mp hr]; exact a2), o3 a (fun r hr => by rw [List.mem_singleton.mp hr]; exact a1)]

/-- **`ms_mark` with a4 = 1**: `MS_MARK` gets the known pairs of the left entry `x`. -/
theorem mark_on {M : MemPred} {dead : Prop} (hc : BatchAt image b patch dead) {T : Tab} (h : TabOK T) (hM : TabM M T) {s : MachineState} {i x nx ny : Nat} {F : List PEnt} (e : Env T s) (hi : T.Nd i) (hA : AtN T s i) (hpc : s.pc = ad b 467)
    (hx : x < nx) (hnx : nx ≤ 6144) (r27 : s.getReg .x27 = BitVec.ofNat 64 (x + 1)) (r14 : s.getReg .x14 = 1#64) (hny : ny ≤ 6144) (hF : F.length ≤ 11776)
    (hR : F.length ≤ T.room i) (hri : ∀ e ∈ F, e.ri < ny) (hL : Lws s (T.eb i) F) (hn : (F.map ixs).Nodup) (hI : HlI s F nx 0) (hf : Wds s aMK ny fun _ => 0) :
    ∃ t n k, n ≤ k ∧ k ≤ 18 * (withL F x).length + 20 ∧ MSteps M image s n k t ∧ Wds t aMK ny (mark F x) ∧ Ret s t leafClob [(T.F + 120, T.F + 128), (aMK, aMK + 8 * ny)] := by
  obtain ⟨t, n, k, h1, h2, h3, h4, h5⟩ := mark_core hc h hM e hi hA hpc (by omega) r27 (on := true) r14 hny hF hR hri hL (l := withL F x) (fun j hj => (mem_withL.1 hj).1) (wl_zero F x ▸ hI x hx) hf
  exact ⟨t, n, k, h1, h2, h3, fun y hy => (h4 y hy).trans (congrArg _ (mark_loop hn x y)), h5⟩
/-- **`ms_mark` with a4 = 0** clears it again. -/
theorem mark_off {M : MemPred} {dead : Prop} (hc : BatchAt image b patch dead) {T : Tab} (h : TabOK T) (hM : TabM M T) {s : MachineState} {i x nx ny : Nat} {F : List PEnt} (e : Env T s) (hi : T.Nd i) (hA : AtN T s i) (hpc : s.pc = ad b 467)
    (hx : x < nx) (hnx : nx ≤ 6144) (r27 : s.getReg .x27 = BitVec.ofNat 64 (x + 1)) (r14 : s.getReg .x14 = 0#64) (hny : ny ≤ 6144) (hF : F.length ≤ 11776)
    (hR : F.length ≤ T.room i) (hri : ∀ e ∈ F, e.ri < ny) (hL : Lws s (T.eb i) F) (hI : HlI s F nx 0) (hf : Wds s aMK ny (mark F x)) :
    ∃ t n k, n ≤ k ∧ k ≤ 18 * (withL F x).length + 20 ∧ MSteps M image s n k t ∧ Wds t aMK ny (fun _ => 0) ∧ Ret s t leafClob [(T.F + 120, T.F + 128), (aMK, aMK + 8 * ny)] := by
  obtain ⟨t, n, k, h1, h2, h3, h4, h5⟩ := mark_core hc h hM e hi hA hpc (by omega) r27 (on := false) r14 hny hF hR hri hL (l := withL F x) (fun j hj => (mem_withL.1 hj).1) (wl_zero F x ▸ hI x hx) hf
  exact ⟨t, n, k, h1, h2, h3, fun y hy => (h4 y hy).trans (congrArg _ (unmark_loop F x y)), h5⟩

end ShrincsGolfCandidate.S2769.Machine.Sr

end E1SrBatchMark

section E1SrBatchFull

/-! # Tree search, second phase: from `m2_full` to `m2_go`

The complete list `F` of node `i` is done: its length goes to the state, and `MS_HL`, `MS_HN` get its entries by left index. -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

variable {image : Image} {b : Word} {patch : BitVec 32}

shrincs_block fu0 := symRun { noAlias := true } (bs 168 7) 0x1000#64 7
shrincs_block fu1 := symRun {} (bs 179 9) 0x1000#64 9

/-- Memory that `m2_full` writes. -/
abbrev fuR (i n : Nat) : List (Nat × Nat) := [(Tab.sa i + 8, Tab.sa i + 16), (aHL, aHL + 8 * 6144), (aHN, aHN + 8 * n)]

/-- **`m2_full` to `m2_go`.** -/
theorem full_spec {M : MemPred} {dead : Prop} (hc : BatchAt image b patch dead) {T : Tab} (h : TabOK T) (hM : TabM M T) {s : MachineState} {i nx : Nat} {F : List PEnt} (e : Env T s) (hi : T.Nd i) (hj : i < T.tip0) (hA : AtS T s i F.length)
    (hpc : s.pc = ad b 168) (hx : s.getMem (BitVec.ofNat 64 (Tab.sa (2 * i))) = BitVec.ofNat 64 nx) (hnx : nx ≤ 6144) (hF : F.length ≤ 11776) (hR : F.length ≤ T.room i)
    (hli : ∀ e ∈ F, e.li < nx) (hL : Lws s (T.eb i) F) :
    ∃ t n k, n ≤ k ∧ k ≤ 3 * nx + 12 * F.length + 29 ∧ MSteps M image s n k t ∧ t.pc = ad b 200 ∧ HlI t F nx 0 ∧
      t.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 F.length ∧ RegsPreserved (.x1 :: leafClob) s t ∧ MemEqOutside (fuR i F.length) s t := by
  have hMem : MEMORY_BYTES = 2 ^ 24 := rfl
  have q1 : aHL = 0x118000 := rfl
  have q3 : aHN = 0x172000 := rfl
  have t0 := h.tip0
  have i2 := hi.1
  obtain ⟨-, e8, e0, e1⟩ := h.eb i hi
  obtain ⟨hN, r24, r25⟩ := hA
  have sai : Tab.sa i = 0x110000 + 32 * i := rfl
  have sai2 : Tab.sa (2 * i) = 0x110000 + 64 * i := by unfold Tab.sa; ring
  have b1 : s.getReg .x22 + s.getReg .x8 <<< 6 = BitVec.ofNat 64 (Tab.sa (2 * i)) := by
    rw [e.s6, hN.1, bv_shl_ofNat_eq _ 6 (by omega) (by omega), ad8, sai2]; congr 2; ring
  have b2 : s.getReg .x24 + 8#64 = BitVec.ofNat 64 (Tab.sa i + 8) := by rw [r24]; exact ad8 _ 8
  -- the length, and the bound of `m2_zhl`
  have r0 := symRun_msteps_reloc_sr hM.lo fu0 rfl (batchSub hc.search 168 7 (by decide)) s hpc
    (by
      simp only [Result.obligsM, fu0.res, Oblig.allM, Oblig.holdsM, Addr.eval, E.eval, evA, evL _ 6 (by decide), BitVec.add_zero]; rw [b1, b2]
      exact ⟨ne' (by omega) (by omega) (by omega), hM.okLo (by omega) (by omega), hM.okLo (by omega) (by omega)⟩)
  have p0 : fu0.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 168) - 0x1000#64) = ad b 175 := by dsimp only [fu0.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  rw [p0] at r0
  have g0 : RegsPreserved [.x5, .x6] s (fu0.res.st.toState s (ad b 175)) := SymState.regsPreserved rfl s _
  have m0 : ∀ a, (fu0.res.st.toState s (ad b 175)).getMem a = if a = BitVec.ofNat 64 (Tab.sa i + 8) then BitVec.ofNat 64 F.length else s.getMem a := fun a => by
    rw [← b2, ← r25]; rfl
  have x5 : (fu0.res.st.toState s (ad b 175)).getReg .x5 = BitVec.ofNat 64 (aHL + 8 * nx) := by
    have : (fu0.res.st.toState s (ad b 175)).getReg .x5 = s.getMem (s.getReg .x22 + s.getReg .x8 <<< 6) <<< 3 + 0x118000#64 := rfl
    rw [this, b1, hx, bv_shl_ofNat_eq _ 3 (by omega) (by omega), show (0x118000#64 : Word) = BitVec.ofNat 64 0x118000 from rfl, ad8]; congr 1; omega
  have x6 : (fu0.res.st.toState s (ad b 175)).getReg .x6 = BitVec.ofNat 64 aHL := rfl
  have q0 : (fu0.res.st.toState s (ad b 175)).pc = ad b 175 := rfl
  generalize fu0.res.st.toState s (ad b 175) = s0 at *
  have o0 : MemEqOutside (fuR i F.length) s s0 := fun a ha => by
    rw [m0, if_neg]; rintro rfl; have := ha (Tab.sa i + 8, Tab.sa i + 16) (by simp); rw [tn (by omega)] at this; dsimp only at this; omega
  -- clear the heads
  obtain ⟨s1, h1, w1, o1⟩ := zhlS hM.lo hc.search (nx - 1) (a := aHL) (e := aHL + 8 * nx) q0 x6 x5 (by omega) (by omega) (by omega)
  have o1' : MemEqOutside (fuR i F.length) s s1 := o0.trans fun a ha => o1 a fun r hr => by
    have := ha (aHL, aHL + 8 * 6144) (by simp); rw [List.mem_singleton.mp hr]; dsimp only at this ⊢; omega
  -- ms_base
  obtain ⟨s2, r2, p2, ra2, g2, m2⟩ := callSM1 (M := M) (i := 178) hc.search (by decide) rfl rfl s1 h1.pc
  have k2 : ∀ r ∉ [Reg.x1, .x5, .x6], s2.getReg r = s.getReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [g2 r (by simp [hr]), h1.keep r (by simp [hr]), g0 r (by simp [hr])]
  have far : ∀ {u : MachineState}, MemEqOutside (fuR i F.length) s u → ∀ y ≤ MEMORY_BYTES, (y < 0x110000 ∨ 0x190000 ≤ y) → u.getMem (BitVec.ofNat 64 y) = s.getMem (BitVec.ofNat 64 y) := fun hu y h1 h2 =>
    hu _ fun r hr => by
      simp only [fuR, List.mem_cons, List.not_mem_nil, or_false] at hr
      rw [tn h1]; rcases hr with rfl | rfl | rfl <;> dsimp only <;> omega
  have o2 : MemEqOutside (fuR i F.length) s s2 := fun a ha => (m2 a).trans (o1' a ha)
  have w2 : ∀ k < 8, s2.getMem (BitVec.ofNat 64 (T.row i + 8 * k)) = T.w i.log2 k := fun k hk => by
    have h1 := log2_lt h hi
    have h2 := h.tb
    have h3 := (h.tbo (T.row i + 8 * k) (by unfold Tab.row; omega) (by unfold Tab.row; omega)).2
    rw [far o2 _ (by unfold Tab.row; omega) (by omega)]
    exact rowW h e hi hk
  have p2' : s2.pc = ad b 361 := by rw [p2]; unfold ad; rw [BitVec.add_assoc]; rfl
  obtain ⟨s3, r3, x13, p3, g3, m3⟩ := sharedBaseM hc.toSrCold h hM hi (w2 0 (by omega)) (w2 1 (by omega)) ⟨(k2 _ (by decide)).trans hN.1, (k2 _ (by decide)).trans hN.2⟩ p2'
  rw [ra2, adEven1 hc.search] at p3
  have k3 : ∀ r ∉ [Reg.x1, .x5, .x6, .x13], s3.getReg r = s.getReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [g3 r (by simp [hr]), k2 r (by simp [hr])]
  -- registers of `m2_hl`
  have r4 := symRun_msteps_reloc_sr hM.lo fu1 rfl (batchSub hc.search 179 9 (by decide)) s3 p3 (by trivial)
  have p4 : fu1.res.pc.eval s3 + (b + BitVec.ofNat 64 (4 * 179) - 0x1000#64) = ad b 188 := by dsimp only [fu1.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  rw [p4] at r4
  have g4 : RegsPreserved [.x5, .x6, .x7, .x30, .x31] s3 (fu1.res.st.toState s3 (ad b 188)) := SymState.regsPreserved rfl s3 _
  have m4 : ∀ a, (fu1.res.st.toState s3 (ad b 188)).getMem a = s3.getMem a := fun a => rfl
  have n25 : s3.getReg .x25 = BitVec.ofNat 64 F.length := (k3 _ (by decide)).trans r25
  have y5 : (fu1.res.st.toState s3 (ad b 188)).getReg .x5 = BitVec.ofNat 64 F.length := n25
  have y6 : (fu1.res.st.toState s3 (ad b 188)).getReg .x6 = BitVec.ofNat 64 (T.eb i + 24 * F.length) := by
    have : (fu1.res.st.toState s3 (ad b 188)).getReg .x6 = s3.getReg .x13 + (s3.getReg .x25 <<< 1 + s3.getReg .x25) <<< 3 := rfl
    rw [this, x13, n25, bv_shl_ofNat_eq _ 1 (by omega) (by omega), ad8, bv_shl_ofNat_eq _ 3 (by omega) (by omega), ad8]; congr 1; ring
  have y30 : (fu1.res.st.toState s3 (ad b 188)).getReg .x30 = BitVec.ofNat 64 (aHN + 8 * F.length) := by
    have : (fu1.res.st.toState s3 (ad b 188)).getReg .x30 = s3.getReg .x25 <<< 3 + 0x172000#64 := rfl
    rw [this, n25, bv_shl_ofNat_eq _ 3 (by omega) (by omega), show (0x172000#64 : Word) = BitVec.ofNat 64 0x172000 from rfl, ad8]; congr 1; omega
  have y31 : (fu1.res.st.toState s3 (ad b 188)).getReg .x31 = BitVec.ofNat 64 aHL := rfl
  have q4 : (fu1.res.st.toState s3 (ad b 188)).pc = ad b 188 := rfl
  generalize fu1.res.st.toState s3 (ad b 188) = s4 at *
  have e4 : ∀ a, s4.getMem a = s1.getMem a := fun a => (m4 a).trans ((m3 a).trans (m2 a))
  have o4 : MemEqOutside (fuR i F.length) s s4 := fun a ha => (e4 a).trans (o1' a ha)
  -- the loop
  obtain ⟨t, h5, hI, o5⟩ := hlS hM.lo hc.search (F := F) (eb := T.eb i) (nx := nx) e8 e0 (by omega) hnx hF hli F.length (s := s4) le_rfl q4 y5 y6 y30 y31
    (fun j hj => by unfold lw; rw [far o4 _ (by omega) (by omega)]; exact hL j hj)
    (fun x hx => by rw [wl_end, e4, w1 x (by omega)]; rfl)
  refine ⟨t, _, _, ?_, ?_, ((((r0.trans h1.run).trans r2).trans r3).trans r4).trans h5.run, h5.pc, hI, ?_, fun r hr => ?_, o4.trans fun a ha => o5 a fun r hr => ?_⟩
  · simp only [fu0.res, fu1.res]; omega
  · simp only [fu0.res, fu1.res]; omega
  · rw [o5 _ fun r hr => by rw [tn (by omega)]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> dsimp only <;> omega, e4,
      o1 _ fun r hr => by rw [List.mem_singleton.mp hr, tn (by omega)]; dsimp only; omega, m0, if_pos rfl]
  · simp only [leafClob, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [h5.keep r (by simp [hr]), g4 r (by simp [hr]), k3 r (by simp [hr])]
  · have a1 := ha (aHL, aHL + 8 * 6144) (by simp)
    have a2 := ha (aHN, aHN + 8 * F.length) (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    dsimp only at a1 a2
    rcases hr with rfl | rfl <;> dsimp only <;> omega

end ShrincsGolfCandidate.S2769.Machine.Sr

end E1SrBatchFull

section E1SrBatchPairs

/-! # Tree search, second phase: the lazy phase leaves different index pairs, on every path

`Pd` is the part of the start state of the second phase that `LazyAt` and `Even` do not say. -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2795.Machine.Base

/-- In every node the entries and the waiting pairs have different index pairs, all found before the half-step that comes next. -/
def Pd : Tr → PSt → Prop
  | .tip _, .tip _ => True
  | .join _ n tl tr, .join es l r s q => MoreI n l.es.length r.es.length es s q ∧ Pd tl l ∧ Pd tr r
  | _, _ => False

theorem pd_init : ∀ t, Pd t (PSt.init t)
  | .tip _ => trivial
  | .join _ n l r => ⟨MoreI.init n _ _, pd_init l, pd_init r⟩

/-- A child that makes one more entry keeps `Pd` and does not shrink. -/
def NxD (t : Tr) (nx : PSt → OracleComp HashSpec (Bool × PSt)) : Prop := ∀ st, Pd t st → PathInv (fun y => Pd t y.2 ∧ st.es.length ≤ y.2.es.length) (nx st)

/-- `Pd` of a half-built node with the entries `es`. -/
structure HD (tl tr : Tr) (n : Nat) (es : List PEnt) (h : HalfP) : Prop where
  m : MoreI n h.l.es.length h.r.es.length es h.s h.q
  l : Pd tl h.l
  r : Pd tr h.r

theorem fill_pd {b n : Nat} {tl tr : Tr} {es : List PEnt} {nl nr : PSt → OracleComp HashSpec (Bool × PSt)} (hl : NxD tl nl) (hr : NxD tr nr) : ∀ (f : Nat) (h : HalfP), HD tl tr n es h →
    PathInv (fun y => HD tl tr n es y.2) (fillP b nl nr f h)
  | 0, _, w => w
  | f + 1, h, w => by
    rw [fillP]
    split_ifs with h1 h2
    · exact w
    · have hq : h.q = [] := by simpa using h1
      refine PathInv.bind (hl h.l w.l) fun y hy => ?_
      obtain ⟨ok, l'⟩ := y
      dsimp only at hy ⊢
      have m := w.m.mono hy.2 le_rfl
      split_ifs
      · exact fill_pd hl hr f _ ⟨(hq ▸ m).read, hy.1, w.r⟩
      · exact ⟨m, hy.1, w.r⟩
    · have hq : h.q = [] := by simpa using h1
      refine PathInv.bind (hr h.r w.r) fun y hy => ?_
      obtain ⟨ok, r'⟩ := y
      dsimp only at hy ⊢
      have m := w.m.mono le_rfl hy.2
      split_ifs
      · exact fill_pd hl hr f _ ⟨(hq ▸ m).read, w.l, hy.1⟩
      · exact ⟨m, w.l, hy.1⟩

private theorem path_any {α : Type} (oa : OracleComp HashSpec α) :
    PathInv (fun _ => True) oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind _ _ ih => exact fun a => ih a

theorem next_pd (c : Ctx) : ∀ (t : Tr) (k i : Nat), NxD t (nextP c t k i)
  | .tip r, k, i, .tip es, w => by
    rw [nextP]
    split_ifs with h
    · exact PathInv.bind (path_any _) fun e _ => ⟨trivial, by simp [PSt.es]⟩
    · exact ⟨w, le_rfl⟩
  | .join b n tl tr, k, i, .join es l r s q, w => by
    rw [nextP]
    split_ifs with h
    · refine PathInv.bind (fill_pd (next_pd c tl _ _) (next_pd c tr _ _) _ ⟨l, r, s, q⟩ ⟨w.1, w.2.1, w.2.2⟩) fun y hy => ?_
      obtain ⟨ok, hh⟩ := y
      dsimp only at hy ⊢
      split
      · rename_i p q' hq
        refine PathInv.bind (P := fun e : PEnt => ixs e = p) ?_ fun e he => ?_
        · unfold askP
          refine PathInv.bind (path_any _) fun a _ => ?_
          exact PathInv.bind (path_any _) fun y _ => rfl
        exact ⟨⟨(hq ▸ hy.m).ask h he, hy.l, hy.r⟩, by simp [PSt.es]⟩
      · exact ⟨⟨hy.m, hy.l, hy.r⟩, le_rfl⟩
    · exact ⟨w, le_rfl⟩
  | .tip _, _, _, .join .., w => w.elim
  | .join .., _, _, .tip _, w => w.elim

/-- **The first phase from empty lists, at the root.** -/
theorem top_pd (c : Ctx) (β n f : Nat) (tl tr : Tr) (k kl kr : Nat) :
    PathInv (fun y => Pd (.join β n tl tr) (.join [] y.2.l y.2.r y.2.s y.2.q)) (fillP β (nextP c tl k kl) (nextP c tr k kr) f ⟨PSt.init tl, PSt.init tr, 0, []⟩) :=
  PathInv.mono (fill_pd (n := n) (es := []) (next_pd c tl k kl) (next_pd c tr k kr) f _ ⟨MoreI.init _ _ _, pd_init tl, pd_init tr⟩) fun _ h => ⟨h.m, h.l, h.r⟩

end ShrincsGolfCandidate.S2769.Machine.Sr

end E1SrBatchPairs

section E1SrBatchNode

/-!
# Tree search, second phase at one node: the two statements for the walk over the tree (`SrWalk`)

* `TipStmt`: `m2_tip` (122) to `m2_next` (304) at a nonce node. `JoinStmt`: `m2_join` (137) to `m2_next` at a join below the root, after both children.
* `ListsStmt` (`mnum`, SrUse): `m2_lists` (271) to `m2_next`, for both kinds of nodes. I have not begun it, nor `TipStmt`. Ready to use: the blocks `u122` to `u136` and `u273` to
  `u303` in SrBatchUBlk, and the loops `fillES`, `ztS` in SrBatchLoop. `LinkSpecB` is in SrBatchNeed.
* `MoreStmt` (`pkek`, SrMore): `m2_join` (137) to `m2_full` (168). Proved there as `MoreStmtB`, with `st < 2 ^ 64`. Blocks `u137` to `u167` are in SrBatchUBlk; the steps of `MoreI` in SrBatch.
* The walk does the rest: `m2_down` (118 to 121) and `m2_next` (304 to 311).

**What `batchP` at a node needs besides `LazyAt` and `Even`** (so `BatchTop` in SrTop needs it too):
* `MarkZ`: `MS_MARK` is 0. `ms_search` does not clear it; every part leaves it 0, so it must be 0 before the search.
* `Lim`: a child list below depth 1 has room in `MS_HL` and `MS_MARK` (4,096), a complete list in `MS_HN` and `MS_ES`.
* `Pd` (SrBatchPairs): different index pairs. `top_pd` proves it for the result of the first phase.
* Cycles for clearing the usable buckets of node `i`: `3 * zW T i`. They depend on the match bits of `i` with its sibling, so a bound `W t` by the subtree alone is not enough.
-/

namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.Specs

/-! ### Predicates -/

/-- `MS_MARK` is clear. -/
def MarkZ (s : MachineState) : Prop := Wds s aMK 6144 fun _ => 0

/-- Limits of the work arrays. -/
structure Lim (T : Tab) : Prop where
  kid : ∀ i, T.Nd i → 4 ≤ i → T.room i ≤ 6144
  cap : ∀ i, T.Nd i → i < T.tip0 → T.cap i ≤ 11264

/-- Usable entries (the same as `UseAt` in SrTop). -/
def UseB (T : Tab) (s : MachineState) (i : Nat) (es : List PEnt) (us : List Nat) : Prop :=
  if i % 2 = 0 then Bkt 48 s (T.ub i) (T.eb i) us else Bkts 48 s (T.ub i) (T.eb i) (T.bt i) es us

/-- The same as `ChgW` in SrTop: only scratch memory, the work arrays and the nodes in `S` changed. -/
def ChgB (T : Tab) (S : Nat → Prop) (s t : MachineState) : Prop :=
  ∀ a < MEMORY_BYTES, ¬ Scr T a → ¬ (0x118000 ≤ a ∧ a < 0x190000 ∨ 0x58c000 ≤ a ∧ a < 0x5b8000) → (∀ j, 1 ≤ j → j < 2 * T.tip0 → S j → ¬ Own T j a) → t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a)

/-- The same as `Wr` in SrTop. -/
abbrev WrB (T : Tab) : List (Nat × Nat) := [(0x1000, 0x1060), (0x110000, srTabHi), (T.F + 112, T.F + 144)]

/-- Node `i` after its second phase: entries `es`, complete list of length `nF`, usable entries `us`; the parent has read `rd` entries. The lazy buckets are gone at nodes 2 and 3,
which have one table for both kinds. -/
structure NodeD (T : Tab) (s : MachineState) (i rd : Nat) (es : List PEnt) (nF : Nat) (us : List Nat) : Prop where
  cnt : s.getMem (BitVec.ofNat 64 (Tab.sa i)) = BitVec.ofNat 64 es.length
  full : s.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 nF
  room : es.length ≤ T.room i
  rdl : rd ≤ nF
  le : nF ≤ es.length
  ents : EntsAt s (T.eb i) es
  lt : ∀ j ∈ us, j < es.length
  nodup : us.Nodup
  use : UseB T s i es us
  nx : 4 ≤ i → ∀ j < es.length, rd ≤ j → fld 32 s (T.eb i) j = 0
  bk : 4 ≤ i → Bkts 32 s (T.lb i) (T.eb i) (T.bt i) es (List.range rd)

/-- `NodeL` without the `us` fields. -/
structure NodeK (T : Tab) (s : MachineState) (i rd : Nat) (es : List PEnt) : Prop where
  cnt : s.getMem (BitVec.ofNat 64 (Tab.sa i)) = BitVec.ofNat 64 es.length
  room : es.length ≤ T.room i
  le : rd ≤ es.length
  ents : EntsAt s (T.eb i) es
  nx : ∀ j < es.length, rd ≤ j → fld 32 s (T.eb i) j = 0
  bk : Bkts 32 s (T.lb i) (T.eb i) (T.bt i) es (List.range rd)

/-- After the second phase at `i`. `S`: nodes whose memory changed. -/
structure PostB (T : Tab) (b : Word) (i : Nat) (S : Nat → Prop) (s u : MachineState) (rd : Nat) (es : List PEnt) (nF : Nat) (us : List Nat) : Prop where
  env : Env T u
  regs : RegsPreserved allClob s u
  mem : MemEqOutside (WrB T) s u
  chg : ChgB T S s u
  pc : u.pc = ad b 304
  at_ : AtN T u i
  mark : MarkZ u
  node : NodeD T u i rd es nF us

/-! ### Own cycles -/

/-- For every entry made (hash and control). -/
abbrev cEnt : Nat := 136
/-- For every half-step (read and link, or only count). -/
abbrev cHlf : Nat := 154
/-- Buckets to clear. -/
def zW (T : Tab) (i : Nat) : Nat := if i % 2 = 0 then 1 else 2 ^ T.bt i
/-- `m2_lists` to `m2_next` with `m` entries and `u` used ones, without `3 * zW`. -/
def tailC (m u : Nat) : Nat := Nat.clog 2 m * (16 * m + 21) + 36 * m + 52 * u + 104
def wTip (R : Nat) : Nat := 4 * R + tailC R R + 20
/-- `n`: limit of the node; `a`: limit of both children. -/
def wJoin (n a : Nat) : Nat := 172 * a + 64 * n + tailC (2 * n) n + 120

/-- Parameterized `tailC` / `wTip` / `wJoin` for abstract `SortOps` cost `sC`. -/
def tailCOf (sC : Nat → Nat) (m u : Nat) : Nat := sC m + 52 * u + 101
def wTipOf (sC : Nat → Nat) (R : Nat) : Nat := 4 * R + tailCOf sC R R + 20
def wJoinOf (sC : Nat → Nat) (n a : Nat) : Nat := 172 * a + 64 * n + tailCOf sC (2 * n) n + 120

theorem tailCOf_std (m u : Nat) : tailCOf sCStd m u = tailC m u := by
  unfold tailCOf sCStd tailC; omega

theorem wTipOf_std (R : Nat) : wTipOf sCStd R = wTip R := by
  unfold wTipOf wTip; rw [tailCOf_std]

theorem wJoinOf_std (n a : Nat) : wJoinOf sCStd n a = wJoin n a := by
  unfold wJoinOf wJoin; rw [tailCOf_std]

/-! ### The statements -/

/-- **`m2_lists` to `m2_next`**: `MS_ES` holds the used entries `out`; those without a twin go to the usable buckets. -/
def ListsStmt (image : Image) (b : Word) : Prop :=
  ∀ (T : Tab) (i rd nF : Nat) (es : List PEnt) (out : List Nat) (s : MachineState), TabOK T → Lim T → Env T s → T.Nd i → s.pc = ad b 271 → AtS T s i es.length → MarkZ s →
    NodeL T s i rd es → s.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 nF → rd ≤ nF → nF ≤ es.length →
    s.getReg .x26 = BitVec.ofNat 64 out.length → Arr s aES out → out.Nodup → (∀ j ∈ out, j < es.length) → es.length ≤ 22528 → out.length ≤ 11264 →
    ∃ t, Run image s t (tailC es.length out.length + 3 * zW T i) ∧ PostB T b i (fun j => j = i) s t rd es nF (loneP es out)

/-- Ranges that `m2_more` writes. -/
abbrev MR (T : Tab) (i : Nat) : List (Nat × Nat) :=
  [(0x1000, 0x1060), (T.F + 112, T.F + 144), (Tab.sa i, Tab.sa i + 32), (T.eb i, T.eb i + 24 * T.room i), (T.eb (2 * i), T.eb (2 * i) + 24 * T.room (2 * i)),
    (T.lb (2 * i), T.lb (2 * i) + 8 * 2 ^ T.bt (2 * i)), (T.eb (2 * i + 1), T.eb (2 * i + 1) + 24 * T.room (2 * i + 1)), (T.lb (2 * i + 1), T.lb (2 * i + 1) + 8 * 2 ^ T.bt (2 * i + 1))]

/-- Not used, and false for `st ≥ 2 ^ 64`: `MoreStmtB` (SrMore) has the bound. **`m2_join` to `m2_full`**: the complete list `F` of node `i`. The children keep their values, indices and `us` fields. -/
def MoreStmt (image : Image) (b : Word) : Prop :=
  ∀ (T : Tab) (c : Ctx) (i k x rd : Nat) (l r : PSt) (nl nr : Nat) (es : List PEnt) (st : Nat) (q : List (Nat × Nat)) (s : MachineState),
    TabOK T → Env T s → T.Nd i → i < T.tip0 → IsAsk (c.ask k x 0) (T.hdJ i) T.x2 → s.pc = ad b 137 → AtN T s i →
    NodeL T s i rd es → s.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 st → WaitAt T s i st q → MoreI (T.cap i) nl nr es st q →
    s.getMem (BitVec.ofNat 64 (Tab.sa (2 * i) + 8)) = BitVec.ofNat 64 nl → s.getMem (BitVec.ofNat 64 (Tab.sa (2 * i + 1) + 8)) = BitVec.ofNat 64 nr → nl ≤ l.es.length → nr ≤ r.es.length →
    NodeK T s (2 * i) (min ((st + 1) / 2) nl) l.es → NodeK T s (2 * i + 1) (min (st / 2) nr) r.es →
    Amt image s (moreP c (T.bt (2 * i)) (T.cap i) k x l r (l.es.take nl) (r.es.take nr) (T.cap i + nl + nr) es st q) (cEnt * (T.cap i - es.length) + cHlf * (nl + nr - st) + 20) fun u F _ m =>
      u.pc = ad b 168 ∧ Env T u ∧ RegsPreserved allClob s u ∧ MemEqOutside (MR T i) s u ∧ AtS T u i F.length ∧ NodeL T u i rd F ∧ (∃ st' q', MoreI (T.cap i) nl nr F st' q') ∧
      F.length = es.length + m ∧ EntsAt u (T.eb (2 * i)) l.es ∧ SameF 48 s u (T.eb (2 * i)) l.es.length ∧ EntsAt u (T.eb (2 * i + 1)) r.es ∧ SameF 48 s u (T.eb (2 * i + 1)) r.es.length

/-- The calls at a join after both children: the rest of `batchP`. -/
def nodeP (c : Ctx) (b n k x : Nat) (l r : PSt) (nl nr : Nat) (ul ur : List Nat) (es : List PEnt) (s : Nat) (q : List (Nat × Nat)) : OracleComp HashSpec (List PEnt × Nat × List Nat) := do
  let F ← moreP c b n k x l r (l.es.take nl) (r.es.take nr) (n + nl + nr) es s q
  let (es', out) ← useP c k x l r F ((pairsP b l r ul ur).take n) F []
  pure (es', F.length, loneP es' out)

theorem batchP_join (c : Ctx) (b n k x s : Nat) (tl tr : Tr) (es : List PEnt) (l r : PSt) (q : List (Nat × Nat)) : batchP c (.join b n tl tr) k x (.join es l r s q) =
    (batchP c tl (k - 1) (2 * x) l >>= fun L => batchP c tr (k - 1) (2 * x + 1) r >>= fun R =>
      nodeP c b n k x L.1 R.1 L.2.1 R.2.1 L.2.2 R.2.2 es s q >>= fun y => pure (.join y.1 L.1 R.1 s q, y.2.1, y.2.2)) := by
  rw [batchP]; simp only [nodeP, bind_assoc, pure_bind]

/-- **A nonce node.** -/
def TipStmt (image : Image) (b : Word) : Prop :=
  ∀ (T : Tab) (c : Ctx) (i k x : Nat) (es : List PEnt) (s : MachineState), Signer.Plain c → T.tip0 ≤ 512 → TabOK T → Lim T → Env T s → T.Nd i → Fits T c (.tip T.R) i k x → s.pc = ad b 122 → AtN T s i → MarkZ s →
    NodeL T s i es.length es → es.length ≤ T.R →
    Amt image s (tipsP c k x (T.R - es.length) es) (cEnt * (T.R - es.length) + wTip T.R + 3 * zW T i) fun u es' _ m =>
      m = T.R - es.length ∧ es'.length = T.R ∧ PostB T b i (fun j => j = i) s u es.length es' T.R (loneP es' (List.range es'.length))

/-- **A join below the root**, when both children are done. `a`: limit of the children. The last line is for the parent: `m` calls, one for each new entry. -/
def JoinAt (image : Image) (b : Word) (T : Tab) : Prop :=
  ∀ (c : Ctx) (i k x a : Nat) (l r : PSt) (nl nr : Nat) (ul ur : List Nat) (es : List PEnt) (st : Nat) (q : List (Nat × Nat)) (s : MachineState),
    Signer.Plain c → T.tip0 ≤ 512 → TabOK T → Lim T → Env T s → T.Nd i → i < T.tip0 → IsAsk (c.ask k x 0) (T.hdJ i) T.x2 → s.pc = ad b 137 → AtN T s i → MarkZ s →
    NodeL T s i es.length es → s.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 st → WaitAt T s i st q → MoreI (T.cap i) nl nr es st q →
    NodeD T s (2 * i) (min ((st + 1) / 2) nl) l.es nl ul → NodeD T s (2 * i + 1) (min (st / 2) nr) r.es nr ur →
    nl ≤ a → nr ≤ a → l.es.length ≤ 2 * a → ul.length ≤ a → st < 2 ^ 64 →
    Amt image s (nodeP c (T.bt (2 * i)) (T.cap i) k x l r nl nr ul ur es st q)
      (cEnt * (2 * T.cap i - es.length) + cHlf * (nl + nr - st) + wJoin (T.cap i) a + 3 * zW T i) fun u y _ m =>
      PostB T b i (fun j => j = i ∨ j = 2 * i ∨ j = 2 * i + 1) s u es.length y.1 y.2.1 y.2.2 ∧ EntsAt u (T.eb (2 * i)) l.es ∧ EntsAt u (T.eb (2 * i + 1)) r.es ∧
      es.length ≤ y.2.1 ∧ y.2.1 ≤ T.cap i ∧ y.2.2.length ≤ T.cap i ∧ y.1.length = es.length + m ∧ y.1.length ≤ 2 * T.cap i

def JoinStmt (image : Image) (b : Word) : Prop := ∀ T, JoinAt image b T

def JoinStmtHT (image : Image) (b : Word) : Prop := ∀ T : Tab, T.few = false → JoinAt image b T

/-- **`m2_lists` to `m2_next`** parameterized by memory predicate `M`. -/
def ListsStmtM (M : MemPred) (image : Image) (b : Word) : Prop :=
  ∀ (T : Tab) (i rd nF : Nat) (es : List PEnt) (out : List Nat) (s : MachineState), TabOK T → TabM M T → Lim T → Env T s → T.Nd i → s.pc = ad b 271 → AtS T s i es.length → MarkZ s →
    NodeL T s i rd es → s.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 nF → rd ≤ nF → nF ≤ es.length →
    s.getReg .x26 = BitVec.ofNat 64 out.length → Arr s aES out → out.Nodup → (∀ j ∈ out, j < es.length) → es.length ≤ 22528 → out.length ≤ 11264 →
    ∃ t, RunM M image s t (tailC es.length out.length + 3 * zW T i) ∧ PostB T b i (fun j => j = i) s t rd es nF (loneP es out)

/-- **A nonce node**, parameterized by `I : SimImpl M` and sort cost `sC`. -/
def TipStmtI {M : MemPred} (I : SimImpl M) (image : Image) (b : Word) (dead : Prop := True) (sC : Nat → Nat := sCStd) : Prop :=
  ∀ (T : Tab) (c : Ctx) (i k x : Nat) (es : List PEnt) (s : MachineState), Signer.Plain c → T.tip0 ≤ 512 → TabOK T → TabM M T → (T.tip0 ≠ 412 → dead) → Lim T → Env T s → T.Nd i → Fits T c (.tip T.R) i k x → s.pc = ad b 122 → AtN T s i → MarkZ s →
    NodeL T s i es.length es → es.length ≤ T.R →
    AmtI I image s (tipsP c k x (T.R - es.length) es) (cEnt * (T.R - es.length) + wTipOf sC T.R + 3 * zW T i) fun u es' _ m =>
      m = T.R - es.length ∧ es'.length = T.R ∧ PostB T b i (fun j => j = i) s u es.length es' T.R (loneP es' (List.range es'.length))

theorem TipStmtI.toTipStmt {image : Image} {b : Word} (h : TipStmtI SimImpl.plain image b) : TipStmt image b :=
  fun T c i k x es s hp ht hT hL hE hi hF hpc ha hM hN hle => by
    have := h T c i k x es s hp ht hT (tabM_any T) (fun _ => trivial) hL hE hi hF hpc ha hM hN hle
    rwa [wTipOf_std] at this

theorem TipStmt.toI {image : Image} {b : Word} (h : TipStmt image b) : TipStmtI SimImpl.plain image b :=
  fun T c i k x es s hp ht hT _ _ hL hE hi hF hpc ha hM hN hle => by
    rw [wTipOf_std]
    exact h T c i k x es s hp ht hT hL hE hi hF hpc ha hM hN hle

/-- **A join below the root**, parameterized by `I : SimImpl M` and sort cost `sC`. -/
def JoinAtI {M : MemPred} (I : SimImpl M) (image : Image) (b : Word) (T : Tab) (sC : Nat → Nat := sCStd) : Prop :=
  ∀ (c : Ctx) (i k x a : Nat) (l r : PSt) (nl nr : Nat) (ul ur : List Nat) (es : List PEnt) (st : Nat) (q : List (Nat × Nat)) (s : MachineState),
    Signer.Plain c → T.tip0 ≤ 512 → TabOK T → TabM M T → Lim T → Env T s → T.Nd i → i < T.tip0 → IsAsk (c.ask k x 0) (T.hdJ i) T.x2 → s.pc = ad b 137 → AtN T s i → MarkZ s →
    NodeL T s i es.length es → s.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 st → WaitAt T s i st q → MoreI (T.cap i) nl nr es st q →
    NodeD T s (2 * i) (min ((st + 1) / 2) nl) l.es nl ul → NodeD T s (2 * i + 1) (min (st / 2) nr) r.es nr ur →
    nl ≤ a → nr ≤ a → l.es.length ≤ 2 * a → ul.length ≤ a → st < 2 ^ 64 →
    AmtI I image s (nodeP c (T.bt (2 * i)) (T.cap i) k x l r nl nr ul ur es st q)
      (cEnt * (2 * T.cap i - es.length) + cHlf * (nl + nr - st) + wJoinOf sC (T.cap i) a + 3 * zW T i) fun u y _ m =>
      PostB T b i (fun j => j = i ∨ j = 2 * i ∨ j = 2 * i + 1) s u es.length y.1 y.2.1 y.2.2 ∧ EntsAt u (T.eb (2 * i)) l.es ∧ EntsAt u (T.eb (2 * i + 1)) r.es ∧
      es.length ≤ y.2.1 ∧ y.2.1 ≤ T.cap i ∧ y.2.2.length ≤ T.cap i ∧ y.1.length = es.length + m ∧ y.1.length ≤ 2 * T.cap i

theorem JoinAtI.toJoinAt {image : Image} {b : Word} {T : Tab} (h : JoinAtI SimImpl.plain image b T) : JoinAt image b T :=
  fun c i k x a l r nl nr ul ur es st q s hp ht hT hL hE hi hlt hA hpc ha hM hN hst hW hMo hDl hDr h1 h2 h3 h4 h5 => by
    have := h c i k x a l r nl nr ul ur es st q s hp ht hT (tabM_any T) hL hE hi hlt hA hpc ha hM hN hst hW hMo hDl hDr h1 h2 h3 h4 h5
    rwa [wJoinOf_std] at this

theorem JoinAt.toI {image : Image} {b : Word} {T : Tab} (h : JoinAt image b T) : JoinAtI SimImpl.plain image b T :=
  fun c i k x a l r nl nr ul ur es st q s hp ht hT _ hL hE hi hlt hA hpc ha hM hN hst hW hMo hDl hDr h1 h2 h3 h4 h5 => by
    rw [wJoinOf_std]
    exact h c i k x a l r nl nr ul ur es st q s hp ht hT hL hE hi hlt hA hpc ha hM hN hst hW hMo hDl hDr h1 h2 h3 h4 h5

def JoinStmtI {M : MemPred} (I : SimImpl M) (image : Image) (b : Word) (sC : Nat → Nat := sCStd) : Prop := ∀ T, JoinAtI I image b T sC

def JoinStmtHTI {M : MemPred} (I : SimImpl M) (image : Image) (b : Word) (dead : Prop := True) (sC : Nat → Nat := sCStd) : Prop := ∀ T : Tab, T.few = false → (T.tip0 ≠ 412 → dead) → JoinAtI I image b T sC

end ShrincsGolfCandidate.S2769.Machine.Sr

end E1SrBatchNode

section E1SrBatchNeed

/-!
# Tree search: what the second phase needs from `ms_link` and `ms_read`

`LinkSpec` and `ReadSpec` (SrCall) do not cover two states of the second phase:
* a left node links its usable entries with mask 0 (`m2_mask`), so `LinkSpecB` has the number of bits `β` as a parameter. `LinkSpec` is the case `β = T.bt i`;
* `ms_read` works on children that are done: their `us` fields are the chains of usable entries, not 0 or a twin mark as `NodeL` says. `ReadSpecB` has `NodeK`, which is `NodeL`
  without `us`, and keeps the `us` fields.
-/

namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.Specs

theorem NodeL.k {T : Tab} {s : MachineState} {i rd : Nat} {es : List PEnt} (h : NodeL T s i rd es) : NodeK T s i rd es := ⟨h.cnt, h.room, h.le, h.ents, h.nx, h.bk⟩
theorem NodeD.k {T : Tab} {s : MachineState} {i rd nF : Nat} {es : List PEnt} {us : List Nat} (h : NodeD T s i rd es nF us) (hi : 4 ≤ i) : NodeK T s i rd es :=
  ⟨h.cnt, h.room, h.rdl.trans h.le, h.ents, h.nx hi, h.bk hi⟩

variable (image : Image) (b : Word) (T : Tab)

/-- **`ms_link`** with `β` bits. -/
def LinkSpecB : Prop := ∀ (s : MachineState) (i j f B β : Nat) (es : List PEnt) (L : List Nat), s.pc = ad b 434 → Env T s → T.Nd i → AtN T s i → β ≤ T.bt i →
  (f = 32 ∧ B = T.lb i ∧ s.getReg .x15 = T.bias i 4 ∨ f = 48 ∧ B = T.ub i ∧ s.getReg .x15 = T.bias i 7) → s.getReg .x14 = BitVec.ofNat 64 f →
  s.getReg .x13 = BitVec.ofNat 64 (T.eb i) → s.getReg .x31 = BitVec.ofNat 64 (2 ^ β - 1) → s.getReg .x10 = BitVec.ofNat 64 j →
  EntsAt s (T.eb i) es → es.length ≤ T.room i → j < es.length → (∀ k ∈ L, k < es.length) → L.Nodup → j ∉ L → fld f s (T.eb i) j = 0 → Bkts f s B (T.eb i) β es L →
  ∃ t, Run image s t 38 ∧ t.getReg .x30 = BitVec.ofNat 64 (8 * ((es.getD j default).v.toNat % 2 ^ β)) ∧ EntsAt t (T.eb i) es ∧ Bkts f t B (T.eb i) β es (L ++ [j]) ∧
    (∀ g, g = 32 ∨ g = 48 → g ≠ f → SameF g s t (T.eb i) es.length) ∧ (∀ k < es.length, k ∉ L → fld f t (T.eb i) k = fld f s (T.eb i) k) ∧
    Ret s t [.x5, .x6, .x7, .x10, .x28, .x29, .x30] [(B, B + 8 * 2 ^ β), (T.eb i, T.eb i + 24 * es.length)]

/-- **`ms_read`** for children in any phase. -/
def ReadSpecB : Prop := ∀ (s : MachineState) (i c d st j rd n : Nat) (es es' : List PEnt), s.pc = ad b 601 → Env T s → 1 ≤ i → i < T.tip0 → c = 2 * i + st % 2 → d = 2 * i + (st + 1) % 2 →
  AtN T s c → s.getReg .x10 = BitVec.ofNat 64 j → s.getMem (BitVec.ofNat 64 (Tab.sa i)) = BitVec.ofNat 64 n → s.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 st →
  NodeK T s c j es → j < es.length → NodeK T s d rd es' →
  ∃ t, Run image s t 109 ∧ AtS T t i n ∧ NodeK T t c (j + 1) es ∧ SameF 48 s t (T.eb c) es.length ∧ NodeK T t d rd es' ∧ t.getMem (BitVec.ofNat 64 (Tab.sa i)) = BitVec.ofNat 64 n ∧
    t.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 (st + 1) ∧
    WaitAt T t i (st + 1) ((inB (T.bt c) es' (List.range rd) ((es.getD j default).v.toNat % 2 ^ T.bt c)).map fun k => if st % 2 = 0 then (j, k) else (k, j)) ∧
    Ret s t [.x5, .x6, .x7, .x8, .x9, .x10, .x13, .x14, .x15, .x24, .x25, .x28, .x29, .x30, .x31]
      [(T.F + 112, T.F + 120), (T.F + 136, T.F + 144), (T.eb c, T.eb c + 24 * es.length), (T.lb c, T.lb c + 8 * 2 ^ T.bt c), (Tab.sa i + 8, Tab.sa i + 32)]

/-- **`ms_link`** with `β` bits and memory predicate `M`. -/
def LinkSpecBM (M : MemPred) : Prop := ∀ (s : MachineState) (i j f B β : Nat) (es : List PEnt) (L : List Nat), s.pc = ad b 434 → Env T s → T.Nd i → AtN T s i → β ≤ T.bt i →
  (f = 32 ∧ B = T.lb i ∧ s.getReg .x15 = T.bias i 4 ∨ f = 48 ∧ B = T.ub i ∧ s.getReg .x15 = T.bias i 7) → s.getReg .x14 = BitVec.ofNat 64 f →
  s.getReg .x13 = BitVec.ofNat 64 (T.eb i) → s.getReg .x31 = BitVec.ofNat 64 (2 ^ β - 1) → s.getReg .x10 = BitVec.ofNat 64 j →
  EntsAt s (T.eb i) es → es.length ≤ T.room i → j < es.length → (∀ k ∈ L, k < es.length) → L.Nodup → j ∉ L → fld f s (T.eb i) j = 0 → Bkts f s B (T.eb i) β es L →
  ∃ t, RunM M image s t 38 ∧ t.getReg .x30 = BitVec.ofNat 64 (8 * ((es.getD j default).v.toNat % 2 ^ β)) ∧ EntsAt t (T.eb i) es ∧ Bkts f t B (T.eb i) β es (L ++ [j]) ∧
    (∀ g, g = 32 ∨ g = 48 → g ≠ f → SameF g s t (T.eb i) es.length) ∧ (∀ k < es.length, k ∉ L → fld f t (T.eb i) k = fld f s (T.eb i) k) ∧
    Ret s t [.x5, .x6, .x7, .x10, .x28, .x29, .x30] [(B, B + 8 * 2 ^ β), (T.eb i, T.eb i + 24 * es.length)]

theorem LinkSpecBM.toLinkSpecB {M : MemPred} {image : Image} {b : Word} {T : Tab}
    (h : LinkSpecBM image b T M) : LinkSpecB image b T := by
  intro s i j f B β es L hpc hE hi ha hb hf h14 h13 h31 h10 he hr hj hL hnd hni hfl hbk
  obtain ⟨t, hrun, rest⟩ := h s i j f B β es L hpc hE hi ha hb hf h14 h13 h31 h10 he hr hj hL hnd hni hfl hbk
  exact ⟨t, hrun.toRun, rest⟩

/-- **`ms_read`** for children in any phase, with memory predicate `M`. -/
def ReadSpecBM (M : MemPred) : Prop := ∀ (s : MachineState) (i c d st j rd n : Nat) (es es' : List PEnt), s.pc = ad b 601 → Env T s → 1 ≤ i → i < T.tip0 → c = 2 * i + st % 2 → d = 2 * i + (st + 1) % 2 →
  AtN T s c → s.getReg .x10 = BitVec.ofNat 64 j → s.getMem (BitVec.ofNat 64 (Tab.sa i)) = BitVec.ofNat 64 n → s.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 st →
  NodeK T s c j es → j < es.length → NodeK T s d rd es' →
  ∃ t, RunM M image s t 109 ∧ AtS T t i n ∧ NodeK T t c (j + 1) es ∧ SameF 48 s t (T.eb c) es.length ∧ NodeK T t d rd es' ∧ t.getMem (BitVec.ofNat 64 (Tab.sa i)) = BitVec.ofNat 64 n ∧
    t.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 (st + 1) ∧
    WaitAt T t i (st + 1) ((inB (T.bt c) es' (List.range rd) ((es.getD j default).v.toNat % 2 ^ T.bt c)).map fun k => if st % 2 = 0 then (j, k) else (k, j)) ∧
    Ret s t [.x5, .x6, .x7, .x8, .x9, .x10, .x13, .x14, .x15, .x24, .x25, .x28, .x29, .x30, .x31]
      [(T.F + 112, T.F + 120), (T.F + 136, T.F + 144), (T.eb c, T.eb c + 24 * es.length), (T.lb c, T.lb c + 8 * 2 ^ T.bt c), (Tab.sa i + 8, Tab.sa i + 32)]

theorem ReadSpecBM.toReadSpecB {M : MemPred} {image : Image} {b : Word} {T : Tab}
    (h : ReadSpecBM image b T M) : ReadSpecB image b T := by
  intro s i c d st j rd n es es' hpc hE h1 hlt hc hd ha h10 hn hst hKc hj hKd
  obtain ⟨t, hrun, rest⟩ := h s i c d st j rd n es es' hpc hE h1 hlt hc hd ha h10 hn hst hKc hj hKd
  exact ⟨t, hrun.toRun, rest⟩

end ShrincsGolfCandidate.S2769.Machine.Sr

end E1SrBatchNeed

/-! ### Shared short-row tests in the batch and lazy walks -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr.Row

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

variable {M : MemPred} {image : Image} {b : Word} {dead : Prop}

private theorem fixSub {base w off len : Nat}
    (h : CodeAt image (ad b base) ((CODE_ms_fix.drop base).take w))
    (hle : base ≤ off) (hbd : off - base + len ≤ ((CODE_ms_fix.drop base).take w).length) :
    CodeAt image (ad b off) ((CODE_ms_fix.drop off).take len) := by
  have hs := CodeAt.sub h (off - base) len hbd
  change CodeAt image (ad (ad b base) (off - base)) _ at hs
  rw [adAdd, show base + (off - base) = off by omega] at hs
  have heq : (((CODE_ms_fix.drop base).take w).drop (off - base)).take len = (CODE_ms_fix.drop off).take len := by
    rw [List.drop_take, List.drop_drop, show base + (off - base) = off by omega, List.take_take]
    congr 1; simp [List.length_take, List.length_drop] at hbd; omega
  rwa [heq] at hs

private theorem fixRet {base w idx : Nat}
    (h : CodeAt image (ad b base) ((CODE_ms_fix.drop base).take w))
    (hle : base ≤ idx) (hw : ((CODE_ms_fix.drop base).take w)[idx - base]? = some 0x00008067#32)
    (s : MachineState) (hp : s.pc = ad b idx) :
    MSteps M image s 1 1 (s.setPC (s.getReg .x1 &&& ~~~1#64)) :=
  MSteps.of_ret h (idx - base) hw s (by
    rw [hp]; change ad b idx = ad (ad b base) (idx - base); rw [adAdd, show base + (idx - base) = idx by omega])

private theorem fixRet7 {base w idx : Nat}
    (h : CodeAt image (ad b base) ((CODE_ms_fix.drop base).take w))
    (hle : base ≤ idx) (hw : ((CODE_ms_fix.drop base).take w)[idx - base]? = some 0x00038067#32)
    (s : MachineState) (hp : s.pc = ad b idx) :
    MSteps M image s 1 1 (s.setPC (s.getReg .x7 &&& ~~~1#64)) := by
  have hf : fetch image s = some (.base (.JALR .x0 .x7 0#12)) := by
    rw [CodeAt.fetch_at h (idx - base) _ hw s (by
      rw [hp]; change ad b idx = ad (ad b base) (idx - base); rw [adAdd, show base + (idx - base) = idx by omega])]; rfl
  have hs : ordinaryStep s (.base (.JALR .x0 .x7 0#12)) =
      some (s.setPC (s.getReg .x7 &&& ~~~1#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, signExtend12]
  exact MSteps.step hf hs (by simp [MInstr, memAccess]) (MSteps.refl _)

/-- The two branch tests use unsigned subtraction, including at the first node. -/
def Test (M : MemPred) (image : Image) (b : Word) (p q : Nat) (r : Reg) (tip lo hi : Nat) (dead : Prop := True) : Prop :=
  ∀ s : MachineState, s.pc = ad b p → ((s.getReg .x20).toNat ≠ 412 → dead) → ∃ t,
    RunM M image s t 5 ∧ RegsPreserved [r] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
    t.pc = ad b (if (s.getReg .x20).toNat = tip ∧ lo ≤ (s.getReg .x8).toNat ∧ (s.getReg .x8).toNat < hi then p + 5 else q)

private theorem eqZero (x : Word) (n : Nat) (hn : 0 < n) (hu : n < 2048) :
    (x + BitVec.ofNat 64 (2^64 - n) != 0#64) = true ↔ ¬x.toNat = n := by
  rw [cN, ← BitVec.toNat_inj, BitVec.toNat_add, BitVec.toNat_ofNat, show (0#64).toNat = 0 from rfl, Nat.mod_eq_of_lt (by omega : 2^64-n < 2^64)]
  have := x.isLt
  omega

private theorem cmpZero (x : Word) (lo hi : Nat) (hl : 0 < lo) (hm : lo < hi) (hu : hi < 2048) :
    CmpOp.eq.eval (BinOp.sltu.eval (BinOp.add.eval x (BitVec.ofNat 64 (2^64 - lo))) (BitVec.ofNat 64 (hi-lo))) 0#64 = true ↔
      ¬ (lo ≤ x.toNat ∧ x.toNat < hi) := by
  simp only [CmpOp.eval, BinOp.eval, cE, cU, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : 2^64-lo < 2^64), Nat.mod_eq_of_lt (by omega : hi-lo < 2^64)]
  have := x.isLt
  have hh : hi-lo + lo = hi := by omega
  have hn : 2^64-lo + lo = 18446744073709551616 := by omega
  have hu' : x.toNat < 18446744073709551616 := x.isLt
  have he : (x.toNat + (2^64-lo)) % 2^64 = if x.toNat < lo then x.toNat + (2^64-lo) else x.toNat - lo := by
    split <;> omega
  rw [he]
  split_ifs <;> simp <;> omega

private theorem twoTests {p q : Nat} {r : Reg} {tip lo hi : Nat} (hr : Reg.x8 ≠ r)
    (first : ∀ s : MachineState, s.pc = ad b p → ∃ t,
      StpM M image b 2 (if (s.getReg .x20).toNat = tip then p+2 else q) [r] s t ∧ ∀ a, t.getMem a = s.getMem a)
    (second : (tip ≠ 412 → dead) → ∀ s : MachineState, s.pc = ad b (p+2) → ∃ t,
      StpM M image b 3 (if lo ≤ (s.getReg .x8).toNat ∧ (s.getReg .x8).toNat < hi then p+5 else q) [r] s t ∧ ∀ a, t.getMem a = s.getMem a) :
    Test M image b p q r tip lo hi dead := by
  intro s hp hdead
  obtain ⟨u, h, m⟩ := first s hp
  by_cases e : (s.getReg .x20).toNat = tip
  · obtain ⟨t, k, n⟩ := second (fun hne => hdead (by omega)) u (h.pc.trans (by rw [if_pos e]))
    refine ⟨t, ⟨5,5,le_rfl,le_rfl,h.run.trans k.run⟩, h.regs.trans k.regs (fun _ x => x) (fun _ x => x),
      fun a => (n a).trans (m a), ?_⟩
    rw [k.pc, h.regs _ (by simpa using hr)]
    simp only [e, true_and]
  · exact ⟨u, ⟨2,2,le_rfl,by decide,h.run⟩, h.regs, m, by simp only [h.pc, e, false_and, if_false]⟩


/-- Result of a row accessor. Its only possible read is a word from x9. -/
def Load (M : MemPred) (image : Image) (b : Word) (p : Nat) (r : Reg) (off k : Nat) (f : Nat → Nat → Word → Word) (dead : Prop := True) : Prop :=
  ∀ s : MachineState, s.pc = ad b p → OkM M (s.getReg .x9 + BitVec.ofNat 64 off) → ((s.getReg .x20).toNat ≠ 412 → dead) → ∃ t,
    RunM M image s t k ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved [r] s t ∧
    (∀ a, t.getMem a = s.getMem a) ∧ t.getReg r =
      f (s.getReg .x20).toNat (s.getReg .x8).toNat (s.getMem (s.getReg .x9 + BitVec.ofNat 64 off))

def choose (tip lo hi : Nat) (v : Word) (f : Nat → Nat → Word → Word) (n i : Nat) (w : Word) : Word :=
  if n = tip ∧ lo ≤ i ∧ i < hi then v else f n i w

theorem Test.branch {p q : Nat} {r : Reg} {tip lo hi off k : Nat} {v : Word} {f : Nat → Nat → Word → Word}
    (h : Test M image b p q r tip lo hi dead) (hr : r ≠ .x1 ∧ r ≠ .x9 ∧ r ≠ .x20 ∧ r ≠ .x8)
    (yes : (tip ≠ 412 → dead) → Load M image b (p+5) r off 2 (fun _ _ _ => v) True)
    (no : Load M image b q r off k f dead) (hk : 2 ≤ k) :
    Load M image b p r off (5+k) (choose tip lo hi v f) dead := by
  intro s hp hm hdead
  obtain ⟨u, ⟨a,c,ac,ck,h1⟩, r1, m1, pc⟩ := h s hp hdead
  have ra := r1 .x1 (by simp [Ne.symm hr.1])
  have r9 := r1 .x9 (by simp [Ne.symm hr.2.1])
  have r20 := r1 .x20 (by simp [Ne.symm hr.2.2.1])
  have r8 := r1 .x8 (by simp [Ne.symm hr.2.2.2])
  have ok : OkM M (u.getReg .x9 + BitVec.ofNat 64 off) := by rwa [r9]
  have hd_u : (u.getReg .x20).toNat ≠ 412 → dead := by rwa [r20]
  unfold choose
  split_ifs at pc ⊢ with e
  · obtain ⟨t, ⟨d,g,dg,gk,h2⟩, pt, r2, m2, v2⟩ := yes (fun hne => hdead (by omega)) u pc ok (fun _ => trivial)
    exact ⟨t, ⟨a+d,c+g,by omega,by omega,h1.trans h2⟩, by rw [pt, ra],
      r1.trans r2 (fun _ x => x) (fun _ x => x), fun z => (m2 z).trans (m1 z), v2⟩
  · obtain ⟨t, ⟨d,g,dg,gk,h2⟩, pt, r2, m2, v2⟩ := no u pc ok hd_u
    exact ⟨t, ⟨a+d,c+g,by omega,by omega,h1.trans h2⟩, by rw [pt, ra],
      r1.trans r2 (fun _ x => x) (fun _ x => x), fun z => (m2 z).trans (m1 z), by rw [v2, r20, r8, m1, r9]⟩

macro "proveRowTestLive" sl:ident fst:ident fr:ident snd:ident sr:ident p:num mid:num tip:num lo:num hi:num : tactic => `(tactic| (
  apply twoTests (by decide)
  · intro s hp
    refine ⟨_, ⟨symRun_msteps_reloc $fst rfl (fixSub $sl (by decide) (by decide)) s hp trivial, ?_, SymState.regsPreserved rfl s _⟩, SymState.memEq_of_nil rfl s _⟩
    rw [SymState.toState_pc]
    dsimp only [$fr:ident, E.eval]
    exact pcF (eqZero _ $tip (by decide) (by decide)) rfl rfl
  · intro _ s hp
    refine ⟨_, ⟨symRun_msteps_reloc $snd rfl (fixSub $sl (by decide) (by decide)) s hp trivial, ?_, SymState.regsPreserved rfl s _⟩, SymState.memEq_of_nil rfl s _⟩
    rw [SymState.toState_pc]
    dsimp only [$sr:ident, E.eval]
    exact pcF (cmpZero (s.getReg .x8) $lo $hi (by decide) (by decide) (by decide)) rfl rfl))

macro "proveRowTestDead" sl1:ident sl2:ident fst:ident fr:ident snd:ident sr:ident p:num mid:num tip:num lo:num hi:num : tactic => `(tactic| (
  apply twoTests (by decide)
  · intro s hp
    refine ⟨_, ⟨symRun_msteps_reloc $fst rfl (fixSub $sl1 (by decide) (by decide)) s hp trivial, ?_, SymState.regsPreserved rfl s _⟩, SymState.memEq_of_nil rfl s _⟩
    rw [SymState.toState_pc]
    dsimp only [$fr:ident, E.eval]
    exact pcF (eqZero _ $tip (by decide) (by decide)) rfl rfl
  · intro hdead s hp
    have hd : dead := hdead (by decide)
    refine ⟨_, ⟨symRun_msteps_reloc $snd rfl (fixSub ($sl2 hd) (by decide) (by decide)) s hp trivial, ?_, SymState.regsPreserved rfl s _⟩, SymState.memEq_of_nil rfl s _⟩
    rw [SymState.toState_pc]
    dsimp only [$sr:ident, E.eval]
    exact pcF (cmpZero (s.getReg .x8) $lo $hi (by decide) (by decide) (by decide)) rfl rfl))

macro "proveRowLoadLive" b:ident sl:ident run:ident res:ident p:num last:num : tactic => `(tactic| (
  intro s hp hm _
  have st := symRun_msteps_reloc (M := M) $run rfl (fixSub $sl (by decide) (by decide)) s hp (by
    first | exact trivial | simp only [Result.obligsM, $res:ident, Oblig.allM, Oblig.holdsM, Addr.eval, E.eval]; exact hm)
  have ep : (Result.pc $res).eval s + (ad $b $p - 0x1000#64) = ad $b $last := by
    dsimp only [$res:ident, E.eval]
    exact bv_reloc_off _ _ _ _ rfl
  refine ⟨_, ⟨2,2,le_rfl,le_rfl,st.trans (fixRet $sl (by decide) rfl _ ep)⟩, rfl,
    SymState.regsPreserved rfl s _, fun _ => rfl, rfl⟩))

macro "proveRowLoadYesLive" b:ident sl:ident run:ident res:ident p:num last:num : tactic => `(tactic| (
  intro _ s hp hm _
  have st := symRun_msteps_reloc (M := M) $run rfl (fixSub $sl (by decide) (by decide)) s hp (by
    first | exact trivial | simp only [Result.obligsM, $res:ident, Oblig.allM, Oblig.holdsM, Addr.eval, E.eval]; exact hm)
  have ep : (Result.pc $res).eval s + (ad $b $p - 0x1000#64) = ad $b $last := by
    dsimp only [$res:ident, E.eval]
    exact bv_reloc_off _ _ _ _ rfl
  refine ⟨_, ⟨2,2,le_rfl,le_rfl,st.trans (fixRet $sl (by decide) rfl _ ep)⟩, rfl,
    SymState.regsPreserved rfl s _, fun _ => rfl, rfl⟩))

macro "proveRowLoadYesDead" b:ident sl:ident run:ident res:ident p:num last:num : tactic => `(tactic| (
  intro hdead s hp hm _
  have hd : dead := hdead (by decide)
  have st := symRun_msteps_reloc (M := M) $run rfl (fixSub ($sl hd) (by decide) (by decide)) s hp (by
    first | exact trivial | simp only [Result.obligsM, $res:ident, Oblig.allM, Oblig.holdsM, Addr.eval, E.eval]; exact hm)
  have ep : (Result.pc $res).eval s + (ad $b $p - 0x1000#64) = ad $b $last := by
    dsimp only [$res:ident, E.eval]
    exact bv_reloc_off _ _ _ _ rfl
  refine ⟨_, ⟨2,2,le_rfl,le_rfl,st.trans (fixRet ($sl hd) (by decide) rfl _ ep)⟩, rfl,
    SymState.regsPreserved rfl s _, fun _ => rfl, rfl⟩))

shrincs_block first6 := symRun {} ((CODE_ms_fix.drop 6).take 2) 0x1000#64 2
shrincs_block next6 := symRun {} ((CODE_ms_fix.drop 8).take 3) 0x1000#64 3
theorem test6 (hc : FixCold image b dead) : Test M image b 6 13 .x6 412 206 256 dead := by
  proveRowTestLive hc.c4 first6 first6.res next6 next6.res 6 8 412 206 256

shrincs_block first13 := symRun {} ((CODE_ms_fix.drop 13).take 2) 0x1000#64 2
shrincs_block next13 := symRun {} ((CODE_ms_fix.drop 15).take 3) 0x1000#64 3
theorem test13 (hc : FixCold image b dead) : Test M image b 13 20 .x6 992 496 512 dead := by
  proveRowTestDead hc.c4 hc.c15 first13 first13.res next13 next13.res 13 15 992 496 512

shrincs_block rd11 := symRun {} ((CODE_ms_fix.drop 11).take 1) 0x1000#64 1
shrincs_block rd18 := symRun {} ((CODE_ms_fix.drop 18).take 1) 0x1000#64 1
shrincs_block rd20 := symRun {} ((CODE_ms_fix.drop 20).take 1) 0x1000#64 1
theorem cap6 (hc : FixCold image b dead) :
    Load M image b 6 .x6 16 12 (choose 412 206 256 12 (choose 992 496 512 9 (fun _ _ w => w))) dead := by
  refine (test6 hc).branch (k := 7) (by decide) ?_ ?_ (by decide)
  · proveRowLoadYesLive b hc.c4 rd11 rd11.res 11 12
  refine (test13 hc).branch (k := 2) (by decide) ?_ ?_ le_rfl
  · proveRowLoadYesDead b hc.c15 rd18 rd18.res 18 19
  · proveRowLoadLive b hc.c20 rd20 rd20.res 20 21

shrincs_block first22 := symRun {} ((CODE_ms_fix.drop 22).take 2) 0x1000#64 2
shrincs_block next22 := symRun {} ((CODE_ms_fix.drop 24).take 3) 0x1000#64 3
theorem test22 (hc : FixCold image b dead) : Test M image b 22 29 .x5 412 206 256 dead := by
  proveRowTestLive hc.c20 first22 first22.res next22 next22.res 22 24 412 206 256

shrincs_block first29 := symRun {} ((CODE_ms_fix.drop 29).take 2) 0x1000#64 2
shrincs_block next29 := symRun {} ((CODE_ms_fix.drop 31).take 3) 0x1000#64 3
theorem test29 (hc : FixCold image b dead) : Test M image b 29 36 .x5 992 496 512 dead := by
  proveRowTestDead hc.c20 hc.c31 first29 first29.res next29 next29.res 29 31 992 496 512

shrincs_block rd27 := symRun {} ((CODE_ms_fix.drop 27).take 1) 0x1000#64 1
shrincs_block rd34 := symRun {} ((CODE_ms_fix.drop 34).take 1) 0x1000#64 1
shrincs_block rd36 := symRun {} ((CODE_ms_fix.drop 36).take 1) 0x1000#64 1
theorem cap5 (hc : FixCold image b dead) :
    Load M image b 22 .x5 16 12 (choose 412 206 256 12 (choose 992 496 512 9 (fun _ _ w => w))) dead := by
  refine (test22 hc).branch (k := 7) (by decide) ?_ ?_ (by decide)
  · proveRowLoadYesLive b hc.c20 rd27 rd27.res 27 28
  refine (test29 hc).branch (k := 2) (by decide) ?_ ?_ le_rfl
  · proveRowLoadYesDead b hc.c31 rd34 rd34.res 34 35
  · proveRowLoadLive b hc.c36 rd36 rd36.res 36 37

shrincs_block first38 := symRun {} ((CODE_ms_fix.drop 38).take 2) 0x1000#64 2
shrincs_block next38 := symRun {} ((CODE_ms_fix.drop 40).take 3) 0x1000#64 3
theorem test38 (hc : FixCold image b dead) : Test M image b 38 45 .x31 412 206 256 dead := by
  proveRowTestLive hc.c36 first38 first38.res next38 next38.res 38 40 412 206 256

shrincs_block first45 := symRun {} ((CODE_ms_fix.drop 45).take 2) 0x1000#64 2
shrincs_block next45 := symRun {} ((CODE_ms_fix.drop 47).take 3) 0x1000#64 3
theorem test45 (hc : FixCold image b dead) : Test M image b 45 52 .x31 992 496 512 dead := by
  proveRowTestDead hc.c36 hc.c47 first45 first45.res next45 next45.res 45 47 992 496 512

shrincs_block rd43 := symRun {} ((CODE_ms_fix.drop 43).take 1) 0x1000#64 1
shrincs_block rd50 := symRun {} ((CODE_ms_fix.drop 50).take 1) 0x1000#64 1
shrincs_block rd52 := symRun {} ((CODE_ms_fix.drop 52).take 1) 0x1000#64 1
theorem mask (hc : FixCold image b dead) :
    Load M image b 38 .x31 24 12 (choose 412 206 256 0 (choose 992 496 512 0 (fun _ _ w => w))) dead := by
  refine (test38 hc).branch (k := 7) (by decide) ?_ ?_ (by decide)
  · proveRowLoadYesLive b hc.c36 rd43 rd43.res 43 44
  refine (test45 hc).branch (k := 2) (by decide) ?_ ?_ le_rfl
  · proveRowLoadYesDead b hc.c47 rd50 rd50.res 50 51
  · proveRowLoadLive b hc.c52 rd52 rd52.res 52 53

shrincs_block first54 := symRun {} ((CODE_ms_fix.drop 54).take 2) 0x1000#64 2
shrincs_block next54 := symRun {} ((CODE_ms_fix.drop 56).take 3) 0x1000#64 3
theorem test54 (hc : FixCold image b dead) : Test M image b 54 61 .x31 412 103 128 dead := by
  proveRowTestLive hc.c52 first54 first54.res next54 next54.res 54 56 412 103 128

shrincs_block first61 := symRun {} ((CODE_ms_fix.drop 61).take 2) 0x1000#64 2
shrincs_block next61 := symRun {} ((CODE_ms_fix.drop 63).take 3) 0x1000#64 3
theorem test61 (hc : FixCold image b dead) : Test M image b 61 68 .x31 992 248 256 dead := by
  proveRowTestDead hc.c52 hc.c63 first61 first61.res next61 next61.res 61 63 992 248 256

shrincs_block rd59 := symRun {} ((CODE_ms_fix.drop 59).take 1) 0x1000#64 1
shrincs_block rd66 := symRun {} ((CODE_ms_fix.drop 66).take 1) 0x1000#64 1
shrincs_block rd68 := symRun {} ((CODE_ms_fix.drop 68).take 1) 0x1000#64 1
theorem childMask (hc : FixCold image b dead) :
    Load M image b 54 .x31 88 12 (choose 412 103 128 0 (choose 992 248 256 0 (fun _ _ w => w))) dead := by
  refine (test54 hc).branch (k := 7) (by decide) ?_ ?_ (by decide)
  · proveRowLoadYesLive b hc.c52 rd59 rd59.res 59 60
  refine (test61 hc).branch (k := 2) (by decide) ?_ ?_ le_rfl
  · proveRowLoadYesDead b hc.c63 rd66 rd66.res 66 67
  · proveRowLoadLive b hc.c68 rd68 rd68.res 68 69

shrincs_block first70 := symRun {} ((CODE_ms_fix.drop 70).take 2) 0x1000#64 2
shrincs_block next70 := symRun {} ((CODE_ms_fix.drop 72).take 3) 0x1000#64 3
theorem test70 (hc : FixCold image b dead) : Test M image b 70 77 .x6 412 206 256 True := by
  proveRowTestLive hc.c68 first70 first70.res next70 next70.res 70 72 412 206 256

shrincs_block first79 := symRun {} ((CODE_ms_fix.drop 79).take 2) 0x1000#64 2
shrincs_block next79 := symRun {} ((CODE_ms_fix.drop 81).take 3) 0x1000#64 3
theorem test79 (hc : FixCold image b dead) : Test M image b 79 89 .x6 412 206 256 True := by
  proveRowTestLive hc.c68 first79 first79.res next79 next79.res 79 81 412 206 256

shrincs_block first91 := symRun {} ((CODE_ms_fix.drop 91).take 2) 0x1000#64 2
shrincs_block next91 := symRun {} ((CODE_ms_fix.drop 93).take 3) 0x1000#64 3
theorem test91 (hc : FixCold image b dead) : Test M image b 91 101 .x15 412 206 256 True := by
  proveRowTestLive hc.c68 first91 first91.res next91 next91.res 91 93 412 206 256

shrincs_block first103 := symRun {} ((CODE_ms_fix.drop 103).take 2) 0x1000#64 2
shrincs_block next103 := symRun {} ((CODE_ms_fix.drop 105).take 3) 0x1000#64 3
theorem test103 (hc : FixCold image b dead) : Test M image b 103 113 .x15 412 206 256 True := by
  proveRowTestLive hc.c68 first103 first103.res next103 next103.res 103 105 412 206 256

shrincs_block first115 := symRun {} ((CODE_ms_fix.drop 115).take 2) 0x1000#64 2
shrincs_block next115 := symRun {} ((CODE_ms_fix.drop 117).take 3) 0x1000#64 3
theorem test115 (hc : FixCold image b dead) : Test M image b 115 126 .x6 412 103 128 True := by
  proveRowTestLive hc.c68 first115 first115.res next115 next115.res 115 117 412 103 128


/-- Bias plus 120·206 replaces the old bias when the shift changes from 7 to 3. -/
def Bias (M : MemPred) (image : Image) (b : Word) (p : Nat) (r : Reg) (off : Word) : Prop :=
  ∀ s : MachineState, s.pc = ad b p → OkM M (s.getReg .x9 + off) → ∃ t,
    RunM M image s t 10 ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved [r, .x28] s t ∧
    (∀ a, t.getMem a = s.getMem a) ∧ t.getReg r =
      (if (s.getReg .x20).toNat = 412 ∧ 206 ≤ (s.getReg .x8).toNat ∧ (s.getReg .x8).toNat < 256 then 24720#64 else 0#64)
        + s.getMem (s.getReg .x9 + off)

shrincs_block rd75 := symRun {} ((CODE_ms_fix.drop 75).take 1) 0x1000#64 1
shrincs_block rd77 := symRun {} ((CODE_ms_fix.drop 77).take 1) 0x1000#64 1
theorem shift (hc : FixCold image b dead) (s : MachineState) (hp : s.pc = ad b 70) (hm : OkM M (s.getReg .x9 + 40#64)) :
    ∃ t, RunM M image s t 7 ∧ t.pc = s.getReg .x7 &&& ~~~1#64 ∧ RegsPreserved [.x6] s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧ t.getReg .x6 =
        if (s.getReg .x20).toNat = 412 ∧ 206 ≤ (s.getReg .x8).toNat ∧ (s.getReg .x8).toNat < 256 then 3#64
        else s.getMem (s.getReg .x9 + 40#64) := by
  obtain ⟨u, ⟨a,c,ac,ck,h⟩, k, m, pc⟩ := test70 (M := M) hc s hp (fun _ => trivial)
  have ra := k .x7 (by decide)
  have r9 := k .x9 (by decide)
  split_ifs at pc ⊢
  · have st := symRun_msteps_reloc (M := M) rd75 rfl (fixSub hc.c68 (by decide) (by decide)) u pc (trivial)
    have ep : rd75.res.pc.eval u + (ad b 75 - 0x1000#64) = ad b 76 := by
      dsimp only [rd75.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
    refine ⟨_, ⟨a+2,c+2,by omega,by omega,h.trans (st.trans (fixRet7 hc.c68 (by decide) rfl _ ep))⟩,
      by rw [← ra]; rfl, k.trans (SymState.regsPreserved (clob := [.x6]) rfl u _) (by decide) (fun _ z => z), fun w => m w, rfl⟩
  · have st := symRun_msteps_reloc (M := M) rd77 rfl (fixSub hc.c68 (by decide) (by decide)) u pc (by
      simp only [Result.obligsM, rd77.res, Oblig.allM, Oblig.holdsM, Addr.eval, E.eval, r9]; exact hm)
    have ep : rd77.res.pc.eval u + (ad b 77 - 0x1000#64) = ad b 78 := by
      dsimp only [rd77.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
    refine ⟨_, ⟨a+2,c+2,by omega,by omega,h.trans (st.trans (fixRet7 hc.c68 (by decide) rfl _ ep))⟩,
      by rw [← ra]; rfl, k.trans (SymState.regsPreserved (clob := [.x6]) rfl u _) (by decide) (fun _ z => z), fun w => m w, by rw [← r9, ← m]; rfl⟩

shrincs_block rd84 := symRun {} ((CODE_ms_fix.drop 84).take 4) 0x1000#64 4
shrincs_block rd89 := symRun {} ((CODE_ms_fix.drop 89).take 1) 0x1000#64 1
theorem ub6 (hc : FixCold image b dead) : Bias M image b 79 .x6 56#64 := by
  intro s hp hm
  obtain ⟨u, ⟨a,c,ac,ck,h⟩, k, m, pc⟩ := test79 (M := M) hc s hp (fun _ => trivial)
  have ra := k .x1 (by decide)
  have r9 := k .x9 (by decide)
  split_ifs at pc ⊢
  · have st := symRun_msteps_reloc (M := M) rd84 rfl (fixSub hc.c68 (by decide) (by decide)) u pc (by
      simp only [Result.obligsM, rd84.res, Oblig.allM, Oblig.holdsM, Addr.eval, E.eval, r9]; exact hm)
    have ep : rd84.res.pc.eval u + (ad b 84 - 0x1000#64) = ad b 88 := by
      dsimp only [rd84.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
    refine ⟨_, ⟨a+5,c+5,by omega,by omega,h.trans (st.trans (fixRet hc.c68 (by decide) rfl _ ep))⟩,
      by rw [← ra]; rfl, k.trans (SymState.regsPreserved (clob := [.x6, .x28]) rfl u _) (by decide) (fun _ z => z), fun w => m w, by rw [← r9, ← m, BitVec.add_comm 24720#64]; rfl⟩
  · have st := symRun_msteps_reloc (M := M) rd89 rfl (fixSub hc.c68 (by decide) (by decide)) u pc (by
      simp only [Result.obligsM, rd89.res, Oblig.allM, Oblig.holdsM, Addr.eval, E.eval, r9]; exact hm)
    have ep : rd89.res.pc.eval u + (ad b 89 - 0x1000#64) = ad b 90 := by
      dsimp only [rd89.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
    refine ⟨_, ⟨a+2,c+2,by omega,by omega,h.trans (st.trans (fixRet hc.c68 (by decide) rfl _ ep))⟩,
      by rw [← ra]; rfl, k.trans (SymState.regsPreserved (clob := [.x6, .x28]) rfl u _) (by decide) (fun _ z => z), fun w => m w, by rw [BitVec.zero_add, ← r9, ← m]; rfl⟩

shrincs_block rd96 := symRun {} ((CODE_ms_fix.drop 96).take 4) 0x1000#64 4
shrincs_block rd101 := symRun {} ((CODE_ms_fix.drop 101).take 1) 0x1000#64 1
theorem ub15 (hc : FixCold image b dead) : Bias M image b 91 .x15 56#64 := by
  intro s hp hm
  obtain ⟨u, ⟨a,c,ac,ck,h⟩, k, m, pc⟩ := test91 (M := M) hc s hp (fun _ => trivial)
  have ra := k .x1 (by decide)
  have r9 := k .x9 (by decide)
  split_ifs at pc ⊢
  · have st := symRun_msteps_reloc (M := M) rd96 rfl (fixSub hc.c68 (by decide) (by decide)) u pc (by
      simp only [Result.obligsM, rd96.res, Oblig.allM, Oblig.holdsM, Addr.eval, E.eval, r9]; exact hm)
    have ep : rd96.res.pc.eval u + (ad b 96 - 0x1000#64) = ad b 100 := by
      dsimp only [rd96.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
    refine ⟨_, ⟨a+5,c+5,by omega,by omega,h.trans (st.trans (fixRet hc.c68 (by decide) rfl _ ep))⟩,
      by rw [← ra]; rfl, k.trans (SymState.regsPreserved (clob := [.x15, .x28]) rfl u _) (by decide) (fun _ z => z), fun w => m w, by rw [← r9, ← m, BitVec.add_comm 24720#64]; rfl⟩
  · have st := symRun_msteps_reloc (M := M) rd101 rfl (fixSub hc.c68 (by decide) (by decide)) u pc (by
      simp only [Result.obligsM, rd101.res, Oblig.allM, Oblig.holdsM, Addr.eval, E.eval, r9]; exact hm)
    have ep : rd101.res.pc.eval u + (ad b 101 - 0x1000#64) = ad b 102 := by
      dsimp only [rd101.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
    refine ⟨_, ⟨a+2,c+2,by omega,by omega,h.trans (st.trans (fixRet hc.c68 (by decide) rfl _ ep))⟩,
      by rw [← ra]; rfl, k.trans (SymState.regsPreserved (clob := [.x15, .x28]) rfl u _) (by decide) (fun _ z => z), fun w => m w, by rw [BitVec.zero_add, ← r9, ← m]; rfl⟩

shrincs_block rd108 := symRun {} ((CODE_ms_fix.drop 108).take 4) 0x1000#64 4
shrincs_block rd113 := symRun {} ((CODE_ms_fix.drop 113).take 1) 0x1000#64 1
theorem lb15 (hc : FixCold image b dead) : Bias M image b 103 .x15 32#64 := by
  intro s hp hm
  obtain ⟨u, ⟨a,c,ac,ck,h⟩, k, m, pc⟩ := test103 (M := M) hc s hp (fun _ => trivial)
  have ra := k .x1 (by decide)
  have r9 := k .x9 (by decide)
  split_ifs at pc ⊢
  · have st := symRun_msteps_reloc (M := M) rd108 rfl (fixSub hc.c68 (by decide) (by decide)) u pc (by
      simp only [Result.obligsM, rd108.res, Oblig.allM, Oblig.holdsM, Addr.eval, E.eval, r9]; exact hm)
    have ep : rd108.res.pc.eval u + (ad b 108 - 0x1000#64) = ad b 112 := by
      dsimp only [rd108.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
    refine ⟨_, ⟨a+5,c+5,by omega,by omega,h.trans (st.trans (fixRet hc.c68 (by decide) rfl _ ep))⟩,
      by rw [← ra]; rfl, k.trans (SymState.regsPreserved (clob := [.x15, .x28]) rfl u _) (by decide) (fun _ z => z), fun w => m w, by rw [← r9, ← m, BitVec.add_comm 24720#64]; rfl⟩
  · have st := symRun_msteps_reloc (M := M) rd113 rfl (fixSub hc.c68 (by decide) (by decide)) u pc (by
      simp only [Result.obligsM, rd113.res, Oblig.allM, Oblig.holdsM, Addr.eval, E.eval, r9]; exact hm)
    have ep : rd113.res.pc.eval u + (ad b 113 - 0x1000#64) = ad b 114 := by
      dsimp only [rd113.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
    refine ⟨_, ⟨a+2,c+2,by omega,by omega,h.trans (st.trans (fixRet hc.c68 (by decide) rfl _ ep))⟩,
      by rw [← ra]; rfl, k.trans (SymState.regsPreserved (clob := [.x15, .x28]) rfl u _) (by decide) (fun _ z => z), fun w => m w, by rw [BitVec.zero_add, ← r9, ← m]; rfl⟩

shrincs_block rd120 := symRun {} ((CODE_ms_fix.drop 120).take 5) 0x1000#64 5
shrincs_block rd126 := symRun {} ((CODE_ms_fix.drop 126).take 1) 0x1000#64 1
theorem childUb (hc : FixCold image b dead) (s : MachineState) (hp : s.pc = ad b 115) (hm : OkM M (s.getReg .x9 + 120#64)) :
    ∃ t, RunM M image s t 11 ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved [.x6,.x28,.x5] s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧
      (if (s.getReg .x20).toNat = 412 ∧ 103 ≤ (s.getReg .x8).toNat ∧ (s.getReg .x8).toNat < 128 then
        t.getReg .x6 = 24720#64 + s.getMem (s.getReg .x9 + 120#64) ∧ t.getReg .x5 = s.getReg .x28 <<< 3
       else t.getReg .x6 = s.getMem (s.getReg .x9 + 120#64) ∧ t.getReg .x5 = s.getReg .x5) := by
  obtain ⟨u, ⟨a,c,ac,ck,h⟩, k, m, pc⟩ := test115 (M := M) hc s hp (fun _ => trivial)
  have ra := k .x1 (by decide)
  have r9 := k .x9 (by decide)
  split_ifs at pc ⊢
  · have st := symRun_msteps_reloc (M := M) rd120 rfl (fixSub hc.c68 (by decide) (by decide)) u pc (by
      simp only [Result.obligsM, rd120.res, Oblig.allM, Oblig.holdsM, Addr.eval, E.eval, r9]; exact hm)
    have ep : rd120.res.pc.eval u + (ad b 120 - 0x1000#64) = ad b 125 := by
      dsimp only [rd120.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
    refine ⟨_, ⟨a+6,c+6,by omega,by omega,h.trans (st.trans (fixRet hc.c68 (by decide) rfl _ ep))⟩,
      by rw [← ra]; rfl, k.trans (SymState.regsPreserved (clob := [.x6, .x28, .x5]) rfl u _) (by decide) (fun _ z => z), fun w => m w, ⟨by rw [← r9, ← m, BitVec.add_comm 24720#64]; rfl, by rw [← k .x28 (by decide)]; rfl⟩⟩
  · have st := symRun_msteps_reloc (M := M) rd126 rfl (fixSub hc.c68 (by decide) (by decide)) u pc (by
      simp only [Result.obligsM, rd126.res, Oblig.allM, Oblig.holdsM, Addr.eval, E.eval, r9]; exact hm)
    have ep : rd126.res.pc.eval u + (ad b 126 - 0x1000#64) = ad b 127 := by
      dsimp only [rd126.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
    refine ⟨_, ⟨a+2,c+2,by omega,by omega,h.trans (st.trans (fixRet hc.c68 (by decide) rfl _ ep))⟩,
      by rw [← ra]; rfl, k.trans (SymState.regsPreserved (clob := [.x6, .x28, .x5]) rfl u _) (by decide) (fun _ z => z), fun w => m w, ⟨by rw [← r9, ← m]; rfl, by rw [← k .x5 (by decide)]; rfl⟩⟩

end ShrincsGolfCandidate.S2769.Machine.Sr.Row
namespace ShrincsGolfCandidate.S2769.Machine.Sr.Row
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000
variable {M : MemPred} {image : Image} {b : Word} {dead : Prop}
shrincs_block clear0 := symRun {} ((CODE_ms_fix.drop 0).take 2) 0x1000#64 2
shrincs_block clear2 := symRun {} ((CODE_ms_fix.drop 2).take 1) 0x1000#64 1
shrincs_block clear4 := symRun {} ((CODE_ms_fix.drop 4).take 1) 0x1000#64 1

private theorem clearEq (x : Word) :
    CmpOp.eq.eval (BinOp.add.eval x 18446744073709551204#64) 0#64 = true ↔ x.toNat = 412 := by
  rw [CmpOp.eval, BinOp.eval, cE, ← BitVec.toNat_inj, BitVec.toNat_add]
  change (x.toNat + 18446744073709551204) % 18446744073709551616 = 0 ↔ x.toNat = 412
  have := x.isLt
  omega

theorem clearTest (hc : FixCold image b dead) (s : MachineState) (hp : s.pc = ad b 0) :
    ∃ u, StpM M image b 2 (if (s.getReg .x20).toNat = 412 then 4 else 2) [.x6] s u ∧
      ∀ a, u.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc clear0 rfl (fixSub hc.c0 (by decide) (by decide)) s hp trivial, ?_, SymState.regsPreserved rfl s _⟩, SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]
  dsimp only [clear0.res, E.eval]
  exact pcT (clearEq (s.getReg .x20)) rfl rfl

theorem clear2_spec (hc : FixCold image b dead) (hd : dead) (s : MachineState) (hp : s.pc = ad b 2) :
    ∃ t, MSteps M image s 2 2 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved [.x6] s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧ t.getReg .x6 = 0x610000#64 := by
  have st := symRun_msteps_reloc (M := M) clear2 rfl (fixSub (hc.c2 hd) (by decide) (by decide)) s hp trivial
  have ep : clear2.res.pc.eval s + (ad b 2 - 0x1000#64) = ad b 3 := by
    dsimp only [clear2.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  refine ⟨_, st.trans (fixRet (hc.c2 hd) (by decide) rfl _ ep), rfl, SymState.regsPreserved rfl s _, fun w => rfl, rfl⟩

theorem clear4_spec (hc : FixCold image b dead) (s : MachineState) (hp : s.pc = ad b 4) :
    ∃ t, MSteps M image s 2 2 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved [.x6] s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧ t.getReg .x6 = 0xdd3000#64 := by
  have st := symRun_msteps_reloc (M := M) clear4 rfl (fixSub hc.c4 (by decide) (by decide)) s hp trivial
  have ep : clear4.res.pc.eval s + (ad b 4 - 0x1000#64) = ad b 5 := by
    dsimp only [clear4.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  refine ⟨_, st.trans (fixRet hc.c4 (by decide) rfl _ ep), rfl, SymState.regsPreserved rfl s _, fun w => rfl, rfl⟩

theorem clearEnd (hc : FixCold image b dead) (s : MachineState) (hp : s.pc = ad b 0)
    (hdead : (s.getReg .x20).toNat ≠ 412 → dead) :
    ∃ t, MSteps M image s 4 4 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved [.x6] s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧ t.getReg .x6 = if (s.getReg .x20).toNat = 412 then 0xdd3000#64 else 0x610000#64 := by
  obtain ⟨u, hu, m⟩ := clearTest (M := M) hc s hp
  have pc := hu.pc
  split_ifs at pc ⊢ with h412
  · obtain ⟨t, k, p, r, a, v⟩ := clear4_spec (M := M) hc u pc
    exact ⟨t,hu.run.trans k, by rw [p, hu.regs _ (by decide)], hu.regs.trans r (fun _ z => z) (fun _ z => z), fun w => (a w).trans (m w), v⟩
  · obtain ⟨t, k, p, r, a, v⟩ := clear2_spec (M := M) hc (hdead h412) u pc
    exact ⟨t,hu.run.trans k, by rw [p, hu.regs _ (by decide)], hu.regs.trans r (fun _ z => z) (fun _ z => z), fun w => (a w).trans (m w), v⟩
end ShrincsGolfCandidate.S2769.Machine.Sr.Row
