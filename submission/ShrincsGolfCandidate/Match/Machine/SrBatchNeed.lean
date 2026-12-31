-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.Match.SignerSearch
import ShrincsGolfCandidate.Match.SearchUP
import ShrincsGolfCandidate.Match.Machine.SrTwins
import ShrincsGolfCandidate.Match.Machine.ImgKeygen
import ShrincsGolfCandidate.Match.Machine.SrChain
import ShrincsGolfCandidate.S2795.Machine.Base
set_option debug.skipKernelTC true

section E1SrBatch


namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769

def ixs (e : PEnt) : Nat × Nat := (e.li, e.ri)
def tm (p : Nat × Nat) : Nat := max (2 * p.1) (2 * p.2 + 1)


theorem newP_read_mod {m nl nr st : Nat} {X Y : List PEnt}
    (hl : nl ≤ X.length) (hr : nr ≤ Y.length)
    (h : st / 2 < if st % 2 = 0 then nl else nr) :
    newP m (X.take nl) (Y.take nr) st =
      (inResidue m (if st % 2 = 0 then Y else X)
        (List.range (if st % 2 = 0 then min (st / 2) nr else min (st / 2 + 1) nl))
        (((if st % 2 = 0 then X else Y).getD (st / 2) default).v.toNat % m)).map
        fun k => if st % 2 = 0 then (st / 2, k) else (k, st / 2) := by
  have hx : (X.take nl).length = nl := by rw [List.length_take, Nat.min_eq_left hl]
  have hy : (Y.take nr).length = nr := by rw [List.length_take, Nat.min_eq_left hr]
  have getTake (es : List PEnt) {n j : Nat} (hj : j < n) :
      (es.take n).getD j default = es.getD j default := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, if_pos hj]
  have residueTake (es : List PEnt) {n k x : Nat} (hk : k ≤ n) :
      inResidue m (es.take n) (List.range k) x = inResidue m es (List.range k) x :=
    List.filter_congr fun j hj => by
      simp only [getTake es ((List.mem_range.mp hj).trans_le hk)]
  rw [newP_eq _ _ _ _ (by split_ifs at h ⊢ <;> simpa only [hx, hy] using h)]
  by_cases he : st % 2 = 0
  · simp only [he, if_true] at h ⊢
    rw [hy, getTake X h, residueTake Y (Nat.min_le_right ..)]
  · simp only [he, if_false] at h ⊢
    rw [hx, getTake Y h, residueTake X (Nat.min_le_right ..)]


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



structure MoreI (n nx ny : Nat) (es : List PEnt) (s : Nat) (q : List (Nat × Nat)) : Prop where
  len : es.length ≤ n
  nodup : (es.map ixs ++ q).Nodup
  rng : ∀ p ∈ es.map ixs ++ q, tm p < s ∧ p.1 < nx ∧ p.2 < ny

theorem MoreI.init (n nx ny : Nat) : MoreI n nx ny [] 0 [] := ⟨Nat.zero_le _, List.nodup_nil, by simp⟩
theorem MoreI.ask {n nx ny : Nat} {es : List PEnt} {s : Nat} {p : Nat × Nat} {q : List (Nat × Nat)} (h : MoreI n nx ny es s (p :: q)) (hn : es.length < n) {e : PEnt}
    (he : ixs e = p) : MoreI n nx ny (es ++ [e]) s q := by
  have e1 : (es ++ [e]).map ixs ++ q = es.map ixs ++ p :: q := by simp [he]
  exact ⟨by simpa using hn, e1 ▸ h.nodup, e1 ▸ h.rng⟩
theorem MoreI.read {n : Nat} {b : Nat} {X Y es : List PEnt} {s : Nat} (h : MoreI n X.length Y.length es s []) : MoreI n X.length Y.length es (s + 1) (newP b X Y s) := by
  have h2 := h.nodup; have h3 := h.rng
  rw [List.append_nil] at h2 h3
  refine ⟨h.len, List.nodup_append'.2 ⟨h2, nodup_newP _ _ _ _, fun p hp hq => ?_⟩, fun p hp => ?_⟩
  · have := (h3 p hp).1; have := (mem_newP hq).1; omega
  · rcases List.mem_append.1 hp with hp | hp
    · have := h3 p hp; exact ⟨by omega, this.2⟩
    · have := mem_newP hp; exact ⟨by omega, this.2⟩
theorem MoreI.mono {n nx ny nx' ny' : Nat} {es : List PEnt} {s : Nat} {q : List (Nat × Nat)} (h : MoreI n nx ny es s q) (hx : nx ≤ nx') (hy : ny ≤ ny') :
    MoreI n nx' ny' es s q := ⟨h.len, h.nodup, fun p hp => by have := h.rng p hp; omega⟩

def left (n nx ny : Nat) (es : List PEnt) (s : Nat) : Nat := (n - es.length) + (nx + ny - s)


def withL (F : List PEnt) (x : Nat) : List Nat := (List.range F.length).filter fun j => (F.getD j default).li == x
def mark (F : List PEnt) (x y : Nat) : Nat := match F.findIdx? fun e => e.li == x && e.ri == y with | some j => j + 1 | none => 0

theorem mem_withL {F : List PEnt} {x j : Nat} : j ∈ withL F x ↔ j < F.length ∧ (F.getD j default).li = x := by simp [withL]

def wlS (F : List PEnt) (xs : List Nat) : Nat := (xs.map fun x => (withL F x).length).sum

theorem wlS_le {F : List PEnt} {xs : List Nat} (h : xs.Nodup) : wlS F xs ≤ F.length := by
  have e : wlS F xs = (xs.flatMap (withL F)).length := by rw [List.length_flatMap]; rfl
  have nd : (xs.flatMap (withL F)).Nodup := List.nodup_flatMap.2 ⟨fun x _ => List.nodup_range.filter _, h.imp fun {x y} hne => by
    intro j h1 h2; exact hne ((mem_withL.1 h1).2.symm.trans (mem_withL.1 h2).2)⟩
  have := (nd.subperm (l₂ := List.range F.length) fun j hj => by
    obtain ⟨x, _, hj⟩ := List.mem_flatMap.1 hj; exact List.mem_range.2 (mem_withL.1 hj).1).length_le
  rw [List.length_range] at this; omega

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

theorem useP_cons (c : Ctx) (k i : Nat) (l r : PSt) (F : List PEnt) (x y : Nat) (ps : List (Nat × Nat)) (es : List PEnt) (out : List Nat) :
    useP c k i l r F ((x, y) :: ps) es out = if mark F x y = 0 then askP c k i l r (x, y) >>= fun e => useP c k i l r F ps (es ++ [e]) (out ++ [es.length])
      else useP c k i l r F ps es (out ++ [mark F x y - 1]) := by
  rw [useP, mark]
  cases F.findIdx? fun e => e.li == x && e.ri == y <;> simp

def parts (b : Nat) (l r : PSt) (R : List Nat) (x : Nat) : List Nat := R.filter fun y => agree b (l.at' x) (r.at' y)
theorem pairsP_cons (b : Nat) (l r : PSt) (x : Nat) (L R : List Nat) : pairsP b l r (x :: L) R = (parts b l r R x).map (fun y => (x, y)) ++ pairsP b l r L R := rfl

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
theorem UseI.nodup {F es : List PEnt} {done : List (Nat × Nat)} {out : List Nat} (h : UseI F done es out) (hd : done.Nodup) : out.Nodup := by
  refine List.Nodup.of_map (fun j => (es[j]?).map Sr.ixs) ?_
  rw [h.out]; exact hd.map (Option.some_injective _)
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


namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base

set_option maxRecDepth 8000

abbrev bs (i n : Nat) : List (BitVec 32) := (CODE_ms_search.drop i).take n
abbrev batchCode (patch : BitVec 32) := CODE_ms_search.set 101 patch

structure BatchAt (image : Image) (b : Word) (patch : BitVec 32) : Prop extends SrShared image b where
  search : CodeAt image b (batchCode patch)



theorem batchSub {image : Image} {b : Word} {patch : BitVec 32}
    (hc : CodeAt image b (batchCode patch)) (i n : Nat) (hl : i + n ≤ CODE_ms_search.length)
    (he : ((batchCode patch).drop i).take n = bs i n := by rfl) :
    CodeAt image (ad b i) (bs i n) := by
  rw [← he]
  exact CodeAt.sub hc i n (by simpa only [batchCode, List.length_set] using hl)

abbrev bm (i n : Nat) : List (BitVec 32) := (CODE_ms_mark.drop i).take n

shrincs_block ms2F := symRun {} (bs 132 4) 0x1000#64 9
shrincs_block ms2Z := symRun {} (bs 175 3) 0x1000#64 9
shrincs_block ms2T := symRun {} (bs 284 3) 0x1000#64 9
shrincs_block ms2H := symRun {} (bs 188 1) 0x1000#64 9
shrincs_block ms2H1 := symRun {} (bs 189 11) 0x1000#64 11
shrincs_block ms2M := symRun {} (bm 9 1) 0x1000#64 9
shrincs_block ms2M1 := symRun { noAlias := true } (bm 10 17) 0x1000#64 17

variable {image : Image} {b : Word} {patch : BitVec 32}





abbrev hlA (w : Word) : Word := (w <<< 48) >>> 45

abbrev mwA (a3 x : Word) : Word := a3 + ((x + 18446744073709551615#64) <<< 1 + x + 18446744073709551615#64) <<< 3 + 16#64
abbrev riA (w : Word) : Word := ((w <<< 32) >>> 48) <<< 3

theorem evA (x y : Word) : BinOp.add.eval x y = x + y := rfl
theorem evN (x y : Word) : BinOp.and.eval x y = x &&& y := rfl
theorem evL (x : Word) (k : Nat) (hk : k < 64) : BinOp.sll.eval x (BitVec.ofNat 64 k) = x <<< k := by
  show x <<< (_ % 64) = _; rw [bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt hk]
theorem evR (x : Word) (k : Nat) (hk : k < 64) : BinOp.srl.eval x (BitVec.ofNat 64 k) = x >>> k := by
  show x >>> (_ % 64) = _; rw [bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt hk]
macro "sr_ev" b:ident : tactic => `(tactic| simp only [Result.obligs, SymState.toState_getMem, $b:ident, Oblig.all, Oblig.holds, memEval, Addr.eval, E.eval, evA, evN,
  evL _ 48 (by decide), evL _ 32 (by decide), evL _ 3 (by decide), evL _ 1 (by decide), evR _ 45 (by decide), evR _ 48 (by decide), hlA, riA, mwA, BitVec.add_zero])

theorem lH1 (hc : CodeAt image b (batchCode patch)) (s : MachineState) (hpc : s.pc = ad b 189) {w e : Word} (hw : s.getMem (s.getReg .x6 + 18446744073709551608#64) = w)
    (he : s.getReg .x31 + hlA w = e) (h1 : Ok (s.getReg .x6 + 18446744073709551608#64)) (h2 : Ok e) (h3 : Ok (s.getReg .x30 + 18446744073709551608#64)) :
    ∃ t, Stp image b 11 188 [.x5, .x6, .x7, .x28, .x29, .x30] s t ∧
      t.getReg .x5 = s.getReg .x5 + 18446744073709551615#64 ∧
      t.getReg .x6 = s.getReg .x6 + 18446744073709551592#64 ∧
      t.getReg .x30 = s.getReg .x30 + 18446744073709551608#64 ∧
      ∀ a, t.getMem a = if a = e then s.getReg .x5 else if a = s.getReg .x30 + 18446744073709551608#64 then s.getMem e else s.getMem a := by
  subst hw; subst he
  refine ⟨_, ⟨symRun_reloc ms2H1 rfl (batchSub hc 189 11 (by decide)) s hpc (by
      sr_ev ms2H1.res; exact ⟨h3, h2, h1⟩), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), (rfl), fun a => by sr_ev ms2H1.res⟩
  rw [SymState.toState_pc]; dsimp only [ms2H1.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl



end ShrincsGolfCandidate.S2769.Machine.Sr

end E1SrBatchBlk

section E1SrBatchLoop


namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

variable {image : Image} {b : Word} {patch : BitVec 32}

def Wds (s : MachineState) (a n : Nat) (f : Nat → Nat) : Prop := ∀ i < n, s.getMem (BitVec.ofNat 64 (a + 8 * i)) = BitVec.ofNat 64 (f i)

theorem Wds.out {s t : MachineState} {a n x y : Nat} {f : Nat → Nat} (h : Wds s a n f) (hm : MemEqOutside [(x, y)] s t) (hb : a + 8 * n ≤ MEMORY_BYTES) (hd : a + 8 * n ≤ x ∨ y ≤ a) :
    Wds t a n f := fun i hi => by
  rw [hm _ (fun r hr => by rw [List.mem_singleton.mp hr, tn (by omega)]; dsimp only; omega)]; exact h i hi

theorem out1 {s t : MachineState} {r : Nat} {w : Word} (hm : ∀ a, t.getMem a = if a = BitVec.ofNat 64 r then w else s.getMem a) (hr : r + 8 ≤ MEMORY_BYTES) {x y : Nat} (hx : x ≤ r)
    (hy : r + 8 ≤ y) : MemEqOutside [(x, y)] s t := fun a ha => by
  rw [hm, if_neg]
  rintro rfl
  have := ha (x, y) (by simp)
  rw [tn (by omega)] at this; dsimp only at this; omega






abbrev aHL : Nat := 0x118000
abbrev aMK : Nat := 0x124000
abbrev aES : Nat := 0x130000
abbrev aHN : Nat := 0x172000

def Lk (s : MachineState) : Nat → List Nat → Prop
  | h, [] => h = 0
  | h, j :: l => h = j + 1 ∧ Lk s (s.getMem (BitVec.ofNat 64 (aHN + 8 * j))).toNat l

theorem Lk.congr {s t : MachineState} : ∀ {l : List Nat} {h : Nat}, Lk s h l → (∀ j ∈ l, t.getMem (BitVec.ofNat 64 (aHN + 8 * j)) = s.getMem (BitVec.ofNat 64 (aHN + 8 * j))) → Lk t h l
  | [], _, h, _ => h
  | j :: l, _, h, e => ⟨h.1, by rw [e j List.mem_cons_self]; exact h.2.congr fun i hi => e i (List.mem_cons_of_mem _ hi)⟩

def wl (F : List PEnt) (x m : Nat) : List Nat := (List.range' m (F.length - m)).filter fun j => (F.getD j default).li == x
theorem wl_zero (F : List PEnt) (x : Nat) : wl F x 0 = withL F x := by rw [wl, withL, Nat.sub_zero, List.range_eq_range']
theorem wl_end (F : List PEnt) (x : Nat) : wl F x F.length = [] := by simp [wl]
theorem wl_step {F : List PEnt} {m : Nat} (h : m < F.length) (x : Nat) : wl F x m = if (F.getD m default).li = x then m :: wl F x (m + 1) else wl F x (m + 1) := by
  rw [wl, show F.length - m = F.length - (m + 1) + 1 by omega, List.range'_succ, List.filter_cons]
  simp only [beq_iff_eq]; rfl
theorem mem_wl {F : List PEnt} {x m j : Nat} (h : j ∈ wl F x m) : m ≤ j ∧ j < F.length := by
  have := List.mem_range'_1.1 (List.mem_filter.1 h).1; omega

def HlI (s : MachineState) (F : List PEnt) (nx m : Nat) : Prop := ∀ x < nx, Lk s (s.getMem (BitVec.ofNat 64 (aHL + 8 * x))).toNat (wl F x m)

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



end ShrincsGolfCandidate.S2769.Machine.Sr

end E1SrBatchLoop

section E1SrBatchMark


namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

variable {image : Image} {b : Word} {patch : BitVec 32}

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



end ShrincsGolfCandidate.S2769.Machine.Sr

end E1SrBatchMark

section E1SrBatchFull


namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

variable {image : Image} {b : Word} {patch : BitVec 32}

shrincs_block fu0 := symRun { noAlias := true } (bs 168 7) 0x1000#64 7
shrincs_block fu1 := symRun {} (bs 179 9) 0x1000#64 9

abbrev fuR (i n : Nat) : List (Nat × Nat) := [(Tab.sa i + 8, Tab.sa i + 16), (aHL, aHL + 8 * 6144), (aHN, aHN + 8 * n)]


end ShrincsGolfCandidate.S2769.Machine.Sr

end E1SrBatchFull

section E1SrBatchPairs


namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2795.Machine.Base

def Pd : Tr → PSt → Prop
  | .tip _, .tip _ => True
  | .join _ n tl tr, .join es l r s q => MoreI n l.es.length r.es.length es s q ∧ Pd tl l ∧ Pd tr r
  | _, _ => False

theorem pd_init : ∀ t, Pd t (PSt.init t)
  | .tip _ => trivial
  | .join _ n l r => ⟨MoreI.init n _ _, pd_init l, pd_init r⟩

def NxD (t : Tr) (nx : PSt → OracleComp HashSpec (Bool × PSt)) : Prop := ∀ st, Pd t st → PathInv (fun y => Pd t y.2 ∧ st.es.length ≤ y.2.es.length) (nx st)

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

theorem top_pd (c : Ctx) (β n f : Nat) (tl tr : Tr) (k kl kr : Nat) :
    PathInv (fun y => Pd (.join β n tl tr) (.join [] y.2.l y.2.r y.2.s y.2.q)) (fillP β (nextP c tl k kl) (nextP c tr k kr) f ⟨PSt.init tl, PSt.init tr, 0, []⟩) :=
  PathInv.mono (fill_pd (n := n) (es := []) (next_pd c tl k kl) (next_pd c tr k kr) f _ ⟨MoreI.init _ _ _, pd_init tl, pd_init tr⟩) fun _ h => ⟨h.m, h.l, h.r⟩

end ShrincsGolfCandidate.S2769.Machine.Sr

end E1SrBatchPairs

section E1SrBatchNode


namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.Specs


def MarkZ (s : MachineState) : Prop := Wds s aMK 6144 fun _ => 0

structure Lim (T : Tab) : Prop where
  kid : ∀ i, T.Nd i → 4 ≤ i → T.room i ≤ 6144
  cap : ∀ i, T.Nd i → i < T.tip0 → T.cap i ≤ 11264

def UseB (T : Tab) (s : MachineState) (i : Nat) (es : List PEnt) (us : List Nat) : Prop :=
  if i % 2 = 0 then Bkt 48 s (T.ub i) (T.eb i) us else Bkts 48 s (T.ub i) (T.eb i) (T.bt i) es us

def ChgB (T : Tab) (S : Nat → Prop) (s t : MachineState) : Prop :=
  ∀ a < MEMORY_BYTES, ¬ Scr T a → ¬ (0x118000 ≤ a ∧ a < 0x190000 ∨ 0x58c000 ≤ a ∧ a < 0x5b8000) → (∀ j, 1 ≤ j → j < 2 * T.tip0 → S j → ¬ Own T j a) → t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a)

abbrev WrB (T : Tab) : List (Nat × Nat) := [(0x1000, 0x1060), (0x110000, srTabHi), (T.F + 112, T.F + 144)]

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

structure NodeK (T : Tab) (s : MachineState) (i rd : Nat) (es : List PEnt) : Prop where
  cnt : s.getMem (BitVec.ofNat 64 (Tab.sa i)) = BitVec.ofNat 64 es.length
  room : es.length ≤ T.room i
  le : rd ≤ es.length
  ents : EntsAt s (T.eb i) es
  nx : ∀ j < es.length, rd ≤ j → fld 32 s (T.eb i) j = 0
  bk : Bkts 32 s (T.lb i) (T.eb i) (T.bt i) es (List.range rd)

structure PostB (T : Tab) (b : Word) (i : Nat) (S : Nat → Prop) (s u : MachineState) (rd : Nat) (es : List PEnt) (nF : Nat) (us : List Nat) : Prop where
  env : Env T u
  regs : RegsPreserved allClob s u
  mem : MemEqOutside (WrB T) s u
  chg : ChgB T S s u
  pc : u.pc = ad b 304
  at_ : AtN T u i
  mark : MarkZ u
  node : NodeD T u i rd es nF us


abbrev cEnt : Nat := 136
abbrev cHlf : Nat := 154
def zW (T : Tab) (i : Nat) : Nat := if i % 2 = 0 then 1 else 2 ^ T.bt i
def tailC (m u : Nat) : Nat := Nat.clog 2 m * (16 * m + 21) + 36 * m + 52 * u + 104
def wTip (R : Nat) : Nat := 4 * R + tailC R R + 20
def wJoin (n a : Nat) : Nat := 172 * a + 64 * n + tailC (2 * n) n + 120


def ListsStmt (image : Image) (b : Word) : Prop :=
  ∀ (T : Tab) (i rd nF : Nat) (es : List PEnt) (out : List Nat) (s : MachineState), TabOK T → Lim T → Env T s → T.Nd i → s.pc = ad b 271 → AtS T s i es.length → MarkZ s →
    NodeL T s i rd es → s.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 nF → rd ≤ nF → nF ≤ es.length →
    s.getReg .x26 = BitVec.ofNat 64 out.length → Arr s aES out → out.Nodup → (∀ j ∈ out, j < es.length) → es.length ≤ 22528 → out.length ≤ 11264 →
    ∃ t, Run image s t (tailC es.length out.length + 3 * zW T i) ∧ PostB T b i (fun j => j = i) s t rd es nF (loneP es out)

abbrev MR (T : Tab) (i : Nat) : List (Nat × Nat) :=
  [(0x1000, 0x1060), (T.F + 112, T.F + 144), (Tab.sa i, Tab.sa i + 32), (T.eb i, T.eb i + 24 * T.room i), (T.eb (2 * i), T.eb (2 * i) + 24 * T.room (2 * i)),
    (T.lb (2 * i), T.lb (2 * i) + 8 * 2 ^ T.bt (2 * i)), (T.eb (2 * i + 1), T.eb (2 * i + 1) + 24 * T.room (2 * i + 1)), (T.lb (2 * i + 1), T.lb (2 * i + 1) + 8 * 2 ^ T.bt (2 * i + 1))]

def MoreStmt (image : Image) (b : Word) : Prop :=
  ∀ (T : Tab) (c : Ctx) (i k x rd : Nat) (l r : PSt) (nl nr : Nat) (es : List PEnt) (st : Nat) (q : List (Nat × Nat)) (s : MachineState),
    TabOK T → Env T s → T.Nd i → i < T.tip0 → IsAsk (c.ask k x 0) (T.hdJ i) T.x2 → s.pc = ad b 137 → AtN T s i →
    NodeL T s i rd es → s.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 st → WaitAt T s i st q → MoreI (T.cap i) nl nr es st q →
    s.getMem (BitVec.ofNat 64 (Tab.sa (2 * i) + 8)) = BitVec.ofNat 64 nl → s.getMem (BitVec.ofNat 64 (Tab.sa (2 * i + 1) + 8)) = BitVec.ofNat 64 nr → nl ≤ l.es.length → nr ≤ r.es.length →
    NodeK T s (2 * i) (min ((st + 1) / 2) nl) l.es → NodeK T s (2 * i + 1) (min (st / 2) nr) r.es →
    Amt image s (moreP c (T.bt (2 * i)) (T.cap i) k x l r (l.es.take nl) (r.es.take nr) (T.cap i + nl + nr) es st q) (cEnt * (T.cap i - es.length) + cHlf * (nl + nr - st) + 20) fun u F _ m =>
      u.pc = ad b 168 ∧ Env T u ∧ RegsPreserved allClob s u ∧ MemEqOutside (MR T i) s u ∧ AtS T u i F.length ∧ NodeL T u i rd F ∧ (∃ st' q', MoreI (T.cap i) nl nr F st' q') ∧
      F.length = es.length + m ∧ EntsAt u (T.eb (2 * i)) l.es ∧ SameF 48 s u (T.eb (2 * i)) l.es.length ∧ EntsAt u (T.eb (2 * i + 1)) r.es ∧ SameF 48 s u (T.eb (2 * i + 1)) r.es.length

def nodeP (c : Ctx) (b n k x : Nat) (l r : PSt) (nl nr : Nat) (ul ur : List Nat) (es : List PEnt) (s : Nat) (q : List (Nat × Nat)) : OracleComp HashSpec (List PEnt × Nat × List Nat) := do
  let F ← moreP c b n k x l r (l.es.take nl) (r.es.take nr) (n + nl + nr) es s q
  let (es', out) ← useP c k x l r F ((pairsP b l r ul ur).take n) F []
  pure (es', F.length, loneP es' out)

theorem batchP_join (c : Ctx) (b n k x s : Nat) (tl tr : Tr) (es : List PEnt) (l r : PSt) (q : List (Nat × Nat)) : batchP c (.join b n tl tr) k x (.join es l r s q) =
    (batchP c tl (k - 1) (2 * x) l >>= fun L => batchP c tr (k - 1) (2 * x + 1) r >>= fun R =>
      nodeP c b n k x L.1 R.1 L.2.1 R.2.1 L.2.2 R.2.2 es s q >>= fun y => pure (.join y.1 L.1 R.1 s q, y.2.1, y.2.2)) := by
  rw [batchP]; simp only [nodeP, bind_assoc, pure_bind]

def TipStmt (image : Image) (b : Word) : Prop :=
  ∀ (T : Tab) (c : Ctx) (i k x : Nat) (es : List PEnt) (s : MachineState), Signer.Plain c → T.tip0 ≤ 512 → TabOK T → Lim T → Env T s → T.Nd i → Fits T c (.tip T.R) i k x → s.pc = ad b 122 → AtN T s i → MarkZ s →
    NodeL T s i es.length es → es.length ≤ T.R →
    Amt image s (tipsP c k x (T.R - es.length) es) (cEnt * (T.R - es.length) + wTip T.R + 3 * zW T i) fun u es' _ m =>
      m = T.R - es.length ∧ es'.length = T.R ∧ PostB T b i (fun j => j = i) s u es.length es' T.R (loneP es' (List.range es'.length))

def JoinAtWith (μ : Nat → Nat) (image : Image) (b : Word) (T : Tab) : Prop :=
  ∀ (c : Ctx) (i k x a : Nat) (l r : PSt) (nl nr : Nat) (ul ur : List Nat) (es : List PEnt) (st : Nat) (q : List (Nat × Nat)) (s : MachineState),
    Signer.Plain c → T.tip0 ≤ 512 → TabOK T → Lim T → Env T s → T.Nd i → i < T.tip0 → IsAsk (c.ask k x 0) (T.hdJ i) T.x2 → s.pc = ad b 137 → AtN T s i → MarkZ s →
    NodeL T s i es.length es → s.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 st → WaitAt T s i st q → MoreI (T.cap i) nl nr es st q →
    NodeD T s (2 * i) (min ((st + 1) / 2) nl) l.es nl ul → NodeD T s (2 * i + 1) (min (st / 2) nr) r.es nr ur →
    nl ≤ a → nr ≤ a → l.es.length ≤ 2 * a → ul.length ≤ a → st < 2 ^ 64 →
    Amt image s (nodeP c (μ (2 * i)) (T.cap i) k x l r nl nr ul ur es st q)
      (cEnt * (2 * T.cap i - es.length) + cHlf * (nl + nr - st) + wJoin (T.cap i) a + 3 * zW T i) fun u y _ m =>
      PostB T b i (fun j => j = i ∨ j = 2 * i ∨ j = 2 * i + 1) s u es.length y.1 y.2.1 y.2.2 ∧ EntsAt u (T.eb (2 * i)) l.es ∧ EntsAt u (T.eb (2 * i + 1)) r.es ∧
      es.length ≤ y.2.1 ∧ y.2.1 ≤ T.cap i ∧ y.2.2.length ≤ T.cap i ∧ y.1.length = es.length + m ∧ y.1.length ≤ 2 * T.cap i

abbrev JoinAt (image : Image) (b : Word) (T : Tab) := JoinAtWith T.bt image b T

def JoinStmt (image : Image) (b : Word) : Prop := ∀ T, JoinAt image b T

def JoinStmtHT (image : Image) (b : Word) : Prop := ∀ T : Tab, T.few = false → JoinAt image b T

end ShrincsGolfCandidate.S2769.Machine.Sr

end E1SrBatchNode

section E1SrBatchNeed


namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.Specs

theorem NodeL.k {T : Tab} {s : MachineState} {i rd : Nat} {es : List PEnt} (h : NodeL T s i rd es) : NodeK T s i rd es := ⟨h.cnt, h.room, h.le, h.ents, h.nx, h.bk⟩
theorem NodeD.k {T : Tab} {s : MachineState} {i rd nF : Nat} {es : List PEnt} {us : List Nat} (h : NodeD T s i rd es nF us) (hi : 4 ≤ i) : NodeK T s i rd es :=
  ⟨h.cnt, h.room, h.rdl.trans h.le, h.ents, h.nx hi, h.bk hi⟩

variable (image : Image) (b : Word) (T : Tab)

def LinkSpecB : Prop := ∀ (s : MachineState) (i j f B β : Nat) (es : List PEnt) (L : List Nat), s.pc = ad b 434 → Env T s → T.Nd i → AtN T s i → β ≤ T.bt i →
  (f = 32 ∧ B = T.lb i ∧ s.getReg .x15 = T.bias i 4 ∨ f = 48 ∧ B = T.ub i ∧ s.getReg .x15 = T.bias i 7) → s.getReg .x14 = BitVec.ofNat 64 f →
  s.getReg .x13 = BitVec.ofNat 64 (T.eb i) → s.getReg .x31 = BitVec.ofNat 64 (2 ^ β - 1) → s.getReg .x10 = BitVec.ofNat 64 j →
  EntsAt s (T.eb i) es → es.length ≤ T.room i → j < es.length → (∀ k ∈ L, k < es.length) → L.Nodup → j ∉ L → fld f s (T.eb i) j = 0 → Bkts f s B (T.eb i) β es L →
  ∃ t, Run image s t 38 ∧ t.getReg .x30 = BitVec.ofNat 64 (8 * ((es.getD j default).v.toNat % 2 ^ β)) ∧ EntsAt t (T.eb i) es ∧ Bkts f t B (T.eb i) β es (L ++ [j]) ∧
    (∀ g, g = 32 ∨ g = 48 → g ≠ f → SameF g s t (T.eb i) es.length) ∧ (∀ k < es.length, k ∉ L → fld f t (T.eb i) k = fld f s (T.eb i) k) ∧
    Ret s t [.x5, .x6, .x7, .x10, .x28, .x29, .x30] [(B, B + 8 * 2 ^ β), (T.eb i, T.eb i + 24 * es.length)]

def ReadSpecB : Prop := ∀ (s : MachineState) (i c d st j rd n : Nat) (es es' : List PEnt), s.pc = ad b 601 → Env T s → 1 ≤ i → i < T.tip0 → c = 2 * i + st % 2 → d = 2 * i + (st + 1) % 2 →
  AtN T s c → s.getReg .x10 = BitVec.ofNat 64 j → s.getMem (BitVec.ofNat 64 (Tab.sa i)) = BitVec.ofNat 64 n → s.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 st →
  NodeK T s c j es → j < es.length → NodeK T s d rd es' →
  ∃ t, Run image s t 109 ∧ AtS T t i n ∧ NodeK T t c (j + 1) es ∧ SameF 48 s t (T.eb c) es.length ∧ NodeK T t d rd es' ∧ t.getMem (BitVec.ofNat 64 (Tab.sa i)) = BitVec.ofNat 64 n ∧
    t.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 (st + 1) ∧
    WaitAt T t i (st + 1) ((inB (T.bt c) es' (List.range rd) ((es.getD j default).v.toNat % 2 ^ T.bt c)).map fun k => if st % 2 = 0 then (j, k) else (k, j)) ∧
    Ret s t [.x5, .x6, .x7, .x8, .x9, .x10, .x13, .x14, .x15, .x24, .x25, .x28, .x29, .x30, .x31]
      [(T.F + 112, T.F + 120), (T.F + 136, T.F + 144), (T.eb c, T.eb c + 24 * es.length), (T.lb c, T.lb c + 8 * 2 ^ T.bt c), (Tab.sa i + 8, Tab.sa i + 32)]

end ShrincsGolfCandidate.S2769.Machine.Sr

end E1SrBatchNeed


namespace ShrincsGolfCandidate.S2769.Machine.Sr.Row

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

variable {image : Image} {b : Word}

def Test (image : Image) (b : Word) (p q : Nat) (r : Reg) (tip lo hi : Nat) : Prop :=
  ∀ s : MachineState, s.pc = ad b p → ∃ t,
    Run image s t 5 ∧ RegsPreserved [r] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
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
      Stp image b 2 (if (s.getReg .x20).toNat = tip then p+2 else q) [r] s t ∧ ∀ a, t.getMem a = s.getMem a)
    (second : ∀ s : MachineState, s.pc = ad b (p+2) → ∃ t,
      Stp image b 3 (if lo ≤ (s.getReg .x8).toNat ∧ (s.getReg .x8).toNat < hi then p+5 else q) [r] s t ∧ ∀ a, t.getMem a = s.getMem a) :
    Test image b p q r tip lo hi := by
  intro s hp
  obtain ⟨u, h, m⟩ := first s hp
  by_cases e : (s.getReg .x20).toNat = tip
  · obtain ⟨t, k, n⟩ := second u (h.pc.trans (by rw [if_pos e]))
    refine ⟨t, ⟨5,5,le_rfl,le_rfl,h.run.trans k.run⟩, h.regs.trans k.regs (fun _ x => x) (fun _ x => x),
      fun a => (n a).trans (m a), ?_⟩
    rw [k.pc, h.regs _ (by simpa using hr)]
    simp only [e, true_and]
  · exact ⟨u, ⟨2,2,le_rfl,by decide,h.run⟩, h.regs, m, by simp only [h.pc, e, false_and, if_false]⟩


def Load (image : Image) (b : Word) (p : Nat) (r : Reg) (off k : Nat) (f : Nat → Nat → Word → Word) : Prop :=
  ∀ s : MachineState, s.pc = ad b p → Ok (s.getReg .x9 + BitVec.ofNat 64 off) → ∃ t,
    Run image s t k ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved [r] s t ∧
    (∀ a, t.getMem a = s.getMem a) ∧ t.getReg r =
      f (s.getReg .x20).toNat (s.getReg .x8).toNat (s.getMem (s.getReg .x9 + BitVec.ofNat 64 off))

def choose (tip lo hi : Nat) (v : Word) (f : Nat → Nat → Word → Word) (n i : Nat) (w : Word) : Word :=
  if n = tip ∧ lo ≤ i ∧ i < hi then v else f n i w

theorem Test.branch {p q : Nat} {r : Reg} {tip lo hi off k : Nat} {v : Word} {f : Nat → Nat → Word → Word}
    (h : Test image b p q r tip lo hi) (hr : r ≠ .x1 ∧ r ≠ .x9 ∧ r ≠ .x20 ∧ r ≠ .x8)
    (yes : Load image b (p+5) r off 2 (fun _ _ _ => v)) (no : Load image b q r off k f) (hk : 2 ≤ k) :
    Load image b p r off (5+k) (choose tip lo hi v f) := by
  intro s hp hm
  obtain ⟨u, ⟨a,c,ac,ck,h1⟩, r1, m1, pc⟩ := h s hp
  have ra := r1 .x1 (by simp [Ne.symm hr.1])
  have r9 := r1 .x9 (by simp [Ne.symm hr.2.1])
  have r20 := r1 .x20 (by simp [Ne.symm hr.2.2.1])
  have r8 := r1 .x8 (by simp [Ne.symm hr.2.2.2])
  have ok : Ok (u.getReg .x9 + BitVec.ofNat 64 off) := by rwa [r9]
  unfold choose
  split_ifs at pc ⊢ with e
  · obtain ⟨t, ⟨d,g,dg,gk,h2⟩, pt, r2, m2, v2⟩ := yes u pc ok
    exact ⟨t, ⟨a+d,c+g,by omega,by omega,h1.trans h2⟩, by rw [pt, ra],
      r1.trans r2 (fun _ x => x) (fun _ x => x), fun z => (m2 z).trans (m1 z), v2⟩
  · obtain ⟨t, ⟨d,g,dg,gk,h2⟩, pt, r2, m2, v2⟩ := no u pc ok
    exact ⟨t, ⟨a+d,c+g,by omega,by omega,h1.trans h2⟩, by rw [pt, ra],
      r1.trans r2 (fun _ x => x) (fun _ x => x), fun z => (m2 z).trans (m1 z), by rw [v2, r20, r8, m1, r9]⟩

macro "proveRowTest" hc:ident fst:ident fr:ident snd:ident sr:ident p:num mid:num tip:num lo:num hi:num : tactic => `(tactic| (
  apply twoTests (by decide)
  · intro s hp
    refine ⟨_, ⟨symRun_reloc $fst rfl (CodeAt.sub $hc $p 2 (by decide)) s hp trivial, ?_, SymState.regsPreserved rfl s _⟩, SymState.memEq_of_nil rfl s _⟩
    rw [SymState.toState_pc]
    dsimp only [$fr:ident, E.eval]
    exact pcF (eqZero _ $tip (by decide) (by decide)) rfl rfl
  · intro s hp
    refine ⟨_, ⟨symRun_reloc $snd rfl (CodeAt.sub $hc $mid 3 (by decide)) s hp trivial, ?_, SymState.regsPreserved rfl s _⟩, SymState.memEq_of_nil rfl s _⟩
    rw [SymState.toState_pc]
    dsimp only [$sr:ident, E.eval]
    exact pcF (cmpZero (s.getReg .x8) $lo $hi (by decide) (by decide) (by decide)) rfl rfl))

macro "proveRowLoad" b:ident hc:ident run:ident res:ident p:num last:num : tactic => `(tactic| (
  intro s hp hm
  have st := symRun_reloc $run rfl (CodeAt.sub $hc $p 1 (by decide)) s hp (by
    first | exact trivial | simp only [Result.obligs, $res:ident, Oblig.all, Oblig.holds, Addr.eval, E.eval]; exact hm)
  have ep : (Result.pc $res).eval s + (ad $b $p - 0x1000#64) = ad $b $last := by
    dsimp only [$res:ident, E.eval]
    exact bv_reloc_off _ _ _ _ rfl
  refine ⟨_, ⟨2,2,le_rfl,le_rfl,st.trans (Steps.of_ret $hc $last rfl _ ep)⟩, rfl,
    SymState.regsPreserved rfl s _, fun _ => rfl, rfl⟩))

shrincs_block first6 := symRun {} ((CODE_ms_fix.drop 6).take 2) 0x1000#64 2
shrincs_block next6 := symRun {} ((CODE_ms_fix.drop 8).take 3) 0x1000#64 3

shrincs_block first13 := symRun {} ((CODE_ms_fix.drop 13).take 2) 0x1000#64 2
shrincs_block next13 := symRun {} ((CODE_ms_fix.drop 15).take 3) 0x1000#64 3

shrincs_block rd11 := symRun {} ((CODE_ms_fix.drop 11).take 1) 0x1000#64 1
shrincs_block rd18 := symRun {} ((CODE_ms_fix.drop 18).take 1) 0x1000#64 1
shrincs_block rd20 := symRun {} ((CODE_ms_fix.drop 20).take 1) 0x1000#64 1

shrincs_block first22 := symRun {} ((CODE_ms_fix.drop 22).take 2) 0x1000#64 2
shrincs_block next22 := symRun {} ((CODE_ms_fix.drop 24).take 3) 0x1000#64 3

shrincs_block first29 := symRun {} ((CODE_ms_fix.drop 29).take 2) 0x1000#64 2
shrincs_block next29 := symRun {} ((CODE_ms_fix.drop 31).take 3) 0x1000#64 3

shrincs_block rd27 := symRun {} ((CODE_ms_fix.drop 27).take 1) 0x1000#64 1
shrincs_block rd34 := symRun {} ((CODE_ms_fix.drop 34).take 1) 0x1000#64 1
shrincs_block rd36 := symRun {} ((CODE_ms_fix.drop 36).take 1) 0x1000#64 1

shrincs_block first38 := symRun {} ((CODE_ms_fix.drop 38).take 2) 0x1000#64 2
shrincs_block next38 := symRun {} ((CODE_ms_fix.drop 40).take 3) 0x1000#64 3
theorem test38 (hc : CodeAt image b CODE_ms_fix) : Test image b 38 45 .x31 412 206 256 := by
  proveRowTest hc first38 first38.res next38 next38.res 38 40 412 206 256

shrincs_block first45 := symRun {} ((CODE_ms_fix.drop 45).take 2) 0x1000#64 2
shrincs_block next45 := symRun {} ((CODE_ms_fix.drop 47).take 3) 0x1000#64 3
theorem test45 (hc : CodeAt image b CODE_ms_fix) : Test image b 45 52 .x31 992 496 512 := by
  proveRowTest hc first45 first45.res next45 next45.res 45 47 992 496 512

shrincs_block rd43 := symRun {} ((CODE_ms_fix.drop 43).take 1) 0x1000#64 1
shrincs_block rd50 := symRun {} ((CODE_ms_fix.drop 50).take 1) 0x1000#64 1
shrincs_block rd52 := symRun {} ((CODE_ms_fix.drop 52).take 1) 0x1000#64 1
theorem mask (hc : CodeAt image b CODE_ms_fix) :
    Load image b 38 .x31 24 12 (choose 412 206 256 0 (choose 992 496 512 0 (fun _ _ w => w))) := by
  refine (test38 hc).branch (k := 7) (by decide) ?_ ?_ (by decide)
  · proveRowLoad b hc rd43 rd43.res 43 44
  refine (test45 hc).branch (k := 2) (by decide) ?_ ?_ le_rfl
  · proveRowLoad b hc rd50 rd50.res 50 51
  · proveRowLoad b hc rd52 rd52.res 52 53

shrincs_block first54 := symRun {} ((CODE_ms_fix.drop 54).take 2) 0x1000#64 2
shrincs_block next54 := symRun {} ((CODE_ms_fix.drop 56).take 3) 0x1000#64 3

shrincs_block first61 := symRun {} ((CODE_ms_fix.drop 61).take 2) 0x1000#64 2
shrincs_block next61 := symRun {} ((CODE_ms_fix.drop 63).take 3) 0x1000#64 3

shrincs_block rd59 := symRun {} ((CODE_ms_fix.drop 59).take 1) 0x1000#64 1
shrincs_block rd66 := symRun {} ((CODE_ms_fix.drop 66).take 1) 0x1000#64 1
shrincs_block rd68 := symRun {} ((CODE_ms_fix.drop 68).take 1) 0x1000#64 1

shrincs_block first70 := symRun {} ((CODE_ms_fix.drop 70).take 2) 0x1000#64 2
shrincs_block next70 := symRun {} ((CODE_ms_fix.drop 72).take 3) 0x1000#64 3

shrincs_block first79 := symRun {} ((CODE_ms_fix.drop 79).take 2) 0x1000#64 2
shrincs_block next79 := symRun {} ((CODE_ms_fix.drop 81).take 3) 0x1000#64 3

shrincs_block first91 := symRun {} ((CODE_ms_fix.drop 91).take 2) 0x1000#64 2
shrincs_block next91 := symRun {} ((CODE_ms_fix.drop 93).take 3) 0x1000#64 3

shrincs_block first103 := symRun {} ((CODE_ms_fix.drop 103).take 2) 0x1000#64 2
shrincs_block next103 := symRun {} ((CODE_ms_fix.drop 105).take 3) 0x1000#64 3

shrincs_block first115 := symRun {} ((CODE_ms_fix.drop 115).take 2) 0x1000#64 2
shrincs_block next115 := symRun {} ((CODE_ms_fix.drop 117).take 3) 0x1000#64 3



def Bias (image : Image) (b : Word) (p : Nat) (r : Reg) (off : Word) : Prop :=
  ∀ s : MachineState, s.pc = ad b p → Ok (s.getReg .x9 + off) → ∃ t,
    Run image s t 10 ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved [r, .x28] s t ∧
    (∀ a, t.getMem a = s.getMem a) ∧ t.getReg r =
      (if (s.getReg .x20).toNat = 412 ∧ 206 ≤ (s.getReg .x8).toNat ∧ (s.getReg .x8).toNat < 256 then 24720#64 else 0#64)
        + s.getMem (s.getReg .x9 + off)

shrincs_block rd75 := symRun {} ((CODE_ms_fix.drop 75).take 1) 0x1000#64 1
shrincs_block rd77 := symRun {} ((CODE_ms_fix.drop 77).take 1) 0x1000#64 1

shrincs_block rd84 := symRun {} ((CODE_ms_fix.drop 84).take 4) 0x1000#64 4
shrincs_block rd89 := symRun {} ((CODE_ms_fix.drop 89).take 1) 0x1000#64 1

shrincs_block rd96 := symRun {} ((CODE_ms_fix.drop 96).take 4) 0x1000#64 4
shrincs_block rd101 := symRun {} ((CODE_ms_fix.drop 101).take 1) 0x1000#64 1

shrincs_block rd108 := symRun {} ((CODE_ms_fix.drop 108).take 4) 0x1000#64 4
shrincs_block rd113 := symRun {} ((CODE_ms_fix.drop 113).take 1) 0x1000#64 1

shrincs_block rd120 := symRun {} ((CODE_ms_fix.drop 120).take 5) 0x1000#64 5
shrincs_block rd126 := symRun {} ((CODE_ms_fix.drop 126).take 1) 0x1000#64 1

end ShrincsGolfCandidate.S2769.Machine.Sr.Row
namespace ShrincsGolfCandidate.S2769.Machine.Sr.Row
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000
variable {image : Image} {b : Word}
shrincs_block clear0 := symRun {} ((CODE_ms_fix.drop 0).take 2) 0x1000#64 2
shrincs_block clear2 := symRun {} ((CODE_ms_fix.drop 2).take 1) 0x1000#64 1
shrincs_block clear4 := symRun {} ((CODE_ms_fix.drop 4).take 1) 0x1000#64 1





end ShrincsGolfCandidate.S2769.Machine.Sr.Row
