import ShrincsGolfCandidate.BigRung.M.Tree.STreeLoop

namespace ShrincsGolfCandidate.BigRung.M.Tree.STREE

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.BigRung.Spec
open ShrincsGolfCandidate.BigRung.Rv (Reaches RegsPreserved read128 tailBit)
open OTSKEY (nl nw slot0 bit0 entryAddr xd nb)
open REDUCE (WN lvAddr)

theorem nodeLayout (i : Fin LAYERS) (g e y : ℕ) (hg : g < 2^40) (he : e < 16) (hy : g/2^e+y < 2^40) :
    (((((WN g >>> e)+WN y) <<< 24) ||| (WN e <<< 16)) ||| ((WN i <<< 8) ||| 4)).toNat = onodeWord i e (g/2^e+y) := by
  have hi := OTSKEY.fin4 i
  have yb : y < 2^40 := lt_of_le_of_lt (Nat.le_add_left _ _) hy
  have gnat : ((WN g >>> e)+WN y).toNat = g/2^e+y := by
    rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, toNat_ofNat_lt (by omega), Nat.shiftRight_eq_div_pow,
      toNat_ofNat_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have gshift : (((WN g >>> e)+WN y) <<< 24).toNat = (g/2^e+y)*2^24 := shl_toNat _ _ (by rw [gnat]; omega) |>.trans (by rw [gnat])
  have eshift : (WN e <<< 16).toNat = e*2^16 := by rw [shl_toNat, toNat_ofNat_lt (by omega)]; rw [toNat_ofNat_lt (by omega)]; omega
  have ishift : (WN i <<< 8).toNat = (i:ℕ)*2^8 := by rw [shl_toNat, toNat_ofNat_lt (by omega)]; rw [toNat_ofNat_lt (by omega)]; omega
  have ge : ((((WN g >>> e)+WN y) <<< 24) ||| (WN e <<< 16)).toNat = (g/2^e+y)*2^24+e*2^16 := by
    rw [or_toNat _ _ 24 (by rw [gshift]; simp) (by rw [eshift]; omega), gshift, eshift]
  have tag : ((WN i <<< 8) ||| 4).toNat = (i:ℕ)*256+4 := by
    rw [or_toNat _ _ 8 (by rw [ishift]; simp) (by decide), ishift]; rfl
  rw [or_toNat _ _ 16 (by rw [ge]; omega) (by rw [tag]; omega), ge, tag]; unfold onodeWord wordAH; ring

theorem pathNat (i : Fin LAYERS) : (WN (pathStart i)).toNat = pathStart i := toNat_ofNat_lt (by have := (bounds i).2.2.2.1; omega)
theorem pathNe (i : Fin LAYERS) : WN (pathStart i) ≠ (0 : Word) := by
  intro eq; have h := pathNat i; rw [eq] at h; change 0 = pathStart i at h
  have := (bounds i).2.2.1; unfold pathStart at h; omega

structure RedArgs (i : Fin LAYERS) (s : MachineState) (ch : Choice) (v : MachineState) : Prop where
  height : REDUCE.hh v = ht i
  sel : REDUCE.sel v = machineSel ch
  path : v.getReg .x13 = pathPtr i ch
  global : v.getReg .x14 = WN (base i s)
  tag : v.getReg .x15 = (WN i <<< 8) ||| 4
  se : v.getReg .x16 = 16
  sy : v.getReg .x17 = 24

theorem RedArgs.pre {i : Fin LAYERS} {s v : MachineState} {ch : Choice} (a : RedArgs i s ch v) (p : Pre i ch s)
    (z : ∀ j < 3, v.getMem (WN (232+8*j)) = 0) (link : (v.getReg .x4).toNat % 2 = 0) : REDUCE.Pre (words i s) v := by
  refine ⟨a.height ▸ (bounds i).1, ?_, z 0 (by decide), z 1 (by decide), z 2 (by decide), ?_, link⟩
  · intro e y _ he hy; rw [a.height] at he hy
    have n : 2^(ht i-e) ≤ size i := Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
    have tau := p.tau; rw [Nat.add_mul, Nat.one_mul] at tau
    have sizepos : 0 < size i := Nat.two_pow_pos _
    have bg : base i s+size i ≤ 2^40 := tau
    have d := Nat.div_le_self (base i s) (2^e); have hl := (bounds i).1
    rw [REDUCE.mword, a.global, a.se, a.sy, a.tag]
    exact nodeLayout i _ e y (by omega) (by omega) (by omega)
  · rw [a.path, a.sel, a.height]
    cases ch with
    | none => exact fun ne => (ne rfl).elim
    | some pair =>
      obtain ⟨n,ds⟩ := pair; intro _
      simp only [pathPtr, pathNat]
      exact ⟨by have := (bounds i).2.2.1; unfold pathStart; omega, (bounds i).2.2.2.1, (bounds i).2.2.2.2.1, (p.record n ds rfl).1⟩

theorem RedArgs.writes {i : Fin LAYERS} {s v : MachineState} {ch : Choice} (a : RedArgs i s ch v) (x : Word) :
    REDUCE.Wr v x ↔ (Rv.NB.sub 0 40).contains x ∨ lvPrefix (size i) x ∨
      (ch.isSome = true ∧ pathStart i ≤ x.toNat ∧ x.toNat < pathStart i+16*ht i) := by
  unfold REDUCE.Wr; rw [a.height,a.path]; cases ch with
  | none => simp [pathPtr, lvPrefix]
  | some pair => simp only [pathPtr, pathNat, Option.isSome_some, true_and, lvPrefix]; have := pathNe i; tauto

theorem RedArgs.pp {i : Fin LAYERS} {s v : MachineState} {ch : Choice} (a : RedArgs i s ch v) :
    REDUCE.pp v = if ch.isSome then 9 else 0 := by
  rw [REDUCE.pp,a.path]; cases ch with
  | none => rfl
  | some pair => exact if_neg (pathNe i)

theorem redCall {image : Image} (B : Blocks image) (H : Hash) (i : Fin LAYERS) (s : MachineState) (ch : Choice)
    (p : Pre i ch s) (t : MachineState) (pc : t.pc = B.entry+0x58) (inv : Inv H i s ch (size i) t) :
    ∃ v, Steps image t 10 10 v ∧ v.pc = B.red.entry ∧ v.getReg .x4 = B.entry+0x80 ∧
      RedArgs i s ch v ∧ REDUCE.Pre (words i s) v ∧ REDUCE.leavesOf v = leaves H i s ch ∧
      RegsPreserved t v clob ∧ ∀ x, v.getMem x = t.getMem x := by
  have x21 := inv.regs .x21 (by decide)
  have loaded := inv.loaded p (Nat.le_refl _)
  obtain ⟨v, st, pv, v4, v24, v27, v13, v14, v15, v16, v17, rg, mm⟩ := B.callRed t pc
    (by
      have hE : OTSKEY.EntryAt i (t.getReg .x21) t := by rw [x21]; exact loaded
      have h0 := OTSKEY.entry_obl hE 0 (by decide) (by decide)
      have h2 := OTSKEY.entry_obl hE 2 (by decide) (by decide)
      exact ⟨h0.2, h2⟩)
  have a : RedArgs i s ch v := by
    refine ⟨?_, ?_, v13.trans inv.x19, v14.trans inv.x23, ?_, v16, v17⟩
    · rw [REDUCE.hh, v24, entry_height i t x21 loaded, toNat_ofNat_lt (by have := (bounds i).1; omega)]
    · rw [REDUCE.sel, v27, inv.x18, toNat_ofNat_lt (machineSel_lt p)]
    · rw [v15, OTSKEY.entry_i i t x21 loaded]
  have z (j : ℕ) (hj : j < 3) : v.getMem (WN (232+8*j)) = 0 := by
    rw [mm, inv.unchangedNat (Nat.le_refl _) (232+8*j) (by omega), p.nbz j hj]
  refine ⟨v, st, pv, v4, a, a.pre p z (by rw [v4]; exact B.even80), ?_, OTSKEY.regs_mono rg (by decide), mm⟩
  rw [REDUCE.leavesOf, a.height]; apply List.map_congr_left; intro j hj
  exact (REDUCE.agrees128 mm _).trans (inv.lv j (List.mem_range.mp hj))

end ShrincsGolfCandidate.BigRung.M.Tree.STREE
