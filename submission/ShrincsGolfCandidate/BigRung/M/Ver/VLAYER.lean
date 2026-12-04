/-
M.Ver.VLAYER (VERIFY-M). The contract of VLAYER (CONTRACTS.md 5, level ra; 77 instructions, link ra):
from the precondition `Pre i` (layer index in a0, sp = the data table, the table loaded, idx < 2^39 at IDX,
the never-written zero words of DB/NB/CB/PB, an even return address), VLAYER asks exactly the inputs of one
layer of the verifier, `prog s i = layerProg i q M ctr vals P` (the layer digest; on DECODE rejection nothing
more; else the `l` chain walks, OPK, the climb), returns a0 = 0 with the next message in NB[8..23] iff the
layer program returns `some`, writes only DB[0..31], NB[0..39], CB[0..47], PB[0..399], XD, and changes no
register but those of `clobbers` (ra, sp, tp, s0, s1 are kept). Costs: at most 8,000 steps and 64,000 cycles.
-/
import ShrincsGolfCandidate.BigRung.M.Ver.VLAYEROpk

namespace ShrincsGolfCandidate.BigRung.M.Ver.VLAYER

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.BigRung.Rv (Reaches RegsPreserved Frame Region CB PB NB DB XD read128 lo64 hi64 DATA)
open ShrincsGolfCandidate.BigRung.Spec (LAYERS layer frozen)

/-! ### The layer program, by outcome -/

theorem decode_some (i : Fin LAYERS) (a : BitVec 256)
    (h : Spec.AcceptWords (layer i) (Spec.lowWord a) (Spec.highWord a)) :
    Spec.decodeDigits (frozen.layer i) a =
      some ((List.range (layer i).chains).map (Spec.wordDigit (layer i) (Spec.lowWord a) (Spec.highWord a))) := by
  have ok := Dig.DECODE.layerOk i
  rw [Spec.decode_bridge, Spec.decode_eq _ (by have := ok.radix_pos; omega) ok.split_le, if_pos (show Spec.LayerAccept _ a from h)]
  rfl

theorem decode_none (i : Fin LAYERS) (a : BitVec 256)
    (h : ¬ Spec.AcceptWords (layer i) (Spec.lowWord a) (Spec.highWord a)) :
    Spec.decodeDigits (frozen.layer i) a = none := by
  have ok := Dig.DECODE.layerOk i
  rw [Spec.decode_bridge, Spec.decode_eq _ (by have := ok.radix_pos; omega) ok.split_le, if_neg (show ¬ Spec.LayerAccept _ a from h)]

theorem prog_reject (H : Hash) (i : Fin LAYERS) (s : MachineState)
    (h : ¬ Spec.AcceptWords (layer i)
      (Spec.lowWord (H (Spec.layerInput i (qOf s i) (read128 s 0xc8) (ctrOf s i))))
      (Spec.highWord (H (Spec.layerInput i (qOf s i) (read128 s 0xc8) (ctrOf s i))))) :
    Spec.qtrace H (prog s i) = [Spec.layerInput i (qOf s i) (read128 s 0xc8) (ctrOf s i)] ∧
      Spec.eval H (prog s i) = none := by
  have hd := decode_none i _ h
  unfold prog layerProg
  rw [Spec.qtrace_bind, Spec.eval_bind, Spec.eval_ask, Spec.qtrace_ask, hd]
  simp

theorem mapM_congr' {β γ : Type} {f g : β → Spec.Prog γ} : ∀ (l : List β), (∀ x ∈ l, f x = g x) →
    l.mapM f = l.mapM g
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.mapM_cons, List.mapM_cons, h x (by simp), mapM_congr' xs (fun y hy => h y (by simp [hy]))]

theorem getD_map_range {α : Type} (n : ℕ) (f : ℕ → α) (d : α) (c : ℕ) (hc : c < n) :
    ((List.range n).map f).getD c d = f c := by
  simp [hc]

/-- The accepted layer: the walks are the loop's `walkJ`, then OPK and the climb. -/
theorem prog_accept (H : Hash) (i : Fin LAYERS) (s t₀ : MachineState) (w0 : Word)
    (hw0 : w0.toNat = Spec.wordAH 2 i 0 (qOf s i))
    (hval : ∀ c < (layer i).chains, valAt t₀ ((le i).slot + 16 * c) ((le i).extraBit + c) =
      valAt s ((le i).slot + 16 * c) ((le i).extraBit + c))
    (h : Spec.AcceptWords (layer i)
      (Spec.lowWord (H (Spec.layerInput i (qOf s i) (read128 s 0xc8) (ctrOf s i))))
      (Spec.highWord (H (Spec.layerInput i (qOf s i) (read128 s 0xc8) (ctrOf s i))))) :
    let a := H (Spec.layerInput i (qOf s i) (read128 s 0xc8) (ctrOf s i))
    let xs := Spec.wordDigit (layer i) (Spec.lowWord a) (Spec.highWord a)
    let ends := (List.range (layer i).chains).map fun j => Spec.eval H (walkJ i w0 xs t₀ j)
    let b := H (Spec.packQuery (Spec.wordAH 3 i 0 (qOf s i)) ends)
    Spec.qtrace H (prog s i) = Spec.layerInput i (qOf s i) (read128 s 0xc8) (ctrOf s i) ::
        (((List.range (layer i).chains).flatMap fun j => Spec.qtrace H (walkJ i w0 xs t₀ j)) ++
          Spec.packQuery (Spec.wordAH 3 i 0 (qOf s i)) ends ::
            Spec.qtrace H (Spec.climb (Spec.onodeWord i) (qOf s i) (pathOf s i) 0 (Spec.T128 b) (layer i).height)) ∧
      Spec.eval H (prog s i) = some (Spec.eval H
        (Spec.climb (Spec.onodeWord i) (qOf s i) (pathOf s i) 0 (Spec.T128 b) (layer i).height)) := by
  intro a xs ends b
  have hd : Spec.decodeDigits (frozen.layer i) (H (Spec.layerInput i (qOf s i) (read128 s 0xc8) (ctrOf s i))) =
      some ((List.range (layer i).chains).map xs) := decode_some i _ h
  have hwalk : ∀ c ∈ List.range (frozen.layer i).l,
      Spec.walk (Spec.wordAH 2 i 0 (qOf s i)) c ((frozen.layer i).radix c - 1 -
          (((List.range (layer i).chains).map xs).getD c 0))
        ((valsOf s i).getD c 0) (((List.range (layer i).chains).map xs).getD c 0) = walkJ i w0 xs t₀ c := by
    intro c hc
    rw [List.mem_range, frozen_l] at hc
    rw [getD_map_range _ _ _ _ hc, valsOf, getD_map_range _ _ _ _ hc, frozen_radix i c hc, walkJ, hw0, hval c hc]
  have hmap : (List.range (frozen.layer i).l).mapM (fun c =>
      Spec.walk (Spec.wordAH 2 i 0 (qOf s i)) c ((frozen.layer i).radix c - 1 -
          (((List.range (layer i).chains).map xs).getD c 0))
        ((valsOf s i).getD c 0) (((List.range (layer i).chains).map xs).getD c 0)) =
      (List.range (layer i).chains).mapM (walkJ i w0 xs t₀) := by
    rw [mapM_congr' _ hwalk, frozen_l]
  unfold prog layerProg
  rw [Spec.qtrace_bind, Spec.eval_bind, Spec.eval_ask, Spec.qtrace_ask]
  simp only [hd]
  rw [hmap, frozen_h]
  simp only [Spec.qtrace_bind, Spec.eval_bind, Spec.qtrace_ask, Spec.eval_ask, Spec.qtrace_mapM,
    Spec.eval_mapM, Spec.qtrace_pure, Spec.eval_pure, List.append_nil, List.cons_append, List.nil_append]
  exact ⟨by rw [List.flatMap_def], rfl⟩


/-! ### The accepted path -/

/-- Two words differ: compare their numbers. -/
macro "wne" : tactic => `(tactic| (intro e; have hwne := congrArg BitVec.toNat e; first | (simp only [BitVec.toNat_ofNat] at hwne; omega) | (simp at hwne; omega)))

section
variable {image : Image} (B : Blocks image)

theorem E_word (i : Fin LAYERS) (t : MachineState) (hl : Image.Loaded t) (k : ℕ) (hk : k < 11) :
    BigRung.Rv.hw (t.getMem (E i + BitVec.ofNat 64 (8 * (k / 4)))) (k % 4) =
      BitVec.ofNat 64 ((le i).fields.getD k 0) := entry_word i t hl k hk

theorem loaded_of_frame (s t : MachineState) (hl : Image.Loaded s)
    (h : ∀ a : Word, 1384 ≤ a.toNat → t.getMem a = s.getMem a) : Image.Loaded t := by
  intro j hj
  rw [h _ (by rw [toNat_ofNat_lt (by simp only [DATA]; omega)]; simp only [DATA]; omega)]
  exact hl j hj

theorem high_of_frame (s t : MachineState) (h : ∀ a, ¬ Writes a → t.getMem a = s.getMem a) (a : Word)
    (ha : 1384 ≤ a.toNat) : t.getMem a = s.getMem a := h a (by
  simp only [Writes, Region.contains, Region.sub, DB, NB, CB, PB, XD]; omega)

/-- From the rejection test (accepted) through the chain loop. -/
theorem to_loop_end (H : Hash) (i : Fin LAYERS) (s t : MachineState) (hs : Pre i s) {counter : Nat} (hT : AtTest B H i s t counter)
    {cost : Nat} (hbr : Steps image t cost cost (t.setPC (B.entry + 112)))
    (hacc : Spec.AcceptWords (layer i) (t.getMem 0xc8).toNat (t.getMem 0xd0).toNat) :
    ∃ t₀ u, Reaches H image t u (cost+10 + loopSteps (Spec.wordDigit (layer i) (t.getMem 0xc8).toNat
          (t.getMem 0xd0).toNat) 0 (layer i).chains)
        (cost+10 + loopCycles (Spec.wordDigit (layer i) (t.getMem 0xc8).toNat (t.getMem 0xd0).toNat) 0 (layer i).chains)
        ((List.range' 0 (layer i).chains).flatMap fun j => Spec.qtrace H (walkJ i
          (BinOp.eval .or (s4 i (qOf s i)) 2) (Spec.wordDigit (layer i) (t.getMem 0xc8).toNat
            (t.getMem 0xd0).toNat) t₀ j)) ∧
      u.pc = B.entry + 256 ∧
      LoopInv H i (Spec.wordDigit (layer i) (t.getMem 0xc8).toNat (t.getMem 0xd0).toNat)
        (BinOp.eval .or (s4 i (qOf s i)) 2) t₀ (layer i).chains u ∧
      (∀ a : Word, 1384 ≤ a.toNat → t₀.getMem a = s.getMem a) ∧
      t₀.getMem 832 = BinOp.eval .or (s4 i (qOf s i)) 3 ∧
      (∀ a, ¬ Writes a → t₀.getMem a = s.getMem a) ∧
      t₀.getMem 0xc8 = t.getMem 0xc8 ∧ t₀.getMem 0xd0 = t.getMem 0xd0 ∧
      RegsPreserved t t₀ [.x6, .x14, .x15, .x16] ∧ t₀.getReg .x18 = E i := by
  obtain ⟨hh, hl', hw, ho, hl1, hl24, hh10, hw2, hw37, ho30, ho10, hs1, hs2, hs16, heb, hcb1, hcb2, hop1,
    hop2, hop3, hop4⟩ := consts i
  have hD : DATA.base = 16776576 := rfl
  have hi4 : (i : ℕ) < 4 := i.isLt
  have hloadt : Image.Loaded t := loaded_of_frame s t hs.loaded (high_of_frame s t hT.frame)
  set t' := t.setPC (B.entry + 112) with ht'
  have fL : BigRung.Rv.hw (t'.getMem (E i)) 2 = BitVec.ofNat 64 (layer i).chains := by
    have := entry_word0 i t hloadt 2 (by norm_num); rw [← hl']; exact this
  have hbm : bmA t' = BitVec.ofNat 64 (840 + 16 * (layer i).chains) := by
    rw [bmA, show t'.getReg .x18 = E i from hT.x18, fL, sll4 _ (by omega)]
    exact (ofNat_add _ 840 (by omega)).trans (congrArg _ (Nat.add_comm _ _))
  have e8 : E i + 8 = BitVec.ofNat 64 (DATA.base + 512 + 24 * i + 8) := E_add i 8 (by norm_num)
  have e14 : E i + 14 = BitVec.ofNat 64 (DATA.base + 512 + 24 * i + 14) := E_add i 14 (by norm_num)
  have e12 : E i + 12 = BitVec.ofNat 64 (DATA.base + 512 + 24 * i + 12) := E_add i 12 (by norm_num)
  have e4 : E i + 4 = BitVec.ofNat 64 (DATA.base + 512 + 24 * i + 4) := E_add i 4 (by norm_num)
  have e0 : E i + 0 = BitVec.ofNat 64 (DATA.base + 512 + 24 * i + 0) := E_add i 0 (by norm_num)
  have hobl : OblD t' := by
    rw [OblD, hbm, show t'.getReg .x18 = E i from hT.x18, e8, e14, e12, e4, e0]
    have v8 : ∀ n, n % 8 = 0 → n + 8 ≤ 2 ^ 24 → accessValid (BitVec.ofNat 64 n) 8 = true := by
      intro n h1 h2
      have hn : (BitVec.ofNat 64 n).toNat = n := toNat_ofNat_lt (by omega)
      simp only [accessValid, rangeValid, MEMORY_BYTES, Bool.and_eq_true, decide_eq_true_eq, hn]
      omega
    have v2 : ∀ n, n % 2 = 0 → n + 2 ≤ 2 ^ 24 → accessValid (BitVec.ofNat 64 n) 2 = true := by
      intro n h1 h2
      have hn : (BitVec.ofNat 64 n).toNat = n := toNat_ofNat_lt (by omega)
      simp only [accessValid, rangeValid, MEMORY_BYTES, Bool.and_eq_true, decide_eq_true_eq, hn]
      omega
    have lt : ∀ k, k < 100 → DATA.base + 512 + 24 * i + k < 2 ^ 64 := fun k hk => by rw [hD]; omega
    have nl : ∀ k m, k < 100 → m < 2000 → BitVec.ofNat 64 (DATA.base + 512 + 24 * i + k) ≠ BitVec.ofNat 64 m :=
      fun k m hk hm => ofNat_ne (lt k hk) (by omega) (by rw [hD]; omega)
    exact ⟨nl 8 128 (by norm_num) (by norm_num), nl 8 832 (by norm_num) (by norm_num),
      nl 8 _ (by norm_num) (by omega), v2 _ (by rw [hD]; omega) (by rw [hD]; omega),
      nl 8 128 (by norm_num) (by norm_num), nl 8 832 (by norm_num) (by norm_num),
      nl 8 _ (by norm_num) (by omega), v2 _ (by rw [hD]; omega) (by rw [hD]; omega),
      v8 _ (by omega) (by omega),
      nl 0 128 (by norm_num) (by norm_num), nl 0 832 (by norm_num) (by norm_num),
      E_align i, v2 _ (by rw [hD]; omega) (by rw [hD]; omega)⟩
  obtain ⟨t₀, hst₀, hpc₀, h14, h15, h16, hreg₀, hmem₀⟩ := B.setup t' rfl hobl
  have r₀ := Reaches.of_steps (H := H) hst₀
  have h18₀ : t₀.getReg .x18 = E i := by rw [hreg₀ .x18 (by decide)]; exact hT.x18
  rw [hbm] at hmem₀
  have fS : BigRung.Rv.hw (t'.getMem (E i + 8)) 2 = BitVec.ofNat 64 (le i).slot := E_word i t hloadt 6 (by norm_num)
  have fB : BigRung.Rv.hw (t'.getMem (E i + 8)) 3 = BitVec.ofNat 64 (le i).extraBit := E_word i t hloadt 7 (by norm_num)
  have hm0 : ∀ a, a ≠ BitVec.ofNat 64 (840 + 16 * (layer i).chains) → a ≠ 832 → a ≠ 128 →
      t₀.getMem a = t.getMem a := fun a h1 h2 h3 => by rw [hmem₀, if_neg h1, if_neg h2, if_neg h3]; rfl
  have hhigh : ∀ a : Word, 1384 ≤ a.toNat → t₀.getMem a = s.getMem a := fun a ha => by
    rw [hm0 a (by rintro rfl; rw [toNat_ofNat_lt (by omega)] at ha; omega)
      (by rintro rfl; exact absurd ha (by decide)) (by rintro rfl; exact absurd ha (by decide)),
      high_of_frame s t hT.frame a ha]
  have hxs : ∀ c < (layer i).chains, Spec.wordDigit (layer i) (t.getMem 0xc8).toNat (t.getMem 0xd0).toNat c <
      (layer i).radix := by
    intro c _; unfold Spec.wordDigit; split_ifs <;> exact Nat.mod_lt _ (by omega)
  have hst : Start i (Spec.wordDigit (layer i) (t.getMem 0xc8).toNat (t.getMem 0xd0).toNat) t₀ := by
    refine ⟨h18₀, loaded_of_frame s t₀ hs.loaded hhigh, ?_, hxs⟩
    intro j hj
    rw [← hT.digits hacc j hj]
    simp only [MachineState.getByte]
    have hal : (alignToDword (Dig.DECODE.xdAddr j)).toNat = (1352 + j) / 8 * 8 := by
      rw [Lib.align_eq, Dig.DECODE.xdAddr_toNat j (by omega), toNat_ofNat_lt (by omega)]
    rw [hm0 _ (by intro e; rw [e, toNat_ofNat_lt (by omega)] at hal; omega)
      (by intro e; rw [e] at hal; simp at hal; omega) (by intro e; rw [e] at hal; simp at hal; omega)]
  have hinv : LoopInv H i (Spec.wordDigit (layer i) (t.getMem 0xc8).toNat (t.getMem 0xd0).toNat)
      (BinOp.eval .or (s4 i (qOf s i)) 2) t₀ 0 t₀ := by
    refine ⟨h16, ?_, ?_, fun _ _ => rfl, fun j hj => absurd hj (by omega), ?_, ?_, ?_, ?_, fun _ _ => rfl⟩
    · rw [h14, show t'.getReg .x18 = E i from hT.x18, fS]; simp
    · rw [h15, show t'.getReg .x18 = E i from hT.x18, fB]; simp
    · rw [hmem₀, if_pos rfl]; rfl
    · rw [hmem₀, if_neg (by wne), if_neg (by decide), if_pos rfl,
        show t'.getReg .x20 = t.getReg .x20 from rfl, hT.x20]
    · rw [hm0 _ (by wne) (by decide) (by decide), hT.nb _ (by decide) (by decide) (by decide)]
      exact hs.zCB.1
    · rw [hm0 _ (by wne) (by decide) (by decide), hT.nb _ (by decide) (by decide) (by decide)]
      exact hs.zCB.2
  obtain ⟨u, ru, hpcu, hIu⟩ := loop B H i _ (BinOp.eval .or (s4 i (qOf s i)) 2) t₀ hst (layer i).chains 0 t₀
    (by omega) (by omega) hpc₀ hinv
  refine ⟨t₀, u, ((Reaches.of_steps hbr).trans (r₀.trans ru)).of_eq (by ring) (by ring) (by simp), hpcu, hIu,
    hhigh, ?_, ?_, ?_, ?_, ?_, h18₀⟩
  · rw [hmem₀, if_neg (by wne), if_pos rfl, show t'.getReg .x20 = t.getReg .x20 from rfl,
      hT.x20]
  · intro a ha
    have h1 : a ≠ BitVec.ofNat 64 (840 + 16 * (layer i).chains) := by
      rintro rfl; apply ha; right; right; right; left
      simp only [Region.contains, Region.sub, PB]; rw [toNat_ofNat_lt (by omega)]; omega
    have h2 : a ≠ 832 := by rintro rfl; exact ha (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))
    have h3 : a ≠ 128 := by rintro rfl; exact ha (Or.inr (Or.inr (Or.inl (by decide))))
    rw [hm0 a h1 h2 h3, hT.frame a ha]
  · exact hm0 _ (by wne) (by decide) (by decide)
  · exact hm0 _ (by wne) (by decide) (by decide)
  · intro r hr; rw [hreg₀ r hr]; rfl

theorem chains_blocks (i : Fin LAYERS) :
    ((layer i).chains = 23 ∧ Spec.opkBlocks (layer i) = 6) ∨ ((layer i).chains = 24 ∧ Spec.opkBlocks (layer i) = 7) := by
  revert i; decide

theorem s4_mask (i q : ℕ) (hi : i < 4) (hq : q < 2 ^ 39) :
    BinOp.eval .or (BinOp.eval .and (s4 i q) 2047) 4 = BitVec.ofNat 64 (4 + 256 * i) := by
  apply BitVec.eq_of_toNat_eq
  have h0 : (s4 i q).toNat = 2 ^ 8 * i + 2 ^ 24 * q := s4_toNat i q hi hq
  have h1 : (BinOp.eval .and (s4 i q) 2047).toNat = 256 * i := by
    show ((s4 i q) &&& 2047).toNat = _
    rw [BitVec.toNat_and, h0, show (2047 : Word).toNat = 2 ^ 11 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  show ((BinOp.eval .and (s4 i q) 2047) ||| BitVec.ofNat 64 4).toNat = _
  rw [or_low _ _ 8 (by norm_num) (by rw [toNat_ofNat_lt (by norm_num)]; norm_num) (by rw [h1]; omega), h1,
    toNat_ofNat_lt (by norm_num), toNat_ofNat_lt (by omega)]
  ring

set_option maxHeartbeats 1000000 in
/-- From the chain loop's exit through OPK, CLIMB and the return. -/
theorem from_loop_end (H : Hash) (i : Fin LAYERS) (s t t₀ u : MachineState) (xs : ℕ → ℕ) (w0 : Word)
    (hs : Pre i s) {counter : Nat} (hT : AtTest B H i s t counter)
    (hpcu : u.pc = B.entry + 256) (hI : LoopInv H i xs w0 t₀ (layer i).chains u)
    (h832 : t₀.getMem 832 = BinOp.eval .or (s4 i (qOf s i)) 3)
    (hfr₀ : ∀ a, ¬ Writes a → t₀.getMem a = s.getMem a)
    (hreg₀ : RegsPreserved t t₀ [.x6, .x14, .x15, .x16]) (h18₀ : t₀.getReg .x18 = E i) :
    let ends := (List.range (layer i).chains).map fun j => Spec.eval H (walkJ i w0 xs t₀ j)
    let b := H (Spec.packQuery (Spec.wordAH 3 i 0 (qOf s i)) ends)
    ∃ v k c, Reaches H image u v k c (Spec.packQuery (Spec.wordAH 3 i 0 (qOf s i)) ends ::
        Spec.qtrace H (Spec.climb (Spec.onodeWord i) (qOf s i) (pathOf s i) 0 (Spec.T128 b) (layer i).height)) ∧
      k ≤ 306 ∧ c ≤ 2505 ∧ v.pc = s.getReg .x1 ∧ v.getReg .x10 = 0 ∧
      read128 v 0xc8 = Spec.eval H (Spec.climb (Spec.onodeWord i) (qOf s i) (pathOf s i) 0 (Spec.T128 b)
        (layer i).height) ∧
      (∀ a, ¬ Writes a → v.getMem a = s.getMem a) ∧ RegsPreserved s v clobbers ∧
      v.getMem 176 = 0 ∧ v.getMem 184 = 0 := by
  intro ends b
  obtain ⟨hh, hl', hw, ho, hl1, hl24, hh10, hw2, hw37, ho30, ho10, hs1, hs2, hs16, heb, hcb1, hcb2, hop1,
    hop2, hop3, hop4⟩ := consts i
  have hD : DATA.base = 16776576 := rfl
  have hi4 : (i : ℕ) < 4 := i.isLt
  have hqlt : qOf s i < 2 ^ 39 := lt_of_le_of_lt (Nat.div_le_self _ _) hs.idx
  -- memory of u
  have hu_s : ∀ a, ¬ Writes a → ¬ CB.contains a → (a.toNat < 840 ∨ 840 + 16 * (layer i).chains + 8 ≤ a.toNat) →
      u.getMem a = s.getMem a := fun a h1 h2 h3 => by rw [hI.frame a ⟨h2, h3⟩, hfr₀ a h1]
  have hloadu : Image.Loaded u := loaded_of_frame s u hs.loaded (fun a ha => hu_s a (by
    simp only [Writes, Region.contains, Region.sub, DB, NB, CB, PB, XD]; omega)
    (by simp only [Region.contains, CB]; omega) (Or.inr (by omega)))
  have h18u : u.getReg .x18 = E i := by rw [hI.regs .x18 (by decide), h18₀]
  have hreg_u : ∀ r, r ∉ [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x28, .x29, .x30, .x31, .x18,
      .x19, .x20] → u.getReg r = s.getReg r := fun r hr => by
    rw [hI.regs r (fun hm => hr (by simp [iterClob] at hm ⊢; tauto)), hreg₀ r (fun hm => hr (by simp at hm ⊢; tauto)),
      hT.regs r (fun hm => hr (by simp at hm ⊢; tauto))]
  have h19u : u.getReg .x19 = BitVec.ofNat 64 (qOf s i) := by
    rw [hI.regs .x19 (by decide), hreg₀ .x19 (by decide), hT.x19]
  have h20u : u.getReg .x20 = s4 i (qOf s i) := by
    rw [hI.regs .x20 (by decide), hreg₀ .x20 (by decide), hT.x20]
  -- OPK
  obtain ⟨v₁, hst₁, hpc₁, h10₁, h11₁, h31₁, hreg₁, hmem₁⟩ := B.opk u hpcu (by
    rw [h18u]; exact ⟨E_align i, E_valid2 i 16 (by norm_num) (by norm_num)⟩)
  have r₁ := Reaches.of_steps (H := H) hst₁
  have fO : BigRung.Rv.hw (u.getMem (E i + 16)) 0 = BitVec.ofNat 64 (le i).opkLength := E_word i u hloadu 8 (by norm_num)
  rw [h18u, fO] at h11₁
  have hlen : ((le i).opkLength : ℕ) < 2 ^ 64 := by omega
  obtain ⟨v₂, r₂, hpc₂, hpost₂⟩ := (Lib.HN.contract B.hn H).call r₁ hpc₁
    ⟨by rw [h11₁, toNat_ofNat_lt hlen]; omega, by rw [h11₁, toNat_ofNat_lt hlen]; omega,
      by rw [h10₁]; decide, by rw [h10₁, h11₁, toNat_ofNat_lt hlen, show (832 : Word).toNat = 832 from rfl]; simp only [MEMORY_BYTES]; omega,
      by rw [h31₁]; exact B.even268⟩
  rw [h31₁] at hpc₂
  have hblk : Lib.HN.blocks v₁ = Spec.opkBlocks (layer i) - 1 := by
    rw [Lib.HN.blocks, h11₁, toNat_ofNat_lt hlen, hop1]; omega
  have hq : Lib.HN.query v₁ = Spec.packQuery (Spec.wordAH 3 i 0 (qOf s i)) ends := by
    rw [Lib.HN.query, hblk, h10₁, show Spec.opkBlocks (layer i) - 1 + 1 = Spec.opkBlocks (layer i) by omega]
    apply opk_query i (qOf s i) hqlt (fun j => Spec.eval H (walkJ i w0 xs t₀ j)) v₁
    · rw [hmem₁, hI.frame 832 ⟨by decide, Or.inl (by decide)⟩, h832]
    · intro j hj; rw [hmem₁, hmem₁]; exact hI.slots j hj
    · rw [hmem₁, hI.bm]; rfl
    · intro k hk
      have hcb := chains_blocks i
      have hk6 : k < 6 := by omega
      have ha : 848 + 16 * (layer i).chains + 8 * k = 1232 + 8 * k := by omega
      rw [hmem₁, ha, hu_s _ ?_ ?_ (Or.inr ?_)]
      · exact hs.zPB k hk6
      all_goals simp only [Writes, Region.contains, Region.sub, DB, NB, CB, PB, XD, toNat_ofNat_lt (show 1232 + 8 * k < 2 ^ 64 by omega)]
      all_goals omega
  -- path setup, CLIMB
  have h18₂ : v₂.getReg .x18 = E i := by
    rw [hpost₂.regs .x18 (by decide), hreg₁ .x18 (by decide), h18u]
  obtain ⟨v₃, hst₃, hpc₃, h10₃, h11₃, h12₃, h13₃, h14₃, h15₃, h3₃, hreg₃, hmem₃⟩ := B.path v₂ hpc₂ (by
    rw [h18₂]; exact ⟨E_align i, E_valid2 i 2 (by norm_num) (by norm_num)⟩)
  have r₃ := Reaches.of_steps (H := H) hst₃
  have hm₂ : ∀ a, ¬ (NB.sub 8 32).contains a → v₂.getMem a = u.getMem a := fun a h => by
    rw [hpost₂.frame a h, hmem₁]
  have hm₃u : ∀ a, ¬ (NB.sub 8 32).contains a → v₃.getMem a = u.getMem a := fun a h => by rw [hmem₃, hm₂ a h]
  have fH : BigRung.Rv.hw (v₂.getMem (E i)) 1 = BitVec.ofNat 64 (layer i).height := by
    rw [hm₂ _ (by
      simp only [Region.contains, Region.sub, NB]
      rw [E_toNat, hD]; omega)]
    have := entry_word0 i u hloadu 1 (by norm_num); rw [← hh]; exact this
  rw [h18₂, fH] at h12₃
  have h14₂ : v₂.getReg .x14 = BitVec.ofNat 64 ((le i).slot + 16 * (layer i).chains) := by
    rw [hpost₂.regs .x14 (by decide), hreg₁ .x14 (by decide), hI.x14]
  rw [h14₂] at h15₃
  have h19₂ : v₂.getReg .x19 = BitVec.ofNat 64 (qOf s i) := by
    rw [hpost₂.regs .x19 (by decide), hreg₁ .x19 (by decide), h19u]
  have h20₂ : v₂.getReg .x20 = s4 i (qOf s i) := by
    rw [hpost₂.regs .x20 (by decide), hreg₁ .x20 (by decide), h20u]
  rw [h19₂] at h11₃
  rw [h20₂, s4_mask i _ hi4 hqlt] at h10₃
  have hpos : CLIMB.pos v₃ = qOf s i := by rw [CLIMB.pos, h11₃, toNat_ofNat_lt (by omega)]
  have hhgt : CLIMB.hgt v₃ = (layer i).height := by rw [CLIMB.hgt, h12₃, toNat_ofNat_lt (by omega)]
  have hx15 : (v₃.getReg .x15).toNat = (le i).slot + 16 * (layer i).chains := by
    rw [h15₃, toNat_ofNat_lt (by omega)]
  have hpre : CLIMB.Pre (Spec.onodeWord i) (pathOf s i) v₃ := by
    refine ⟨by rw [hhgt]; omega, ?_, by rw [hx15]; omega, by rw [hx15]; omega,
      by rw [hx15, hhgt]; simp only [MEMORY_BYTES]; omega, ?_, ?_, ?_, ?_, by rw [h3₃]; exact B.even300⟩
    · intro e he1 he2
      rw [h10₃, h13₃, h14₃, hpos]
      exact onode_word i e _ hi4 (by rw [hhgt] at he2; omega) (lt_of_le_of_lt (Nat.div_le_self _ _) hqlt)
    · intro e he
      rw [hhgt] at he
      have ha : CLIMB.pathAddr v₃ e = BitVec.ofNat 64 ((le i).slot + 16 * (layer i).chains + 16 * e) := by
        rw [CLIMB.pathAddr, h15₃]; exact ofNat_add _ _ (by omega)
      rw [ha, pathOf, getD_map_range _ _ _ _ he]
      have hn : ∀ a : Word, 1384 ≤ a.toNat → v₃.getMem a = u.getMem a := fun a ha' => hm₃u a (by
        simp only [Region.contains, Region.sub, NB]; omega)
      have hlo : ∀ a : Word, 1384 ≤ a.toNat → u.getMem a = s.getMem a := fun a ha' => hu_s a (by
        simp only [Writes, Region.contains, Region.sub, DB, NB, CB, PB, XD]; omega)
        (by simp only [Region.contains, CB]; omega) (Or.inr (by omega))
      have e0 := toNat_ofNat_lt (n := (le i).slot + 16 * (layer i).chains + 16 * e) (by omega)
      have e8 : (BitVec.ofNat 64 ((le i).slot + 16 * (layer i).chains + 16 * e) + 8).toNat =
          (le i).slot + 16 * (layer i).chains + 16 * e + 8 := by
        rw [show BitVec.ofNat 64 ((le i).slot + 16 * (layer i).chains + 16 * e) + 8 =
          BitVec.ofNat 64 ((le i).slot + 16 * (layer i).chains + 16 * e + 8) from ofNat_add _ 8 (by omega),
          toNat_ofNat_lt (by omega)]
      simp only [read128]
      rw [hn _ (by omega), hn _ (by omega), hlo _ (by omega), hlo _ (by omega)]
    · rw [hm₃u 232 (by decide), hu_s 232 (by simp only [Writes, Region.contains, Region.sub, DB, NB, CB, PB, XD]; decide)
        (by decide) (Or.inl (by decide))]; exact hs.zNB.1
    · rw [hm₃u 240 (by decide), hu_s 240 (by simp only [Writes, Region.contains, Region.sub, DB, NB, CB, PB, XD]; decide)
        (by decide) (Or.inl (by decide))]; exact hs.zNB.2.1
    · rw [hm₃u 248 (by decide), hu_s 248 (by simp only [Writes, Region.contains, Region.sub, DB, NB, CB, PB, XD]; decide)
        (by decide) (Or.inl (by decide))]; exact hs.zNB.2.2
  obtain ⟨v₄, r₄, hpc₄, hpost₄⟩ := (CLIMB.contract B.climb H (Spec.onodeWord i) (pathOf s i)).call
    ((r₂.trans r₃)) hpc₃ hpre
  rw [h3₃] at hpc₄
  obtain ⟨v₅, hst₅, hpc₅, h10₅, hreg₅, hmem₅⟩ := B.ok v₄ hpc₄
  have r₅ := Reaches.of_steps (H := H) hst₅
  have r₆ := Reaches.of_steps (H := H) (ShrincsGolfCandidate.BigRung.Rv.Steps.ret (B.ret v₅ hpc₅))
  have hnode₃ : read128 v₃ 0xc8 = Spec.T128 b := by
    simp only [read128]
    rw [hmem₃, hmem₃]
    exact hpost₂.node.trans (by rw [hq]; rfl)
  have hreg_v : ∀ r, r ∉ clobbers → v₅.getReg r = s.getReg r := by
    intro r hr
    cases r <;> first | exact absurd (by decide) hr |
      (rw [hreg₅ _ (by decide), hpost₄.regs _ (by decide), hreg₃ _ (by decide), hpost₂.regs _ (by decide),
        hreg₁ _ (by decide), hreg_u _ (by decide)])
  refine ⟨_, _, _, ((r₄.trans r₅).trans r₆).of_eq rfl rfl ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hq, hhgt, hpos, hnode₃]; simp
  · have := CLIMB.steps_le v₃; rw [hhgt] at this; omega
  · have := CLIMB.cycles_le v₃; rw [hhgt] at this
    rw [hblk]; have hcb := chains_blocks i; rcases hcb with ⟨-, hb⟩ | ⟨-, hb⟩ <;> rw [hb] <;> omega
  · show (v₅.getReg .x1 &&& ~~~1#64) = _
    rw [hreg_v .x1 (by decide)]
    exact ShrincsGolfCandidate.BigRung.Rv.and_not_one_of_even hs.link
  · show (v₅.setPC _).getReg .x10 = 0
    rw [ShrincsGolfCandidate.BigRung.Rv.getReg_setPC, h10₅]
  · show read128 (v₅.setPC _) 0xc8 = _
    simp only [read128, ShrincsGolfCandidate.BigRung.Rv.getMem_setPC, hmem₅]
    have := hpost₄.node
    rw [hnode₃, hhgt, hpos] at this
    exact this
  · intro a ha
    show (v₅.setPC _).getMem a = _
    rw [ShrincsGolfCandidate.BigRung.Rv.getMem_setPC, hmem₅, hpost₄.frame a (fun h => ha (Or.inr (Or.inl h))),
      hm₃u a (fun h => ha (Or.inr (Or.inl (Region.contains_of_subset (by decide) h))))]
    by_cases hcb : CB.contains a
    · exact absurd (Or.inr (Or.inr (Or.inl hcb))) ha
    · by_cases hlow : a.toNat < 840 ∨ 840 + 16 * (layer i).chains + 8 ≤ a.toNat
      · exact hu_s a ha hcb hlow
      · exfalso; apply ha; right; right; right; left
        simp only [Region.contains, Region.sub, PB]; omega
  · intro r hr; exact hreg_v r hr
  · show (v₅.setPC _).getMem 176 = 0
    rw [ShrincsGolfCandidate.BigRung.Rv.getMem_setPC, hmem₅, hpost₄.frame 176 (by decide), hm₃u 176 (by decide)]
    exact hI.z176
  · show (v₅.setPC _).getMem 184 = 0
    rw [ShrincsGolfCandidate.BigRung.Rv.getMem_setPC, hmem₅, hpost₄.frame 184 (by decide), hm₃u 184 (by decide)]
    exact hI.z184

end


/-! ### The contract -/

theorem digitSum_le (i : Fin LAYERS) : (layer i).digitSum ≤ 414 := by revert i; decide

theorem loopSteps_eq (xs : ℕ → ℕ) : ∀ n, loopSteps xs 0 n = 45 * n + 15 * ∑ j ∈ Finset.range n, xs j
  | 0 => rfl
  | n + 1 => by
    rw [loopSteps, List.range'_concat, List.map_append, List.sum_append, ← loopSteps, loopSteps_eq xs n,
      Finset.sum_range_succ]
    simp; ring

theorem loopCycles_eq (xs : ℕ → ℕ) : ∀ n, loopCycles xs 0 n = 45 * n + 144 * ∑ j ∈ Finset.range n, xs j
  | 0 => rfl
  | n + 1 => by
    rw [loopCycles, List.range'_concat, List.map_append, List.sum_append, ← loopCycles, loopCycles_eq xs n,
      Finset.sum_range_succ]
    simp; ring

/-- What VLAYER leaves. -/
structure Post (H : Hash) (i : Fin LAYERS) (s t : MachineState) : Prop where
  res : t.getReg .x10 = if (Spec.eval H (prog s i)).isSome then 0 else 1
  node : ∀ n, Spec.eval H (prog s i) = some n → read128 t 0xc8 = n
  frame : ∀ a, ¬ Writes a → t.getMem a = s.getMem a
  z176 : t.getMem 176 = 0
  z184 : t.getMem 184 = 0
  regs : RegsPreserved s t clobbers

section
variable {image : Image} (B : Blocks image)

/-- **VLAYER**: the inputs of one verifier layer, the next message or a rejection, at most 8,000 steps and
64,000 cycles. -/
theorem contract (legacy : LegacyGuard B) (H : Hash) (i : Fin LAYERS) : ∀ s, s.pc = B.entry → Pre i s →
    ∃ t k c, Reaches H image s t k c (Spec.qtrace H (prog s i)) ∧ k ≤ 8000 ∧ c ≤ 64000 ∧
      t.pc = s.getReg .x1 ∧ Post H i s t := by
  intro s hpc hs
  obtain ⟨hh, hl', hw, ho, hl1, hl24, hh10, hw2, hw37, ho30, ho10, hs1, hs2, hs16, heb, hcb1, hcb2, hop1,
    hop2, hop3, hop4⟩ := consts i
  have hi4 : (i : ℕ) < 4 := i.isLt
  have hqlt : qOf s i < 2 ^ 39 := lt_of_le_of_lt (Nat.div_le_self _ _) hs.idx
  obtain ⟨t, k, c, r, hk, hc, hT⟩ := pre_run B H i s hpc hs
  have hlo : (t.getMem 0xc8).toNat = Spec.lowWord (H (Spec.layerInput i (qOf s i) (read128 s 0xc8) (ctrOf s i))) := by
    rw [hT.w0]; rfl
  have hhi : (t.getMem 0xd0).toNat = Spec.highWord (H (Spec.layerInput i (qOf s i) (read128 s 0xc8) (ctrOf s i))) := by
    rw [hT.w1]; rfl
  by_cases hacc : Spec.AcceptWords (layer i) (t.getMem 0xc8).toNat (t.getMem 0xd0).toNat
  · have hbr := ShrincsGolfCandidate.BigRung.Rv.Steps.branch (legacy t hT.pc)
      (show classify (.base (.BNE .x10 .x0 0xc4)) = some (.branch .ne .x10 .x0 196) from rfl) rfl
    rw [hT.res, if_pos hacc, show CmpOp.eval .ne (0 : Word) (t.getReg .x0) = false from rfl, if_neg (by simp),
      hT.pc, B.pcAcc] at hbr
    obtain ⟨t₀, u, ru, hpcu, hIu, hhigh, h832, hfr₀, hc8, hd0, hreg₀, h18₀⟩ := to_loop_end B H i s t hs hT hbr hacc
    obtain ⟨v, k', c', rv, hk', hc', hpcv, h10v, hnode, hfrv, hregv, z1, z2⟩ :=
      from_loop_end B H i s t t₀ u _ _ hs hT hpcu hIu h832 hfr₀ hreg₀ h18₀
    have hw0 : (BinOp.eval .or (s4 i (qOf s i)) 2).toNat = Spec.wordAH 2 i 0 (qOf s i) := by
      have := ah_word i (qOf s i) 2 hi4 hqlt (by norm_num); exact this
    have hval : ∀ c < (layer i).chains, valAt t₀ ((le i).slot + 16 * c) ((le i).extraBit + c) =
        valAt s ((le i).slot + 16 * c) ((le i).extraBit + c) := fun c hc =>
      valAt_congr _ _ _ _ (by omega) (by omega) (by omega) (fun a ha => hhigh a (by omega))
    rw [hlo, hhi] at hacc
    obtain ⟨htr, hev⟩ := prog_accept H i s t₀ _ hw0 hval hacc
    rw [hlo, hhi] at ru hIu hnode rv
    have hsum := hacc.2.2
    refine ⟨v, _, _, (r.trans (ru.trans rv)).of_eq rfl rfl ?_, ?_, ?_, hpcv, ?_, ?_, hfrv, z1, z2, hregv⟩
    · rw [htr, List.range_eq_range']; simp
    · rw [loopSteps_eq, hsum]; have := digitSum_le i; omega
    · rw [loopCycles_eq, hsum]; have := digitSum_le i; omega
    · rw [hev, h10v]; rfl
    · intro n hn; rw [hev] at hn; cases hn; exact hnode
  · have hbr := ShrincsGolfCandidate.BigRung.Rv.Steps.branch (legacy t hT.pc)
      (show classify (.base (.BNE .x10 .x0 0xc4)) = some (.branch .ne .x10 .x0 196) from rfl) rfl
    rw [hT.res, if_neg hacc, show CmpOp.eval .ne (1 : Word) (t.getReg .x0) = true from rfl, if_pos rfl,
      hT.pc, B.pcRej] at hbr
    have hret := ShrincsGolfCandidate.BigRung.Rv.Steps.ret (B.ret (t.setPC (B.entry + 304)) rfl)
    rw [hlo, hhi] at hacc
    obtain ⟨htr, hev⟩ := prog_reject H i s hacc
    have hx1 : t.getReg .x1 = s.getReg .x1 := hT.regs .x1 (by decide)
    refine ⟨_, _, _, (r.trans ((Reaches.of_steps hbr).trans (Reaches.of_steps hret))).of_eq rfl rfl
      (by rw [htr]; simp), by omega, by omega, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · show ((t.setPC (B.entry + 304)).getReg .x1 &&& ~~~1#64) = _
      rw [ShrincsGolfCandidate.BigRung.Rv.getReg_setPC, hx1]
      exact ShrincsGolfCandidate.BigRung.Rv.and_not_one_of_even hs.link
    · show (t.setPC (B.entry + 304)).getReg .x10 = _
      rw [ShrincsGolfCandidate.BigRung.Rv.getReg_setPC, hT.res, if_neg (by rw [hlo, hhi]; exact hacc), hev]; rfl
    · intro n hn; rw [hev] at hn; cases hn
    · intro a ha; exact hT.frame a ha
    · show t.getMem 176 = 0; rw [hT.nb _ (by decide) (by decide) (by decide)]; exact hs.zCB.1
    · show t.getMem 184 = 0; rw [hT.nb _ (by decide) (by decide) (by decide)]; exact hs.zCB.2
    · intro r hr; show t.getReg r = _
      cases r <;> first | exact absurd (by decide) hr | exact hT.regs _ (by decide)

end

end ShrincsGolfCandidate.BigRung.M.Ver.VLAYER

#print axioms ShrincsGolfCandidate.BigRung.M.Ver.VLAYER.contract
