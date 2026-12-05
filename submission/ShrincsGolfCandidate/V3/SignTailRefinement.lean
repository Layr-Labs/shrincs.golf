import ShrincsGolfCandidate.V3.SignWire
import ShrincsGolfCandidate.V3.RvCommon

set_option Elab.async false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

namespace ShrincsGolfCandidate.V3.SignTailRefinement

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp Rv SignCommon Spec CounterWire SignWire

private def tailPtrState : SymState :=
  { SymState.init with regs := RegFile.init.set .x21 (.c 3040) }

private theorem tailPtrState_toState (s : MachineState) (pc : Word)
    (hp : s.pc = pc) (h21 : s.getReg .x21 = 3040) : tailPtrState.toState s pc = s := by
  rw [← hp]
  apply MachineState.ext' <;> try rfl
  funext r
  cases r
  all_goals first | rfl | exact h21.symm

shrincs_block packTail01 := pathRun {} Images.signImage 0x2164 55 0x20a0 SymState.init
shrincs_block packTailPrep := pathRun {} Images.signImage 0x218c 12 0x2164 SymState.init
shrincs_block packTail2 := pathRun {} Images.signImage 0x21f8 30 0x218c tailPtrState
shrincs_block signFail := pathRun {} Images.signImage 0 3 0x220c SymState.init

structure TailFields (s : MachineState) (sig : Spec.Sig) : Prop where
  ftsCounter : MemWord s 0x2400 (sig.ctrFts.setWidth 64)
  ftsTop : MemWord s 0x2408 ((Spec.sigFtsTop sig).setWidth 64)
  wotsTop : ∀ l : Fin 4, MemWord s (0x2410 + 8 * l.val) ((sig.ht l).hi.setWidth 64)
  wotsCounter : ∀ l : Fin 4, MemWord s (0x23e0 + 8 * l.val) ((sig.ht l).ctr.setWidth 64)

private def divK {n : Nat} (x : BitVec n) (k : Nat) : Word := rv64_divu (x.setWidth 64) (BitVec.ofNat 64 k)

private def rankWordFromX (x0 x1 x2 x3 : Word) : Word :=
  let r1 := x0 + ((x1 * (x1 + (-1 : Word))) >>> (1 : Nat))
  let r2 := r1 + rv64_divu ((x2 * (x2 + (-1 : Word))) * (x2 + (-2 : Word))) 6
  r2 + rv64_divu (((x3 * (x3 + (-1 : Word))) * (x3 + (-2 : Word))) * (x3 + (-3 : Word))) 24

private def rankWord (a b c d : Word) : Word :=
  let h0 := a >>> (15 : Nat)
  let h1 := b >>> (15 : Nat)
  let x1 := h0 + h1 + 1
  let h2 := c >>> (15 : Nat)
  let x2 := x1 + h2 + 1
  let h3 := d >>> (15 : Nat)
  let x3 := x2 + h3 + 1
  rankWordFromX h0 x1 x2 x3

private def machineGroups (r : Raw) : Groups :=
  let f := divK r.fts 10
  let a := divK r.ht0 6
  let b := divK r.ht1 9
  let c := divK r.ht2 7
  let d := divK r.ht3 9
  ⟨f.setWidth 21, a.setWidth 15, b.setWidth 15, c.setWidth 15, d.setWidth 15, (rankWord a b c d).setWidth 21⟩

private theorem divK_nat {n : Nat} (x : BitVec n) (k : Nat) (hn : n ≤ 64) (hpos : 0 < k) (hsmall : k < 2 ^ 64) :
    (divK x k).toNat = x.toNat / k := by
  have eq : (x.setWidth 64).toNat = x.toNat := (BitVec.toNat_setWidth _ _).trans
    (Nat.mod_eq_of_lt (x.isLt.trans_le (Nat.pow_le_pow_right (by decide) hn)))
  exact (RvCommon.wordDiv_toNat (x.setWidth 64) k hpos hsmall).trans (congrArg (· / k) eq)

private theorem subSmall {n k : Nat} (hk : k ≤ n) (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n + (-(BitVec.ofNat 64 k)) = BitVec.ofNat 64 (n - k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_neg, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega : n - k < 2 ^ 64)]
  by_cases h0 : k = 0
  · subst h0; simp [Nat.mod_eq_of_lt hn]; exact hn
  · rw [Nat.mod_eq_of_lt (by omega : 2 ^ 64 - k < 2 ^ 64)]
    have hsum : n + (2 ^ 64 - k) = 2 ^ 64 + (n - k) := by omega
    rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : n - k < 2 ^ 64)]

private theorem word_ofNat_div (n k : Nat) (hn : n < 2 ^ 64) (hpos : 0 < k) (hk : k < 2 ^ 64) :
    rv64_divu (BitVec.ofNat 64 n) (BitVec.ofNat 64 k) = BitVec.ofNat 64 (n / k) := by
  apply BitVec.eq_of_toNat_eq
  rw [RvCommon.wordDiv_toNat _ _ hpos hk, word_toNat_of_lt _ hn,
    word_toNat_of_lt _ ((Nat.div_le_self _ _).trans_lt hn)]

private theorem machine_groups (r : Raw) : machineGroups r = compress r := by
  have hf : r.fts.toNat < 2 ^ 26 := r.fts.isLt
  have h0b : r.ht0.toNat < 2 ^ 25 := r.ht0.isLt
  have h1b : r.ht1.toNat < 2 ^ 25 := r.ht1.isLt
  have h2b : r.ht2.toNat < 2 ^ 25 := r.ht2.isLt
  have h3b : r.ht3.toNat < 2 ^ 25 := r.ht3.isLt
  let h0 := r.ht0.toNat / 6 / 32768
  let h1 := r.ht1.toNat / 9 / 32768
  let h2 := r.ht2.toNat / 7 / 32768
  let h3 := r.ht3.toNat / 9 / 32768
  have bh0 : h0 ≤ 170 := by dsimp [h0]; omega
  have bh1 : h1 ≤ 170 := by dsimp [h1]; omega
  have bh2 : h2 ≤ 170 := by dsimp [h2]; omega
  have bh3 : h3 ≤ 170 := by dsimp [h3]; omega
  have eqH0 : divK r.ht0 6 >>> (15 : Nat) = BitVec.ofNat 64 h0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, divK_nat _ _ (by decide) (by decide) (by decide),
      word_toNat_of_lt _ (by omega : h0 < 2 ^ 64)]
  have eqH1 : divK r.ht1 9 >>> (15 : Nat) = BitVec.ofNat 64 h1 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, divK_nat _ _ (by decide) (by decide) (by decide),
      word_toNat_of_lt _ (by omega : h1 < 2 ^ 64)]
  have eqH2 : divK r.ht2 7 >>> (15 : Nat) = BitVec.ofNat 64 h2 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, divK_nat _ _ (by decide) (by decide) (by decide),
      word_toNat_of_lt _ (by omega : h2 < 2 ^ 64)]
  have eqH3 : divK r.ht3 9 >>> (15 : Nat) = BitVec.ofNat 64 h3 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, divK_nat _ _ (by decide) (by decide) (by decide),
      word_toNat_of_lt _ (by omega : h3 < 2 ^ 64)]
  have hrank : rankWord (divK r.ht0 6) (divK r.ht1 9) (divK r.ht2 7) (divK r.ht3 9) =
      BitVec.ofNat 64 (simplexRank h0 h1 h2 h3) := by
    unfold rankWord rankWordFromX
    dsimp only
    rw [eqH0, eqH1, eqH2, eqH3]
    let x1 := h0 + h1 + 1
    let x2 := x1 + h2 + 1
    let x3 := x2 + h3 + 1
    have hx1 : BitVec.ofNat 64 h0 + BitVec.ofNat 64 h1 + 1 = BitVec.ofNat 64 x1 := by
      rw [word_addNat, show (1 : Word) = BitVec.ofNat 64 1 from rfl, word_addNat]
    have hx2 : BitVec.ofNat 64 x1 + BitVec.ofNat 64 h2 + 1 = BitVec.ofNat 64 x2 := by
      rw [word_addNat, show (1 : Word) = BitVec.ofNat 64 1 from rfl, word_addNat]
    have hx3 : BitVec.ofNat 64 x2 + BitVec.ofNat 64 h3 + 1 = BitVec.ofNat 64 x3 := by
      rw [word_addNat, show (1 : Word) = BitVec.ofNat 64 1 from rfl, word_addNat]
    rw [hx1, hx2, hx3]
    have bx1 : x1 ≤ 400 := by dsimp [x1]; omega
    have bx2 : x2 ≤ 600 := by dsimp [x2, x1]; omega
    have bx3 : x3 ≤ 800 := by dsimp [x3, x2, x1]; omega
    have hs1 : BitVec.ofNat 64 x1 + (-1 : Word) = BitVec.ofNat 64 (x1 - 1) :=
      subSmall (k := 1) (by dsimp [x1]; omega) (by omega)
    have hs2_1 : BitVec.ofNat 64 x2 + (-1 : Word) = BitVec.ofNat 64 (x2 - 1) :=
      subSmall (k := 1) (by dsimp [x2, x1]; omega) (by omega)
    have hs2_2 : BitVec.ofNat 64 x2 + (-2 : Word) = BitVec.ofNat 64 (x2 - 2) :=
      subSmall (k := 2) (by dsimp [x2, x1]; omega) (by omega)
    have hs3_1 : BitVec.ofNat 64 x3 + (-1 : Word) = BitVec.ofNat 64 (x3 - 1) :=
      subSmall (k := 1) (by dsimp [x3, x2, x1]; omega) (by omega)
    have hs3_2 : BitVec.ofNat 64 x3 + (-2 : Word) = BitVec.ofNat 64 (x3 - 2) :=
      subSmall (k := 2) (by dsimp [x3, x2, x1]; omega) (by omega)
    have hs3_3 : BitVec.ofNat 64 x3 + (-3 : Word) = BitVec.ofNat 64 (x3 - 3) :=
      subSmall (k := 3) (by dsimp [x3, x2, x1]; omega) (by omega)
    have hp1 : x1 * (x1 - 1) < 2 ^ 64 :=
      lt_of_le_of_lt (Nat.mul_le_mul bx1 (by omega : x1 - 1 ≤ 400)) (by decide)
    have hp2 : x2 * (x2 - 1) * (x2 - 2) < 2 ^ 64 :=
      lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul bx2 (by omega : x2 - 1 ≤ 600)) (by omega : x2 - 2 ≤ 600)) (by decide)
    have hp3 : x3 * (x3 - 1) * (x3 - 2) * (x3 - 3) < 2 ^ 64 :=
      lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul bx3 (by omega : x3 - 1 ≤ 800)) (by omega : x3 - 2 ≤ 800)) (by omega : x3 - 3 ≤ 800)) (by decide)
    rw [hs1, hs2_1, hs2_2, hs3_1, hs3_2, hs3_3]
    rw [RvCommon.ofNat64_mul, RvCommon.ofNat64_mul, RvCommon.ofNat64_mul,
      RvCommon.ofNat64_mul, RvCommon.ofNat64_mul, RvCommon.ofNat64_mul]
    rw [show (6 : Word) = BitVec.ofNat 64 6 from rfl, show (24 : Word) = BitVec.ofNat 64 24 from rfl]
    rw [word_ushift_ofNat _ 1 hp1,
      word_ofNat_div _ 6 hp2 (by decide) (by decide),
      word_ofNat_div _ 24 hp3 (by decide) (by decide),
      word_addNat, word_addNat, word_addNat]
    rfl
  apply Groups.ext <;> apply BitVec.eq_of_toNat_eq
  · simp (discharger := decide) only [machineGroups, compress, BitVec.toNat_setWidth, BitVec.toNat_ofNat, divK_nat]
  · simp (discharger := decide) only [machineGroups, compress, BitVec.toNat_setWidth, BitVec.toNat_ofNat, divK_nat]
  · simp (discharger := decide) only [machineGroups, compress, BitVec.toNat_setWidth, BitVec.toNat_ofNat, divK_nat]
  · simp (discharger := decide) only [machineGroups, compress, BitVec.toNat_setWidth, BitVec.toNat_ofNat, divK_nat]
  · simp (discharger := decide) only [machineGroups, compress, BitVec.toNat_setWidth, BitVec.toNat_ofNat, divK_nat]
  · simp only [machineGroups, compress, hrank, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have hlt : simplexRank h0 h1 h2 h3 < 2 ^ 64 := by
      unfold simplexRank choose1 choose2 choose3 choose4
      dsimp only
      have b1 : h0 + h1 + 1 ≤ 400 := by omega
      have b2 : h0 + h1 + 1 + h2 + 1 ≤ 600 := by omega
      have b3 : h0 + h1 + 1 + h2 + 1 + h3 + 1 ≤ 800 := by omega
      have m1 : (h0 + h1 + 1) * (h0 + h1 + 1 - 1) ≤ 400 * 400 := Nat.mul_le_mul b1 (by omega)
      have m2 : (h0 + h1 + 1 + h2 + 1) * (h0 + h1 + 1 + h2 + 1 - 1) * (h0 + h1 + 1 + h2 + 1 - 2) ≤ 600 * 600 * 600 :=
        Nat.mul_le_mul (Nat.mul_le_mul b2 (by omega)) (by omega)
      have m3 : (h0 + h1 + 1 + h2 + 1 + h3 + 1) * (h0 + h1 + 1 + h2 + 1 + h3 + 1 - 1) *
          (h0 + h1 + 1 + h2 + 1 + h3 + 1 - 2) * (h0 + h1 + 1 + h2 + 1 + h3 + 1 - 3) ≤ 800 * 800 * 800 * 800 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul b3 (by omega)) (by omega)) (by omega)
      omega
    rw [Nat.mod_eq_of_lt hlt]

private def word0 (w1 w3 w0 w2 f : Word) : Word :=
  w1 ||| (w3 <<< (11 : Nat)) ||| (w0 <<< (22 : Nat)) ||| (w2 <<< (33 : Nat)) ||| (f <<< (43 : Nat))

private def word1 (a b c d flags : Word) : Word :=
  ((a <<< (49 : Nat)) >>> (49 : Nat)) |||
  ((b <<< (49 : Nat)) >>> (34 : Nat)) |||
  ((c <<< (49 : Nat)) >>> (19 : Nat)) |||
  ((d <<< (49 : Nat)) >>> (4 : Nat)) |||
  (flags <<< (60 : Nat))

private def word2 (rank flags : Word) : Word :=
  ((rank <<< (43 : Nat)) >>> (43 : Nat)) ||| ((flags >>> (4 : Nat)) <<< (21 : Nat))

private theorem form0 (w0 : BitVec 11) (w1 : BitVec 11) (w2 : BitVec 10) (w3 : BitVec 11) (f : Word) :
    word0 (w1.setWidth 64) (w3.setWidth 64) (w0.setWidth 64) (w2.setWidth 64) f =
      f.setWidth 21 ++ ((w2 ++ w0) ++ (w3 ++ w1)) := by
  unfold word0
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  repeat rw [BitVec.getLsbD_append]
  interval_cases i <;>
    simp (discharger := decide) only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_append,
      BitVec.getLsbD_of_ge, BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, Nat.reduceAdd, Nat.reduceSub,
      Nat.reduceLT, if_true, if_false, decide_true, decide_false, Bool.true_and, Bool.false_and,
      Bool.and_true, Bool.and_false, Bool.false_or, Bool.or_false, Bool.not_true, Bool.not_false]

private theorem form1 (a b c d : Word) (flags : BitVec 39) :
    word1 a b c d (flags.setWidth 64) =
      flags.extractLsb' 0 4 ++ (d.setWidth 15 ++ (c.setWidth 15 ++ (b.setWidth 15 ++ a.setWidth 15))) := by
  unfold word1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  repeat rw [BitVec.getLsbD_append]
  interval_cases i <;>
    simp (discharger := decide) only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_append,
      BitVec.getLsbD_of_ge, BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, Nat.reduceAdd, Nat.reduceSub,
      Nat.reduceLT, if_true, if_false, decide_true, decide_false, Bool.true_and, Bool.false_and,
      Bool.and_true, Bool.and_false, Bool.false_or, Bool.or_false, Bool.not_true, Bool.not_false]

private theorem form2 (rank : Word) (flags : BitVec 39) :
    word2 rank (flags.setWidth 64) =
      (flags.extractLsb' 4 35 ++ rank.setWidth 21).setWidth 64 := by
  unfold word2
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  repeat rw [BitVec.getLsbD_setWidth]
  repeat rw [BitVec.getLsbD_append]
  interval_cases i <;>
    simp (discharger := decide) only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_append,
      BitVec.getLsbD_of_ge, BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, Nat.reduceAdd, Nat.reduceSub,
      Nat.reduceLT, if_true, if_false, decide_true, decide_false, Bool.true_and, Bool.false_and,
      Bool.and_true, Bool.and_false, Bool.false_or, Bool.or_false, Bool.not_true, Bool.not_false]

private theorem packTail2_word (u : MachineState) :
    (packTail2.res.toState u).getMem 3056 =
      word2 (rankWordFromX (u.getReg .x12) (u.getReg .x13) (u.getReg .x14) (u.getReg .x15)) (u.getReg .x28) :=
  rfl

private theorem packTailPrep_noWrite (u : MachineState) :
    Frame u (packTailPrep.res.toState u) (fun _ => False) :=
  Frame.of_constant_writes u packTailPrep.res _ (by decide +kernel)

private theorem packTail2_only3056 (u : MachineState) :
    Frame u (packTail2.res.toState u) (fun a => a = 3056) :=
  Frame.of_constant_writes u packTail2.res _ (by decide +kernel)

private theorem packTail2_x7 (u : MachineState) :
    (packTail2.res.toState u).getReg .x7 = (packTail2.res.toState u).getMem 3056 := rfl

theorem packTail_steps {s : MachineState} {sig : Spec.Sig} (hp : s.pc = 0x20a0)
    (hs : TailFields s sig) :
    ∃ t k c, Steps Images.signImage s k c t ∧
      k ≤ 100 ∧ c ≤ 180 ∧
      t.pc = 0x21f8 ∧ t.getReg .x7 = t.getMem 3056 ∧
      (∀ i : Fin 3, MemWord t (3040 + 8 * i.val)
        (shortWord (sigPayload sig) (compress (sigRaw sig)) i)) ∧
      Frame s t (fun a => 3040 ≤ a ∧ a < 3064) := by
  let s1 := packTail01.res.toState s
  let s2 := packTailPrep.res.toState s1
  let t := packTail2.res.toState s2
  have st1 := blockSteps packTail01 hp trivial
  have st2 := blockSteps packTailPrep (s := s1) rfl trivial
  have h21 : s2.getReg .x21 = 3040 := rfl
  have st3 : Steps Images.signImage s2 packTail2.res.steps packTail2.res.cycles t := by
    have hr := (pathRun_sound {} Images.signImage 0x21f8 s2 _ _ _ _ packTail2
      ((Oblig.all_iff s2 _).mp trivial)).1
    rwa [tailPtrState_toState s2 0x218c rfl h21] at hr
  have hf1 : Frame s s1 (fun a => 3040 ≤ a ∧ a < 3064) :=
    Frame.of_constant_writes s packTail01.res _ (by decide +kernel)
  have hf2 : Frame s1 s2 (fun _ => False) := packTailPrep_noWrite s1
  have hf3 : Frame s2 t (fun a => a = 3056) := packTail2_only3056 s2
  have hf := (hf1.trans (hf2.weaken (fun _ h => False.elim h))).trans (hf3.weaken (fun a ha => by omega))
  have cf : s.getMem 0x2400 = _ := hs.ftsCounter
  have ft : s.getMem 0x2408 = _ := hs.ftsTop
  have c0 : s.getMem 0x23e0 = _ := hs.wotsCounter 0
  have c1 : s.getMem 0x23e8 = _ := hs.wotsCounter 1
  have c2 : s.getMem 0x23f0 = _ := hs.wotsCounter 2
  have c3 : s.getMem 0x23f8 = _ := hs.wotsCounter 3
  have w0 : s.getMem 0x2410 = _ := hs.wotsTop 0
  have w1 : s.getMem 0x2418 = _ := hs.wotsTop 1
  have w2 : s.getMem 0x2420 = _ := hs.wotsTop 2
  have w3 : s.getMem 0x2428 = _ := hs.wotsTop 3
  have hs1_3040 : s1.getMem 3040 = word0 (s.getMem 0x2418) (s.getMem 0x2428) (s.getMem 0x2410) (s.getMem 0x2420)
      (rv64_divu (s.getMem 0x2400) 10) := rfl
  have hs1_3048 : s1.getMem 3048 = word1 (rv64_divu (s.getMem 0x23e0) 6) (rv64_divu (s.getMem 0x23e8) 9)
      (rv64_divu (s.getMem 0x23f0) 7) (rv64_divu (s.getMem 0x23f8) 9) (s.getMem 0x2408) := rfl
  have ht_3040 : t.getMem 3040 = s1.getMem 3040 :=
    (hf3 3040 (by decide) (by decide)).trans (hf2 3040 (by decide) (by decide))
  have ht_3048 : t.getMem 3048 = s1.getMem 3048 :=
    (hf3 3048 (by decide) (by decide)).trans (hf2 3048 (by decide) (by decide))
  have ht_x7 : t.getReg .x7 = t.getMem 3056 := packTail2_x7 s2
  have hs2_regs :
      s2.getReg .x12 = (divK (sigRaw sig).ht0 6) >>> (15 : Nat) ∧
      s2.getReg .x13 = ((divK (sigRaw sig).ht0 6) >>> (15 : Nat)) + ((divK (sigRaw sig).ht1 9) >>> (15 : Nat)) + 1 ∧
      s2.getReg .x14 = ((divK (sigRaw sig).ht0 6) >>> (15 : Nat)) + ((divK (sigRaw sig).ht1 9) >>> (15 : Nat)) + 1 +
        ((divK (sigRaw sig).ht2 7) >>> (15 : Nat)) + 1 ∧
      s2.getReg .x15 = ((divK (sigRaw sig).ht0 6) >>> (15 : Nat)) + ((divK (sigRaw sig).ht1 9) >>> (15 : Nat)) + 1 +
        ((divK (sigRaw sig).ht2 7) >>> (15 : Nat)) + 1 + ((divK (sigRaw sig).ht3 9) >>> (15 : Nat)) + 1 ∧
      s2.getReg .x28 = (Spec.sigFtsTop sig).setWidth 64 := by
    have r12 : s1.getReg .x12 = divK (sigRaw sig).ht0 6 := by change rv64_divu (s.getMem 0x23e0) 6 = _; rw [c0]; rfl
    have r13 : s1.getReg .x13 = divK (sigRaw sig).ht1 9 := by change rv64_divu (s.getMem 0x23e8) 9 = _; rw [c1]; rfl
    have r14 : s1.getReg .x14 = divK (sigRaw sig).ht2 7 := by change rv64_divu (s.getMem 0x23f0) 7 = _; rw [c2]; rfl
    have r15 : s1.getReg .x15 = divK (sigRaw sig).ht3 9 := by change rv64_divu (s.getMem 0x23f8) 9 = _; rw [c3]; rfl
    have r28 : s1.getReg .x28 = (Spec.sigFtsTop sig).setWidth 64 := ft
    refine ⟨?_, ?_, ?_, ?_, r28⟩
    · change s1.getReg .x12 >>> (15 : Nat) = _; rw [r12]
    · change (s1.getReg .x12 >>> (15 : Nat)) + (s1.getReg .x13 >>> (15 : Nat)) + 1 = _; rw [r12, r13]
    · change ((s1.getReg .x12 >>> (15 : Nat)) + (s1.getReg .x13 >>> (15 : Nat)) + 1) + (s1.getReg .x14 >>> (15 : Nat)) + 1 = _
      rw [r12, r13, r14]
    · change (((s1.getReg .x12 >>> (15 : Nat)) + (s1.getReg .x13 >>> (15 : Nat)) + 1) + (s1.getReg .x14 >>> (15 : Nat)) + 1) +
        (s1.getReg .x15 >>> (15 : Nat)) + 1 = _
      rw [r12, r13, r14, r15]
  refine ⟨t, _, _, (st1.trans st2).trans st3, by decide, by decide, rfl, ht_x7, ?_, hf⟩
  intro i
  unfold MemWord
  rw [← machine_groups]
  fin_cases i
  · change t.getMem 3040 = _
    rw [ht_3040, hs1_3040, cf, w0, w1, w2, w3]
    exact form0 _ _ _ _ _
  · change t.getMem 3048 = _
    rw [ht_3048, hs1_3048, c0, c1, c2, c3, ft]
    exact form1 _ _ _ _ _
  · change t.getMem 3056 = _
    rw [packTail2_word s2, hs2_regs.1, hs2_regs.2.1, hs2_regs.2.2.1, hs2_regs.2.2.2.1, hs2_regs.2.2.2.2]
    exact form2 _ _

theorem signFail_exec {s : MachineState} (hp : s.pc = 0x220c) (fuel : Nat) :
    execute Images.signImage (fuel + 3) s =
      pure ⟨.failure, signFail.res.toState s, 3, 0⟩ := by
  have hs : Steps Images.signImage s 2 2 (signFail.res.toState s) := blockSteps signFail hp trivial
  rw [show fuel + 3 = fuel + 1 + 2 by omega, hs.execute]
  rw [execute_halt fuel (blocks_ecall signFail s trivial rfl) (by rfl)]
  have he : (signFail.res.toState s).getReg .x10 = 1 := rfl
  simp [Execution.charge, -Result.toState_getReg, he]

end ShrincsGolfCandidate.V3.SignTailRefinement
