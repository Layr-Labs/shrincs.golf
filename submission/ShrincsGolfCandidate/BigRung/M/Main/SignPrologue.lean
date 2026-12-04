import ShrincsGolfCandidate.BigRung.M.Main.Blocks.SignStartBlocks
import ShrincsGolfCandidate.BigRung.M.Sig.SignWords

namespace ShrincsGolfCandidate.BigRung.M.Main.SignStart

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.BigRung.Rv (Reaches Region NB DATA SK MSG read128 lo64 hi64)
open ShrincsGolfCandidate.BigRung.Spec
open ShrincsGolfCandidate.BigRung.M.Lib (word256)

attribute [local irreducible] Lib.Table.mem

def RandWrites (a : Word) : Prop := (200 ≤ a.toNat ∧ a.toNat < 232) ∨
  (264 ≤ a.toNat ∧ a.toNat < 312) ∨ (384 ≤ a.toNat ∧ a.toNat < 456) ∨
  (2048 ≤ a.toNat ∧ a.toNat < 2064)

private theorem setup_out (s : MachineState) (a : Word) (ha : ¬ RandWrites a) : setupMem s a = Lib.Table.mem s a := by
  have ne (b : Word) (hb : RandWrites b) : a ≠ b := fun e => ha (e ▸ hb)
  simp (disch := apply ne; unfold RandWrites; decide) only [setupMem, if_neg]

private theorem copy_out (s : MachineState) (a : Word) (ha : ¬ RandWrites a) : copyMem s a = s.getMem a := by
  unfold copyMem
  repeat' first | rfl | split | (subst a; exact False.elim (ha (by unfold RandWrites; decide)))

private theorem randQuery_setup {s t : MachineState} {sk : SecretKey} {msg : Message}
    (mem : ∀ a, t.getMem a = setupMem s a) (a0 : t.getReg .x10 = 384) (a1 : t.getReg .x11 = 128)
    (key : ∀ j : Fin 4, s.getMem (SK.dw j) = word256 sk j)
    (message : ∀ j : Fin 4, s.getMem (MSG.dw j) = word256 msg j)
    (pad : ∀ j : Fin 7, Lib.Table.mem s (BitVec.ofNat 64 (456 + 8*j)) = 0) :
    Lib.HN.query t = randQuery sk msg := by
  have hb : Lib.HN.blocks t = 1 := by rw [Lib.HN.blocks, a1]; rfl
  simp only [Lib.HN.query, hb, a0]
  change queryOfWords 1 [t.getMem 384, t.getMem 392, t.getMem 400, t.getMem 408, t.getMem 416,
    t.getMem 424, t.getMem 432, t.getMem 440, t.getMem 448, t.getMem 456, t.getMem 464, t.getMem 472,
    t.getMem 480, t.getMem 488, t.getMem 496, t.getMem 504] = _
  simp only [mem]
  change queryOfWords 1 [13, s.getMem (SK.dw 0), s.getMem (SK.dw 1), s.getMem (SK.dw 2), s.getMem (SK.dw 3),
    s.getMem (MSG.dw 0), s.getMem (MSG.dw 1), s.getMem (MSG.dw 2), s.getMem (MSG.dw 3),
    Lib.Table.mem s 456, Lib.Table.mem s 464, Lib.Table.mem s 472, Lib.Table.mem s 480, Lib.Table.mem s 488,
    Lib.Table.mem s 496, Lib.Table.mem s 504] = _
  erw [key 0, key 1, key 2, key 3, message 0, message 1, message 2, message 3,
    pad 0, pad 1, pad 2, pad 3, pad 4, pad 5, pad 6, Lib.rand_words]

abbrev randomizer (H : Hash) (sk : SecretKey) (msg : Message) := T128 (H (randQuery sk msg))

theorem prologue (H : Hash) (sk : SecretKey) (msg : Message) :
    ∃ t, Reaches H Image.signImage (Sig.signInitial sk msg) t 669 1075 [randQuery sk msg] ∧
      t.pc = Blocks.Sign.start.search.entry + 136 ∧ t.getReg .x8 = 0 ∧
      DSearch.Pre (randomizer H sk msg) msg t ∧ read128 t 2048 = randomizer H sk msg ∧
      ∀ a, ¬ RandWrites a → t.getMem a = Lib.Table.mem (Sig.signInitial sk msg) a := by
  let s := Sig.signInitial sk msg
  let B := Blocks.Sign.start
  have pc : s.pc = B.search.entry := by
    simp only [s, Sig.signInitial, initialState, inputBuffers, List.foldl_cons, List.foldl_nil,
      MachineState.pc_setReg, MachineState.pc_writeBytesAsWords, initialMachine]; rfl
  have reset : Lib.ZeroReset.cleared s :=
    Lib.ZeroReset.of_initial Image.submission .sign (sk,msg) (by rfl) (Image.inputBuffers_low .sign (sk,msg))
  obtain ⟨u, steps₁, pc₁, link, a0, a1, sp₁, mem₁⟩ := B.setup s pc reset
  have pre : Lib.HN.Pre u := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [a0, a1, link]
    all_goals decide
  obtain ⟨v, run, ret, post⟩ := (Lib.HN.contract B.search.hn H).call (Reaches.of_steps steps₁) pc₁ pre
  have hb : Lib.HN.blocks u = 1 := by rw [Lib.HN.blocks, a1]; rfl
  have query := randQuery_setup mem₁ a0 a1 (fun j => Sig.sign_sk sk msg j j.isLt)
    (fun j => Sig.sign_msg sk msg j j.isLt) (fun j => by
      rw [Lib.Table.frame _ _ (by change (456 + 8*j.val) % 2^64 < 16776192; have := j.isLt; omega)]
      exact Sig.sign_zero sk msg _
        (by change 64 ≤ (456 + 8*j.val) % 2^64; have := j.isLt; omega)
        (by change (456 + 8*j.val) % 2^64 < 16776288; have := j.isLt; omega))
  rw [link] at ret
  rw [query] at post run
  obtain ⟨t, steps₂, pct, ctr, sp₂, mem₂⟩ := B.copyR v ret
  have frame : ∀ a, ¬ RandWrites a → t.getMem a = Lib.Table.mem s a := by
    intro a ha
    rw [mem₂, copy_out _ _ ha, post.frame, mem₁, setup_out _ _ ha]
    exact fun h => ha (.inl h)
  have hnode : v.getMem 208 ++ v.getMem 200 = randomizer H sk msg := post.node
  have low : v.getMem 200 = lo64 (randomizer H sk msg) := by simpa using congrArg lo64 hnode
  have high : v.getMem 208 = hi64 (randomizer H sk msg) := by simpa using congrArg hi64 hnode
  have mb (j : Fin 4) : t.getMem (BitVec.ofNat 64 (280 + 8*j)) = word256 msg j := by
    have orig := Sig.sign_msg sk msg j j.isLt
    fin_cases j <;> rw [mem₂] <;> change v.getMem _ = _ <;> rw [post.frame _ (by decide), mem₁] <;> exact orig
  refine ⟨t, (run.trans (Reaches.of_steps steps₂)).of_eq rfl (by rw [hb]) rfl, pct, ctr,
    ⟨?_, ?_, ?_, ?_, mb 0, mb 1, mb 2, mb 3, ?_⟩, ?_, frame⟩
  · rw [sp₂, post.regs _ (by decide), sp₁]
  · refine Lib.Table.loaded s t (fun j hj => frame _ ?_)
    unfold RandWrites
    simp only [BitVec.toNat_ofNat, show DATA.base = 16776288 from rfl]; omega
  · rw [mem₂]; exact low
  · rw [mem₂]; exact high
  · rw [frame _ (by unfold RandWrites; decide), Lib.Table.frame _ _ (by decide)]
    exact Sig.sign_zero sk msg _ (by decide) (by decide)
  · change t.getMem 2056 ++ t.getMem 2048 = randomizer H sk msg; rw [mem₂, mem₂]; exact hnode

end ShrincsGolfCandidate.BigRung.M.Main.SignStart

#print axioms ShrincsGolfCandidate.BigRung.M.Main.SignStart.prologue
