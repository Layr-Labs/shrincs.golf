import ShrincsGolfCandidate.BigRung.M.Tree.ReduceLoop

namespace ShrincsGolfCandidate.BigRung.M.Tree.REDUCE

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.BigRung.Spec
open ShrincsGolfCandidate.BigRung.Rv (Reaches RegsPreserved Region NB read128 lo64 hi64)
open OTSKEY (ofNat_ne)

set_option maxRecDepth 8192

abbrev WN (n : ℕ) : Word := BitVec.ofNat 64 n

theorem wadd (a b : ℕ) : WN a + WN b = WN (a + b) := (BitVec.ofNat_add ..).symm

theorem lv_low (j : ℕ) (hj : j ≤ 1024) : (lvAddr j).toNat = 8192 + 16 * j :=
  toNat_ofNat_lt (by omega)

theorem lv_high (j : ℕ) (hj : j ≤ 1024) : (lvAddr j + 8).toNat = 8200 + 16 * j := by
  change (WN (8192 + 16 * j) + WN 8).toNat = _
  rw [wadd, toNat_ofNat_lt (by omega)]; omega

theorem shiftedAddr (j shift off : ℕ) : (WN j <<< shift) + WN off = WN (off + 2 ^ shift * j) := by
  apply BitVec.eq_of_toNat_eq
  simp only [WN, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_mul_mod, Nat.mod_add_mod, Nat.add_mod_mod, Nat.mul_comm j, Nat.add_comm off]

private theorem bodyObl (s : MachineState) (y : ℕ) (hy : y ≤ 1024) (hx : s.getReg .x26 = WN y) :
    Oblig.all s oblB := by
  have addr (off : ℕ) (ho : off ≤ 8216) : ((WN y <<< 5) + WN off).toNat = off + 32 * y := by
    rw [shiftedAddr]; exact toNat_ofNat_lt (by norm_num; omega)
  simp only [oblB, Y5, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hx]
  have a0 : ((WN y <<< 5) + 8192).toNat = _ := addr 8192 (by decide)
  have a1 : ((WN y <<< 5) + 8200).toNat = _ := addr 8200 (by decide)
  have a2 : ((WN y <<< 5) + 8208).toNat = _ := addr 8208 (by decide)
  have a3 : ((WN y <<< 5) + 8216).toNat = _ := addr 8216 (by decide)
  simp only [BitVec.reduceToNat, Nat.reduceMod]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (apply M.Lib.ne_of_toNat_ne; simp only [a0, a1, a2, a3, BitVec.reduceToNat]; omega)
    | (simp only [accessValid, rangeValid, MEMORY_BYTES, a0, a1, a2, a3]; simp <;> omega)

theorem storeObl (s : MachineState) (y : ℕ) (hy : y ≤ 1024) (hx : s.getReg .x26 = WN y) :
    Oblig.all s oblK := by
  have addr (off : ℕ) (ho : off ≤ 8200) : ((WN y <<< 4) + WN off).toNat = off + 16 * y := by
    rw [shiftedAddr]; exact toNat_ofNat_lt (by norm_num; omega)
  simp only [oblK, Y4, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hx]
  have a0 : ((WN y <<< 4) + 8192).toNat = _ := addr 8192 (by decide)
  have a1 : ((WN y <<< 4) + 8200).toNat = _ := addr 8200 (by decide)
  simp only [BitVec.reduceToNat, Nat.reduceMod]
  refine ⟨?_, ?_, ?_⟩
  all_goals first
    | (apply M.Lib.ne_of_toNat_ne; simp only [a0, a1, BitVec.reduceToNat]; omega)
    | (simp only [accessValid, rangeValid, MEMORY_BYTES, a0, a1]; simp <;> omega)

theorem dst_low (y : ℕ) : (WN y <<< 4) + 8192 = lvAddr y := shiftedAddr y 4 8192

theorem dst_high (y : ℕ) : (WN y <<< 4) + 8200 = lvAddr y + 8 := by
  change (WN y <<< 4) + WN 8200 = WN (8192 + 16 * y) + WN 8
  rw [shiftedAddr, wadd]; congr 1; omega

private theorem src_low (y d : ℕ) : (WN y <<< 5) + WN (8192 + 16 * d) = lvAddr (2*y+d) := by
  rw [shiftedAddr]; unfold lvAddr; congr 1; omega

private theorem src_high (y d : ℕ) : (WN y <<< 5) + WN (8200 + 16 * d) = lvAddr (2*y+d) + 8 := by
  change _ = WN (8192 + 16 * (2*y+d)) + WN 8
  rw [shiftedAddr, wadd]; congr 1; omega

def nodeClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x26, .x31]

theorem runNode {image : Image} (B : Blocks image) (H : Hash) (s : MachineState) (y : ℕ)
    (pc : s.pc = B.entry + 0x48) (hy : y < 1024) (hx : s.getReg .x26 = WN y)
    (z5 : s.getMem 232 = 0) (z6 : s.getMem 240 = 0) (z7 : s.getMem 248 = 0) :
    let q := nodeQuery (nodeWord s).toNat (read128 s (lvAddr (2*y))) (read128 s (lvAddr (2*y+1)))
    ∃ t, Reaches H image s t 34 163 [q] ∧ t.pc = B.entry + 0x38 ∧
      t.getReg .x26 = WN (y+1) ∧ RegsPreserved s t nodeClob ∧
      read128 t (lvAddr y) = T128 (H q) ∧
      ∀ a, ¬ (NB.sub 0 40).contains a → a ≠ lvAddr y → a ≠ lvAddr y + 8 → t.getMem a = s.getMem a := by
  intro q
  obtain ⟨b, stb, pcb, b10, b11, b31, rgb, mb⟩ := B.body s pc (bodyObl s y (by omega) hx)
  have bp : M.Lib.HN.Pre b := by
    constructor <;> first | (rw [b31]; exact B.even9c) | (simp only [b10, b11]; decide)
  have bc : M.Lib.HN.blocks b = 0 := by rw [M.Lib.HN.blocks, b11]; rfl
  have bq : M.Lib.HN.query b = q := by
    rw [M.Lib.HN.query, bc, b10]
    change queryOfWords 0 [b.getMem 192, b.getMem 200, b.getMem 208, b.getMem 216, b.getMem 224,
      b.getMem 232, b.getMem 240, b.getMem 248] = _
    dsimp only [q]; rw [← query_node (nodeWord s)]
    simp only [mb, hx, BitVec.reduceEq, if_true, if_false, z5, z6, z7, read128, Rv.lo64_append, Rv.hi64_append]
    rw [show (WN y <<< 5) + 8192 = lvAddr (2*y) from src_low y 0,
      show (WN y <<< 5) + 8200 = lvAddr (2*y) + 8 from src_high y 0,
      show (WN y <<< 5) + 8208 = lvAddr (2*y+1) from src_low y 1,
      show (WN y <<< 5) + 8216 = lvAddr (2*y+1) + 8 from src_high y 1]
  obtain ⟨c, rc, pcc, post⟩ := M.Lib.HN.contract B.hn H b pcb bp
  rw [b31] at pcc
  simp only [bc, bq] at rc
  have cx : c.getReg .x26 = WN y := by rw [post.regs _ (by decide), rgb _ (by decide) (by decide) (by decide) (by decide) (by decide), hx]
  obtain ⟨t, stt, pct, tx, rgt, mt⟩ := B.back c pcc (storeObl c y (by omega) cx)
  simp only [cx, dst_low, dst_high] at mt tx
  refine ⟨t, (((Reaches.of_steps stb).trans rc).trans (Reaches.of_steps stt)).of_eq rfl rfl rfl,
    pct, (tx.trans (wadd y 1)), ?_, ?_, ?_⟩
  · intro r hr
    simp only [nodeClob, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [rgt r (by tauto) (by tauto) (by tauto), post.regs r (by simp; tauto),
      rgb r (by tauto) (by tauto) (by tauto) (by tauto) (by tauto)]
  · have ne : lvAddr y ≠ lvAddr y + 8 := by intro eq; have := congrArg BitVec.toNat eq; rw [lv_low _ (by omega), lv_high _ (by omega)] at this; omega
    have hn := post.node
    rw [bq] at hn
    rw [read128, mt, mt, if_pos rfl, if_neg ne, if_pos rfl]; exact hn
  · intro a ha low high
    have out : a.toNat < 192 ∨ 232 ≤ a.toNat := by change ¬ (192 ≤ a.toNat ∧ a.toNat < 192+40) at ha; omega
    have notlit (n : ℕ) (hl : 192 ≤ n) (hu : n < 232) : a ≠ WN n := by
      intro eq; rw [eq, toNat_ofNat_lt (by omega)] at out; omega
    rw [mt, if_neg high, if_neg low, post.frame a (by change ¬ (192+8 ≤ a.toNat ∧ a.toNat < 192+8+32); omega), mb]
    have n0 : a ≠ (192 : Word) := notlit 192 (by decide) (by decide)
    have n1 : a ≠ (200 : Word) := notlit 200 (by decide) (by decide)
    have n2 : a ≠ (208 : Word) := notlit 208 (by decide) (by decide)
    have n3 : a ≠ (216 : Word) := notlit 216 (by decide) (by decide)
    have n4 : a ≠ (224 : Word) := notlit 224 (by decide) (by decide)
    simp only [if_neg n0, if_neg n1, if_neg n2, if_neg n3, if_neg n4]

end ShrincsGolfCandidate.BigRung.M.Tree.REDUCE
