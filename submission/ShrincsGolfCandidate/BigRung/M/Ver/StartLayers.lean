import ShrincsGolfCandidate.BigRung.M.Ver.StartState

namespace ShrincsGolfCandidate.BigRung.M.Ver.Start

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open Spec (frozen partsOf SigFlat Prog)
open Rv (read128)

variable {im : Riscv.Image} (B : Blocks im) (H : Hash) {v : Inputs}

theorem compare_pk (s : MachineState) (pc : s.pc = B.entry + 236) (hs : Keep v s) :
    Finish B H s 9 (pure (read128 s 200 == v.pk)) := by
  have iffWords : read128 s 200 = v.pk ↔ s.getMem 200 = s.getMem 64 ∧ s.getMem 208 = s.getMem 72 := by
    rw [← hs.pk]; change s.getMem 208 ++ s.getMem 200 = s.getMem 72 ++ s.getMem 64 ↔ _
    constructor
    · intro he; exact ⟨by simpa using congrArg Rv.lo64 he, by simpa using congrArg Rv.hi64 he⟩
    · rintro ⟨hl, hh⟩; rw [hl, hh]
  obtain ⟨l, sl, pcl, l6, l7, lm⟩ := B.low s pc
  have br := B.lowNe l pcl
  by_cases lo : s.getMem 200 = s.getMem 64
  · rw [if_neg (by rw [l6, l7, lo]; simp)] at br
    obtain ⟨u, su, pcu, u6, u7⟩ := B.high _ (show (l.setPC _).pc = _ from rfl)
    have pre := (sl.trans br).trans su
    have br' := B.highNe u pcu
    change u.getReg .x6 = l.getMem 208 at u6
    change u.getReg .x7 = l.getMem 72 at u7
    rw [lm.2] at u6 u7
    by_cases hi : s.getMem 208 = s.getMem 72
    · rw [if_neg (by rw [u6, u7, hi]; simp)] at br'
      rw [show (read128 s 200 == v.pk) = true from beq_iff_eq.mpr (iffWords.mpr ⟨lo, hi⟩)]
      exact Finish.pre (Run.steps (pre.trans br')) (finish_yes B rfl)
    · rw [if_pos (by rwa [u6, u7])] at br'
      rw [show (read128 s 200 == v.pk) = false from Bool.eq_false_iff.mpr (fun he => hi (iffWords.mp (eq_of_beq he)).2)]
      exact (Finish.pre (Run.steps (pre.trans br')) (finish_no B rfl)).le (by decide)
  · rw [if_pos (by rwa [l6, l7])] at br
    rw [show (read128 s 200 == v.pk) = false from Bool.eq_false_iff.mpr (fun he => lo (iffWords.mp (eq_of_beq he)).1)]
    exact (Finish.pre (Run.steps (sl.trans br)) (finish_no B rfl)).le (by decide)

def oneLayer (flat : SigFlat) (idx : ℕ) (i : Fin 4) (node : BitVec 128) :=
  VLAYER.layerProg i (idx / 2 ^ frozen.off i) node ((partsOf flat).ctrs.getD i 0)
    ((partsOf flat).lparts.getD i ([], [])).1 ((partsOf flat).lparts.getD i ([], [])).2

theorem layer_eq {s : MachineState} {flat : SigFlat} {idx : ℕ} (h : Sig.Fields s flat)
    (hi : (s.getMem 1280).toNat = idx) (i : Fin 4) : VLAYER.prog s i = oneLayer flat idx i (read128 s 200) := by
  have ofst : Spec.offset i = frozen.off i := by revert i; decide
  rw [VLAYER.prog, oneLayer, VLAYER.qOf, hi, ofst, ← h.parts]
  simp only [Sig.memoryParts, getD_fn, VLAYER.valsOf, VLAYER.pathOf, VLAYER.map_range_ofFn]
  rfl

def testRoot (pk : PublicKey) : Option (BitVec 128) → Prog Bool
  | none => pure false
  | some node => pure (node == pk)

def layerRest (flat : SigFlat) (idx : ℕ) (pk : PublicKey) (i : ℕ) (node : BitVec 128) (fuel : ℕ) : Prog Bool :=
  Spec.verifyLayers frozen idx (partsOf flat) i node fuel >>= testRoot pk

theorem layerRest_succ (flat : SigFlat) (idx : ℕ) (pk : PublicKey) (i : Fin 4) (node : BitVec 128) (n : ℕ) :
    layerRest flat idx pk i node (n+1) = oneLayer flat idx i node >>= fun o => match o with
      | none => pure false | some x => layerRest flat idx pk (i+1) x n := by
  unfold layerRest; rw [VLAYER.verifyLayers_succ, bind_assoc]; congr 1; funext o
  cases o <;> simp [testRoot]

theorem layers_run (legacy : VLAYER.LegacyGuard B.vlayer) (flat : SigFlat) (hu : Spec.unpack v.sig = some flat) (idx : ℕ) (hi : idx < 2 ^ 39)
    (n i : ℕ) (sz : i + n = 4) (s : MachineState) (hs : Keep v s) (hidx : (s.getMem 1280).toNat = idx)
    (pc : s.pc = if n = 0 then B.entry + 236 else B.entry + 212) (ix : s.getReg .x8 = W i) :
    Finish B H s (64006 * n + 9) (layerRest flat idx v.pk i (read128 s 200) n) := by
  induction n generalizing i s with
  | zero =>
    simpa [layerRest, Spec.verifyLayers, testRoot] using compare_pk B H s (by simpa using pc) hs
  | succ n ih =>
    let j : Fin 4 := ⟨i, by omega⟩
    obtain ⟨a, sa, pca, ax, al, ai, am⟩ := B.layer s (by simpa using pc)
    have ka := hs.same am
    have ia : (a.getMem 1280).toNat = idx := by rw [am.2, hidx]
    have pre := ka.preLayer j (ax.trans ix) (ia ▸ hi) (by rw [al]; exact B.even 220 (by decide))
    obtain ⟨u, k, c, r, hk, hc, pcu, post⟩ := VLAYER.contract B.vlayer legacy H j a pca pre
    have memnode : read128 a 200 = read128 s 200 := by unfold read128; rw [am.2, am.2]
    have equiv := (layer_eq (ka.fields hu) ia j).trans (congrArg (oneLayer flat idx j) memnode)
    have run : Run H im s u 64002 (Spec.qtrace H (oneLayer flat idx j (read128 s 200))) := by
      rw [← equiv]; exact ⟨_, _, (Rv.Reaches.of_steps sa).trans r, by omega, by omega⟩
    have ku := ka.layer post
    have ui : u.getReg .x8 = W i := (post.regs _ (by decide)).trans (ai.trans ix)
    have uid : (u.getMem 1280).toNat = idx := by rw [post.frame _ (by unfold VLAYER.Writes; decide)]; exact ia
    rw [al] at pcu
    have branch := B.verdict u pcu
    have ret := post.res
    rw [equiv] at ret
    rw [show i = j.val from rfl, layerRest_succ]
    apply Finish.le (b := 64002 + (4 + (64006*n + 9))) _ (by omega)
    apply Finish.bind run
    cases ev : Spec.eval H (oneLayer flat idx j (read128 s 200)) with
    | none =>
      rw [ev] at ret
      rw [if_pos (show u.getReg .x10 ≠ u.getReg .x0 by rw [ret]; exact (by decide : (1 : Word) ≠ 0))] at branch
      exact (Finish.pre (Run.steps branch) (finish_no B rfl)).le (by omega)
    | some node =>
      rw [ev] at ret
      have unode := post.node node (equiv ▸ ev)
      rw [if_neg (show ¬u.getReg .x10 ≠ u.getReg .x0 by rw [ret]; exact not_not_intro rfl)] at branch
      obtain ⟨b, sb, pcb, bx, b6, bm⟩ := B.nextL _ (show (u.setPC _).pc = _ from rfl)
      have back := B.layerBack b pcb
      have bix : b.getReg .x8 = W (i+1) := by
        change b.getReg .x8 = u.getReg .x8 + 1 at bx
        rw [bx, ui]; exact (BitVec.ofNat_add (n := 64) i 1).symm
      have dest : (if b.getReg .x8 ≠ b.getReg .x6 then B.entry + 212 else B.entry + 236) =
          (if n = 0 then B.entry + 236 else B.entry + 212) := by
        rw [bix, b6]; by_cases hn : n = 0
        · have e : i+1 = 4 := by omega
          simp [hn, e, W]
        · have ne : W (i+1) ≠ 4 := by
            intro eq; have e := congrArg BitVec.toNat eq; rw [Dig.UTUPLE.toNat_W (by omega)] at e; change i+1 = 4 at e; omega
          rw [if_pos ne, if_neg hn]
      rw [dest] at back
      let endpc := if n = 0 then B.entry + 236 else B.entry + 212
      have mem (a' : Word) : (b.setPC endpc).getMem a' = u.getMem a' := bm.2 a'
      have rest := ih (i+1) (by omega) (b.setPC endpc) (((ku.pc _).same bm).pc endpc)
        (by rw [mem]; exact uid) rfl (by exact bix)
      have endnode : read128 (b.setPC endpc) 200 = node := by unfold read128; rw [mem, mem]; exact unode
      rw [endnode] at rest
      exact Finish.pre (Run.steps ((branch.trans sb).trans back)) rest

end ShrincsGolfCandidate.BigRung.M.Ver.Start

#print axioms ShrincsGolfCandidate.BigRung.M.Ver.Start.layers_run
