import ShrincsGolfCandidate.BigRung.M.Ver.StartState

namespace ShrincsGolfCandidate.BigRung.M.Ver.Start

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open Rv (read128 Reaches)
open Spec (frozen partsOf SigFlat digestIndex digestChild digestRank Admissible)

def treeProg (s : MachineState) (i : Fin 4) (rho : ℕ) :=
  Spec.verifyTree frozen (s.getMem 1280).toNat i (s.getMem (W (1288 + 8*i))).toNat (frozen.unrankCodeword rho)
    ((List.range 11).map (fun j => VLAYER.valAt s (2064 + 288*i + 16*j) (117 + 11*i + j)),
     (List.range 7).map (fun j => read128 s (W (2240 + 288*i + 16*j))))

structure TreePre (i : Fin 4) (rho : ℕ) (s : MachineState) : Prop where
  a0 : s.getReg .x10 = W i
  sp : s.getReg .x2 = W Rv.DATA.base
  loaded : Image.Loaded s
  idx : (s.getMem 1280).toNat < 2 ^ 39
  ct : (s.getMem (W (1288 + 8*i))).toNat < 128
  rank : rho < Spec.CODEWORDS
  rev : ∀ g : Fin Spec.child.k, s.getByte (W (1384 + g)) = BitVec.ofNat 8 (Dig.UNRANK.revByte rho g)
  rev7 : s.getByte 1391 = 0
  word : ∀ (g : Fin Spec.child.k) j, j < 4 → s.getByte (W (1392 + 4*g + j)) = BitVec.ofNat 8 (Dig.UNRANK.wordByte rho g j)
  cb : s.getMem 176 = 0 ∧ s.getMem 184 = 0
  nb : s.getMem 232 = 0 ∧ s.getMem 240 = 0 ∧ s.getMem 248 = 0
  link : (s.getReg .x1).toNat % 2 = 0

def TreeWrites (a : Word) : Prop := Rv.CB.contains a ∨ (Rv.NB.sub 0 40).contains a ∨ Rv.GB.contains a ∨ Rv.FB.contains a

structure TreePost (s t : MachineState) (node : BitVec 128) : Prop where
  node_eq : read128 t 200 = node
  frame : ∀ a, ¬TreeWrites a → t.getMem a = s.getMem a
  cb : t.getMem 176 = 0 ∧ t.getMem 184 = 0
  sp : t.getReg .x2 = s.getReg .x2
  counter : t.getReg .x8 = s.getReg .x8

def TreeHyp (im : Riscv.Image) (entry : Word) : Prop :=
  ∀ (H : Hash) (i : Fin 4) (rho : ℕ) (s : MachineState), s.pc = entry → TreePre i rho s →
    ∃ t k c, Reaches H im s t k c (Spec.qtrace H (treeProg s i rho)) ∧ k ≤ 2604 ∧ c ≤ 19123 ∧
      t.pc = s.getReg .x1 ∧ TreePost s t (Spec.eval H (treeProg s i rho))

def decodedDigest (d : BitVec 256) : Spec.Gen.DigestFields :=
  ⟨(digestIndex d).toNat, List.ofFn (digestChild d), List.ofFn (digestRank d)⟩

def treeSpec (flat : SigFlat) (d : BitVec 256) (i : ℕ) :=
  let f := decodedDigest d
  Spec.verifyTree frozen f.idx i (f.cs.getD i 0) (frozen.unrankCodeword (f.ranks.getD i 0))
    ((partsOf flat).fparts.getD i ([], []))

structure Parsed (d : BitVec 256) (s : MachineState) : Prop where
  idx : (s.getMem 1280).toNat = (digestIndex d).toNat
  ct : ∀ i : Fin 4, (s.getMem (W (1288 + 8*i))).toNat = digestChild d i
  rho : ∀ i : Fin 4, (s.getMem (W (1320 + 8*i))).toNat = digestRank d i

theorem childBound (d : BitVec 256) (i : Fin 4) : digestChild d i < 128 := (d.extractLsb' (Spec.childIndexOffset i) 7).isLt

def ForestAddr (a : Word) : Prop := (704 ≤ a.toNat ∧ a.toNat < 832) ∨ (1280 ≤ a.toNat ∧ a.toNat < 1352)

instance (a : Word) : Decidable (ForestAddr a) := by unfold ForestAddr; infer_instance

def ForestFrame (s t : MachineState) : Prop := ∀ a, ForestAddr a → t.getMem a = s.getMem a

theorem Parsed.move {d : BitVec 256} {s t : MachineState} (p : Parsed d s) (h : ForestFrame s t) : Parsed d t := by
  refine ⟨by rw [h _ (by decide), p.idx], fun i => ?_, fun i => ?_⟩
  · rw [h _ ((by decide : ∀ i : Fin 4, ForestAddr (W (1288 + 8*i))) i), p.ct]
  · rw [h _ ((by decide : ∀ i : Fin 4, ForestAddr (W (1320 + 8*i))) i), p.rho]

theorem tree_eq {s : MachineState} {flat : SigFlat} {d : BitVec 256} (h : Sig.Fields s flat) (p : Parsed d s) (i : Fin 4) :
    treeProg s i (digestRank d i) = treeSpec flat d i := by
  unfold treeProg treeSpec decodedDigest
  rw [p.idx, p.ct, ← h.parts]
  dsimp only
  erw [getD_fn (digestChild d) i 0, getD_fn (digestRank d) i 0]
  simp only [Sig.memoryParts, Spec.FOREST_TREES, getD_fn, VLAYER.map_range_ofFn]
  rfl

variable {im : Riscv.Image} (B : Blocks im) (htree : TreeHyp im B.vtree) (H : Hash) {v : Inputs}
include htree

theorem tree_call (flat : SigFlat) (hu : Spec.unpack v.sig = some flat) (d : BitVec 256) (hd : Admissible d)
    (i : Fin 4) (s : MachineState) (pc : s.pc = B.entry + 128) (hs : Keep v s) (parsed : Parsed d s)
    (si : s.getReg .x8 = W i) : ∃ t, Run H im s t 20131 (Spec.qtrace H (treeSpec flat d i)) ∧
      t.pc = B.entry + 148 ∧ t.getReg .x8 = W i ∧ read128 t 200 = Spec.eval H (treeSpec flat d i) ∧
      Keep v t ∧ ForestFrame s t := by
  obtain ⟨a, sa, pca, ax, al, ai, am⟩ := B.rank i s pc si
  have ka := hs.same am
  have rankEq : Dig.UNRANK.rhoN a = digestRank d i := (congrArg BitVec.toNat ax).trans (parsed.rho i)
  have pr : Dig.UNRANK.Pre a := ⟨rankEq ▸ hd.2 i, ka.sp, ka.loaded, by rw [al]; exact B.even 140 (by decide)⟩
  obtain ⟨u, ru, pcu, pu⟩ := Dig.UNRANK.contract B.unrank H a pca pr
  have hi6 := (Dig.UNRANK.subset_facts (Dig.UNRANK.rhoN a % 21) (Nat.mod_lt _ (by decide))).2.1
  have r1 : Run H im s u 1005 [] := ⟨_, _, (Reaches.of_steps sa).trans ru, by beta_reduce; omega, by beta_reduce; omega⟩
  have ku : Keep v u := by
    apply ka.frame (pu.regs _ (by decide)); intro x hx; apply pu.mem
    rcases hx with hx|rfl|rfl <;> first | decide | unfold Static at hx; omega
  have f1 : ForestFrame s u := by
    intro x hx; rw [pu.mem _ (by unfold ForestAddr at hx; omega), am.2]
  have ui := (pu.regs .x8 (by decide)).trans (ai.trans si)
  rw [al] at pcu
  obtain ⟨b, sb, pcb, bx, bl, bi, bm⟩ := B.tree u pcu
  have kb := ku.same bm
  have fb : ForestFrame s b := fun x hx => (bm.2 x).trans (f1 x hx)
  have db := parsed.move fb
  have bytemem := Dig.UNRANK.getByte_congr bm.2
  have pre : TreePre i (digestRank d i) b := by
    refine ⟨bx.trans ui, kb.sp, kb.loaded, db.idx ▸ (digestIndex d).isLt, db.ct i ▸ childBound d i,
      hd.2 i, ?_, ?_, ?_, kb.cb, kb.nb, by rw [bl]; exact B.even 148 (by decide)⟩
    · intro g; rw [bytemem, pu.rev, rankEq]
    · rw [bytemem]; exact pu.rev7
    · intro g j hj; rw [bytemem, pu.word g j hj, rankEq]
  obtain ⟨t, k, c, rt, hk, hc, pct, pt⟩ := htree H i (digestRank d i) b pcb pre
  have equiv := tree_eq (kb.fields hu) db i
  rw [equiv] at rt pt
  refine ⟨t, ?_, pct.trans bl, pt.counter.trans (bi.trans ui), pt.node_eq, ?_, ?_⟩
  · exact ((r1.cat (Run.steps sb)).cat (show Run H im b t 19123 _ from ⟨k,c,rt,by omega,hc⟩)).le (by decide)
  · apply kb.move pt.sp _ pt.cb; intro x hx; apply pt.frame
    change ¬((128 ≤ x.toNat ∧ x.toNat < 192) ∨ (192 ≤ x.toNat ∧ x.toNat < 232) ∨
      (512 ≤ x.toNat ∧ x.toNat < 576) ∨ (576 ≤ x.toNat ∧ x.toNat < 704))
    unfold Static at hx; omega
  · intro x hx; apply Eq.trans _ (fb x hx); apply pt.frame
    change ¬((128 ≤ x.toNat ∧ x.toNat < 192) ∨ (192 ≤ x.toNat ∧ x.toNat < 232) ∨
      (512 ≤ x.toNat ∧ x.toNat < 576) ∨ (576 ≤ x.toNat ∧ x.toNat < 704))
    unfold ForestAddr at hx; omega

end ShrincsGolfCandidate.BigRung.M.Ver.Start

#print axioms ShrincsGolfCandidate.BigRung.M.Ver.Start.tree_call
