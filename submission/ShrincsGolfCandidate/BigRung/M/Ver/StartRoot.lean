import ShrincsGolfCandidate.BigRung.M.Ver.StartForest
import ShrincsGolfCandidate.BigRung.M.Ver.StartLayers

namespace ShrincsGolfCandidate.BigRung.M.Ver.Start

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open Rv (read128 Reaches)
open Spec (SigFlat frozen Admissible digestIndex)

private theorem rootTag (x : Word) : (x <<< 24) ||| 12 = Spec.AF 12 0 0 (x.setWidth 40) := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [Spec.AF, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_append, BitVec.getLsbD_setWidth]
  interval_cases j <;> simp (config := {decide := true})

theorem root_query {v : Inputs} {s : MachineState} {idx : ℕ} (h : Keep v s) (hi : idx < 2 ^ 39)
    (r : Fin 4 → BitVec 128) (roots : Roots r 4 s) (ax : s.getReg .x10 = 704) (al : s.getReg .x11 = 128)
    (tag : s.getMem 704 = Spec.AF 12 0 0 (BitVec.ofNat 40 idx)) :
    Lib.HN.query s = Spec.rootsQuery (Spec.wordAF 12 0 0 idx) (List.ofFn r) := by
  have count : Lib.HN.blocks s = 1 := by unfold Lib.HN.blocks; rw [al]; rfl
  rw [Lib.HN.query, count, ax]; erw [Spec.froot_bridge idx (by omega) r]
  apply Eq.trans _ (Lib.froot_words _ r); congr 1
  change s.getMem 704 :: s.readWords 712 (8+7) = _
  rw [tag, VLAYER.readWords_add]; congr 1
  have zeros : s.readWords 776 7 = List.replicate 7 0 := by
    apply VLAYER.readWords_zero; intro j hj
    have addr : (776 : Word) + W (8*j) = W (776 + 8*j) := (BitVec.ofNat_add 776 (8*j)).symm
    have num := Dig.UTUPLE.toNat_W (n := 776 + 8*j) (by omega)
    rw [addr]; apply h.zero
    · unfold Static; rw [num]; omega
    · rw [num]; omega
    · rw [num]; omega
  change s.readWords 712 8 ++ s.readWords 776 7 = _
  rw [zeros]; congr 1
  change [s.getMem (rootLo 0), s.getMem (rootHi 0), s.getMem (rootLo 1), s.getMem (rootHi 1),
    s.getMem (rootLo 2), s.getMem (rootHi 2), s.getMem (rootLo 3), s.getMem (rootHi 3)] = _
  rw [(roots 0 (by decide)).1, (roots 0 (by decide)).2, (roots 1 (by decide)).1, (roots 1 (by decide)).2,
      (roots 2 (by decide)).1, (roots 2 (by decide)).2, (roots 3 (by decide)).1, (roots 3 (by decide)).2]; rfl

def afterForest (v : Inputs) (flat : SigFlat) (idx : ℕ) (roots : List (BitVec 128)) : Spec.Prog Bool := do
  let a ← Spec.ask (Spec.rootsQuery (Spec.wordAF 12 0 0 idx) roots)
  layerRest flat idx v.pk 0 (Spec.T128 a) 4

variable {im : Riscv.Image} (B : Blocks im) (H : Hash) {v : Inputs}

theorem root_prepare (d : BitVec 256) (r : Fin 4 → BitVec 128) (s : MachineState)
    (pc : s.pc=B.entry+180) (hs : Keep v s) (data : Parsed d s) (roots : Roots r 4 s) :
    let q := Spec.rootsQuery (Spec.wordAF 12 0 0 (digestIndex d).toNat) (List.ofFn r)
    ∃ u, Run H im s u 271 (Spec.qtrace H (Spec.ask q)) ∧ u.pc=B.entry+212 ∧
      Keep v u ∧ (u.getMem 1280).toNat=(digestIndex d).toNat ∧ u.getReg .x8=0 ∧
      read128 u 200=Spec.T128 (H q) := by
  dsimp only
  obtain ⟨a, sa, pa, ax, al, link, sp, mem⟩ := B.root s pc
  have ka : Keep v a := by
    apply hs.frame sp; intro x hx; rw [mem, if_neg]; rintro rfl
    rcases hx with hx|h|h <;> first | exact (by decide : ¬Static 704) hx | exact (by decide : (704 : Word) ≠ 176) h | exact (by decide : (704 : Word) ≠ 184) h
  have rootsA : Roots r 4 a := by
    intro j hj; rw [mem, if_neg ((by decide : ∀ i, rootLo i ≠ 704) j), mem, if_neg ((by decide : ∀ i, rootHi i ≠ 704) j)]
    exact roots j hj
  have tag : a.getMem 704 = Spec.AF 12 0 0 (BitVec.ofNat 40 (digestIndex d).toNat) := by
    rw [mem, if_pos rfl, rootTag, ← data.idx]
    rw [← BitVec.setWidth_ofNat_of_le (by decide : 40 ≤ 64), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  let q := Spec.rootsQuery (Spec.wordAF 12 0 0 (digestIndex d).toNat) (List.ofFn r)
  have hq : Lib.HN.query a = q := root_query ka (digestIndex d).isLt r rootsA ax al tag
  obtain ⟨t, rt, pt, tp⟩ := Lib.HN.contract B.hn H a pa
    ⟨by rw [al]; decide, by rw [al]; decide, by rw [ax]; decide, by rw [ax,al]; decide,
      by rw [link]; exact B.even 208 (by decide)⟩
  have cost : Lib.HN.blocks a = 1 := by unfold Lib.HN.blocks; rw [al]; rfl
  change Reaches H im a t 4 (3+130*(Lib.HN.blocks a+1)) [Lib.HN.query a] at rt
  rw [cost,hq] at rt
  have run : Run H im s t 270 (Spec.qtrace H (Spec.ask q)) := ⟨_,_,(Reaches.of_steps sa).trans rt,by decide,by decide⟩
  obtain ⟨u, su, pu, ux, um⟩ := B.layers t (pt.trans link)
  have node : read128 u 200 = Spec.T128 (H q) := by
    unfold read128; rw [um.2, um.2, ← hq]; exact tp.node
  have ix : (u.getMem 1280).toNat = (digestIndex d).toNat := by
    rw [um.2, tp.frame _ (by decide), mem, if_neg (by decide), data.idx]
  exact ⟨u,run.cat (.steps su),pu,(ka.hn tp).same um,ix,ux,node⟩

theorem root_layers (legacy : VLAYER.LegacyGuard B.vlayer) (flat : SigFlat) (hu : Spec.unpack v.sig = some flat) (d : BitVec 256)
    (r : Fin 4 → BitVec 128) (s : MachineState) (pc : s.pc = B.entry + 180) (hs : Keep v s)
    (data : Parsed d s) (roots : Roots r 4 s) : Finish B H s 256304 (afterForest v flat (digestIndex d).toNat (List.ofFn r)) := by
  obtain ⟨u,run,pu,ku,ix,ux,node⟩ := root_prepare B H d r s pc hs data roots
  have rest := layers_run B H legacy flat hu _ (digestIndex d).isLt 4 0 rfl u ku ix pu ux
  rw [node] at rest
  unfold afterForest
  apply Finish.bind (d := 256033) run
  rw [Spec.eval_ask]
  exact rest

theorem after_admit (legacy : VLAYER.LegacyGuard B.vlayer) (htree : TreeHyp im B.vtree) (flat : SigFlat) (hu : Spec.unpack v.sig = some flat)
    (d : BitVec 256) (hd : Admissible d) (s : MachineState) (pc : s.pc = B.entry + 124) (hs : Keep v s) (data : Parsed d s) :
    Finish B H s 336861 (forestProg flat d >>= afterForest v flat (digestIndex d).toNat) := by
  obtain ⟨t, rt, pt, kt, dt, roots⟩ := forest_run B htree H flat hu d hd s pc hs data
  apply Finish.bind (d := 256304) (p := forestProg flat d) rt
  rw [forest_eval]
  exact root_layers B H legacy flat hu d _ t pt kt dt roots

end ShrincsGolfCandidate.BigRung.M.Ver.Start

#print axioms ShrincsGolfCandidate.BigRung.M.Ver.Start.after_admit
