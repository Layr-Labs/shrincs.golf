import ShrincsGolfCandidate.BigRung.M.Ver.StartTreeCall

namespace ShrincsGolfCandidate.BigRung.M.Ver.Start

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open Spec (SigFlat Admissible)
open Rv (lo64 hi64)

def rootLo (i : Fin 4) := W (712 + 16*i)
def rootHi (i : Fin 4) := W (720 + 16*i)

def Roots (r : Fin 4 → BitVec 128) (n : ℕ) (s : MachineState) : Prop :=
  ∀ j : Fin 4, j.val < n → s.getMem (rootLo j) = lo64 (r j) ∧ s.getMem (rootHi j) = hi64 (r j)

private theorem loRange : ∀ i : Fin 4, 712 ≤ (rootLo i).toNat ∧ (rootLo i).toNat < 776 := by decide
private theorem hiRange : ∀ i : Fin 4, 712 ≤ (rootHi i).toNat ∧ (rootHi i).toNat < 776 := by decide
private theorem diff : ∀ i j : Fin 4, rootLo j ≠ rootHi i ∧ (j ≠ i → rootLo j ≠ rootLo i ∧ rootHi j ≠ rootHi i) := by decide

theorem Roots.move {r n s t} (h : Roots r n s) (f : ForestFrame s t) : Roots r n t := by
  intro j hj; obtain ⟨hl, hh⟩ := h j hj
  rw [f _ ((by decide : ∀ j, ForestAddr (rootLo j)) j), f _ ((by decide : ∀ j, ForestAddr (rootHi j)) j)]
  exact ⟨hl, hh⟩

theorem Roots.store {r s t} (i : Fin 4) (h : Roots r i s) (node : Rv.read128 s 200 = r i)
    (mem : ∀ a, t.getMem a = if a = rootHi i then s.getMem 208 else if a = rootLo i then s.getMem 200 else s.getMem a) :
    Roots r (i.val+1) t := by
  intro j hj
  rw [mem, mem, if_neg (diff i j).1]
  by_cases eq : j = i
  · subst j; rw [if_pos rfl, if_pos rfl]; exact Sig.words_of_read128 node
  · rw [if_neg ((diff i j).2 eq).1, if_neg ((diff i j).2 eq).2, if_neg (Ne.symm (diff j i).1)]
    apply h; have : j.val ≠ i.val := fun e => eq (Fin.ext e); omega

variable {im : Riscv.Image} (B : Blocks im) (htree : TreeHyp im B.vtree) (H : Hash) {v : Inputs}
include htree

theorem forest_iter (flat : SigFlat) (hu : Spec.unpack v.sig = some flat) (d : BitVec 256) (hd : Admissible d)
    (s : MachineState) (pc : s.pc = B.entry + 128) (hs : Keep v s) (data : Parsed d s) (ctr : s.getReg .x8 = 0)
    (n : ℕ) (hn : n ≤ 4) : ∃ t, Run H im s t (101016*n)
        (((List.range n).map (fun i => Spec.qtrace H (treeSpec flat d i))).flatten) ∧
      t.pc = (if n = 4 then B.entry + 180 else B.entry + 128) ∧ t.getReg .x8 = W n ∧ Keep v t ∧ Parsed d t ∧
      Roots (fun i => Spec.eval H (treeSpec flat d i)) n t := by
  induction n with
  | zero => exact ⟨s, ⟨0,0,.refl s,le_rfl,le_rfl⟩, pc, ctr, hs, data, fun _ hj => by omega⟩
  | succ n ih =>
    let i : Fin 4 := ⟨n, by omega⟩
    obtain ⟨t, r, pt, ti, kt, dt, roots⟩ := ih (by omega)
    rw [if_neg (by omega)] at pt
    obtain ⟨u, ru, pu, ui, node, ku, fu⟩ := tree_call B htree H flat hu d hd i t pt kt dt ti
    have du := dt.move fu
    obtain ⟨a, sa, pa, ax, a6, sp, mem⟩ := B.store i u pu ui
    change ∀ x, a.getMem x = if x = rootHi i then u.getMem 208 else if x = rootLo i then u.getMem 200 else u.getMem x at mem
    have outside (x : Word) (hx : x.toNat < 712 ∨ 776 ≤ x.toNat) : a.getMem x = u.getMem x := by
      have ne1 : x ≠ rootHi i := by rintro rfl; have := hiRange i; omega
      have ne2 : x ≠ rootLo i := by rintro rfl; have := loRange i; omega
      rw [mem, if_neg ne1, if_neg ne2]
    have ka : Keep v a := by
      apply ku.frame sp; intro x hx; apply outside
      rcases hx with hx|rfl|rfl <;> first | decide | unfold Static at hx; omega
    have da : Parsed d a := by
      refine ⟨by rw [outside _ (by decide), du.idx], fun j => ?_, fun j => ?_⟩
      · rw [outside _ (.inr ((by decide : ∀ j : Fin 4, 776 ≤ (W (1288 + 8*j)).toNat) j)), du.ct]
      · rw [outside _ (.inr ((by decide : ∀ j : Fin 4, 776 ≤ (W (1320 + 8*j)).toNat) j)), du.rho]
    have newRoots := Roots.store (r := fun j : Fin 4 => Spec.eval H (treeSpec flat d j)) i (Roots.move roots fu) node mem
    have back := B.treeBack a pa
    have test : (if a.getReg .x8 ≠ a.getReg .x6 then B.entry + 128 else B.entry + 180) =
        (if n+1 = 4 then B.entry + 180 else B.entry + 128) := by
      rw [ax, a6]; change (if W (n+1) ≠ 4 then _ else _) = _
      by_cases endn : n+1 = 4
      · rw [if_pos endn, endn]; rfl
      · have ne : W (n+1) ≠ 4 := by
          intro e; have en := congrArg BitVec.toNat e; rw [Dig.UTUPLE.toNat_W (by omega)] at en; exact endn en
        rw [if_neg endn, if_pos ne]
    rw [test] at back
    let dest := if n+1 = 4 then B.entry + 180 else B.entry + 128
    refine ⟨a.setPC dest, ?_, rfl, ax, ka.pc dest, da.move (fun _ _ => rfl), newRoots⟩
    have all := ((r.cat ru).cat (Run.steps (sa.trans back)))
    rw [List.range_succ, List.map_append, List.flatten_append, List.map_singleton, List.flatten_singleton]
    rw [List.append_nil] at all
    exact all.le (by omega)

end ShrincsGolfCandidate.BigRung.M.Ver.Start

#print axioms ShrincsGolfCandidate.BigRung.M.Ver.Start.forest_iter
