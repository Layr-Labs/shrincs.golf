import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.Assemble

/-!
# RHO-B1 · two- and three-level splits (generic, for assembling the slice certificates)
Kernel-checked, standard axioms only.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1

open ShrincsGolfCandidate.Bgs4.Ext2899.D180 ShrincsGolfCandidate.Bgs4.Ext2899.D180.Codebook
open ShrincsGolfCandidate.Bgs4.Ext2899.D180.BgsLocal

theorem dfs1_level2 (leaf : SSt → Nat × Nat) (hl : ∀ st : SSt, (st.am = 0 ∨ st.em = 0) → leaf st = (0, 0))
    (k n : Nat) (st : SSt) :
    dfs1 leaf (rows k (n + 2)) k st =
      ((List.range (bgsCap k + 1)).map fun a => ((List.range (bgsCap (k + 1) + 1)).map fun b =>
        dfs1 leaf (rows (k + 2) n) (k + 2) (sstep (k + 1) b (sstep k a st))).sum).sum := by
  rw [dfs1_level leaf hl k (n + 1)]
  congr 1; apply List.map_congr_left; intro a _
  rw [dfs1_level leaf hl (k + 1) n]

theorem pdfs_level2 (leaf : PSt → Nat × Nat)
    (hl : ∀ st : PSt, (st.am = 0 ∨ st.e1 = 0 ∨ st.e2 = 0) → leaf st = (0, 0)) (k n : Nat) (st : PSt) :
    pdfs leaf (rows k (n + 2)) k st =
      ((List.range (2 * bgsCap k + 1)).map fun a => ((List.range (2 * bgsCap (k + 1) + 1)).map fun b =>
        pdfs leaf (rows (k + 2) n) (k + 2) (pstep (k + 1) b (pstep k a st))).sum).sum := by
  rw [pdfs_level leaf hl k (n + 1)]
  congr 1; apply List.map_congr_left; intro a _
  rw [pdfs_level leaf hl (k + 1) n]

theorem pdfs_level3 (leaf : PSt → Nat × Nat)
    (hl : ∀ st : PSt, (st.am = 0 ∨ st.e1 = 0 ∨ st.e2 = 0) → leaf st = (0, 0)) (k n : Nat) (st : PSt) :
    pdfs leaf (rows k (n + 3)) k st =
      ((List.range (2 * bgsCap k + 1)).map fun a => ((List.range (2 * bgsCap (k + 1) + 1)).map fun b =>
        ((List.range (2 * bgsCap (k + 2) + 1)).map fun c =>
          pdfs leaf (rows (k + 3) n) (k + 3) (pstep (k + 2) c (pstep (k + 1) b (pstep k a st)))).sum).sum).sum := by
  rw [pdfs_level leaf hl k (n + 2)]
  congr 1; apply List.map_congr_left; intro a _
  rw [pdfs_level2 leaf hl (k + 1) n]

end ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1
