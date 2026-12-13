import ShrincsGolfCandidate.Match.SparseCorrect
import ShrincsGolfCandidate.Match.UnsentSignBase

/-! # Checkpoints on the planted oracle come entirely from the existing circuit. -/

namespace ShrincsGolfCandidate.S2769.Red.PkACD
open ShrincsGolf OracleComp
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Red (getD_map_range)

variable {h : Hash} {seed : BitVec 128} {v : CircuitVals}
  (ha : SiteAgrees h v) (hs : TreeStarts h seed v 3 ⟨0, by decide⟩)

def topCache (v : CircuitVals) : Sparse.Cache :=
  (List.range (htN 3)).map fun lf => (List.range (htL 3)).map fun c =>
    Corr.marks fun t => (openedVal v 3 ⟨0, by decide⟩ (List.replicate (htL 3) (42 - t)) lf).getD c 0

include ha hs

theorem opened_top (lf : Fin (htN 3)) (ds : List Nat) (hd : ∀ c, ds.getD c 0 ≤ htW 3 - 1) :
    Corr.opened h seed 3 0 ds lf.val = openedAt v 3 ⟨0, by decide⟩ lf ds := by
  have e := Corr.eval_leaf h seed 3 0 lf.val hd
  rw [Corr.coef, eval_coefsM] at e
  have e' := eval_htLeafM ha 3 ⟨0, by decide⟩ lf (coefsAt h seed 3 0 (lf.val / 12)) ds
    (fun c => (hs lf c).symm) (fun c _ => hd c)
  exact congrArg Prod.snd (e.symm.trans e')

theorem cache_eq : Corr.cache3 h seed = topCache v := by
  unfold Corr.cache3 Corr.slots3 topCache
  refine List.map_congr_left fun lf hl => List.map_congr_left fun c hc => ?_
  have hlf := List.mem_range.mp hl
  have hci := List.mem_range.mp hc
  have get (t : Nat) (ht : t ≤ 42) :
      Corr.cval h seed 3 0 lf c t = (openedVal v 3 ⟨0, by decide⟩ (List.replicate (htL 3) (42 - t)) lf).getD c 0 := by
    let ds := List.replicate (htL 3) (42 - t)
    have hd (i : Nat) : ds.getD i 0 ≤ htW 3 - 1 := by
      change ds.getD i 0 ≤ 42
      by_cases hi : i < ds.length
      · rw [List.getD_eq_getElem _ _ hi, List.getElem_replicate]; omega
      · rw [List.getD_eq_default _ _ (by omega)]; decide
    have e : ds.getD c 0 = 42 - t := by
      rw [List.getD_eq_getElem _ _ (by simpa [ds] using hci), List.getElem_replicate]
    have w : htW 3 - 1 = 42 := rfl
    unfold openedVal
    erw [dif_pos hlf, ← opened_top ha hs ⟨lf, hlf⟩ ds hd, Corr.opened, getD_map_range _ _ hci,
      e, w, show 42 - (42 - t) = t by omega]
  simp only [Corr.marks, get 0 (by decide), get 8 (by decide), get 16 (by decide), get 24 (by decide),
    get 32 (by decide), get 40 (by decide), get 42 (by decide)]

theorem eval_open_top (lf : Fin (htN 3)) (ds : List Nat) (hd : ∀ c, ds.getD c 0 ≤ htW 3 - 1) :
    evalWithAnswerFn h (Sparse.openM lf.val ((topCache v).getD lf.val []) ds) = openedAt v 3 ⟨0, by decide⟩ lf ds := by
  rw [← cache_eq ha hs, Corr.eval_openM h seed lf.val lf.isLt ds]
  exact opened_top ha hs lf ds hd

end ShrincsGolfCandidate.S2769.Red.PkACD
