import ShrincsGolfCandidate.Bgs4.WidthProjected
import ShrincsGolfCandidate.Bgs4.Budgets

namespace ShrincsGolfCandidate.Bgs4.WidthProjected
open ShrincsGolf OracleComp OracleSpec Wire Scheme Codebook
open Security.Circuit

theorem run_bind {α β : Type} (p : OracleComp HashSpec α) (k : α → OracleComp HashSpec β) :
    run (p >>= k) = (run p >>= fun x => run (k x)) := by
  induction p using OracleComp.inductionOn with
  | pure x => simp
  | query_bind q f ih =>
    rw [bind_assoc]
    change (hQuery q >>= fun raw => run (f (WidthAction.reply wots q raw) >>= k)) =
      ((hQuery q >>= fun raw => run (f (WidthAction.reply wots q raw))) >>= fun x => run (k x))
    rw [bind_assoc]
    exact bind_congr fun raw => ih _

theorem run_query_bind {α : Type} (q : Query) (k : BitVec 256 → OracleComp HashSpec α) :
    run (hQuery q >>= k) = (hQuery q >>= fun raw => run (k (WidthAction.reply wots q raw))) := rfl

theorem run_onlyQueries {α : Type} {P : Query → Prop} {p : OracleComp HashSpec α}
    (hp : Budgets.OnlyQueries P p) : Budgets.OnlyQueries P (run p) := by
  induction p using OracleComp.inductionOn with
  | pure x => trivial
  | query_bind q k ih => exact ⟨hp.1,fun raw => ih _ (hp.2 _)⟩

theorem run_search {α : Type} (mk : Nat → Query) (d e : BitVec 256 → Option α)
    (he : ∀ i raw, d (WidthAction.reply wots (mk i) raw) = e raw) (fuel c : Nat) :
    run (searchLoop mk d fuel c) = searchLoop mk e fuel c := by
  induction fuel generalizing c with
  | zero => rfl
  | succ n ih =>
    simp only [searchLoop,run_query_bind]
    refine bind_congr fun raw => ?_
    rw [he]
    cases e raw <;> first | rfl | exact ih _

theorem run_search_wots (l : Fin D_LAYERS) (tr lf : Nat) (nd : Node) (fuel c : Nat) :
    run (searchLoop (fun i => wireHWots l.val tr lf i nd) (decodeWots l.val) fuel c) =
      searchLoop (fun i => wireHWots l.val tr lf i nd) (WidthBook.decode l.val) fuel c := by
  apply run_search
  intro i raw
  rw [WidthAction.reply_wots,Nat.mod_eq_of_lt (lt_trans l.isLt (by decide : D_LAYERS < 16)),decode_wots]

theorem run_search_mdig (r : BitVec 128) (msg : Message) (fuel c : Nat) :
    run (searchLoop (fun i => wireHMsg i r msg) decodeHMsg fuel c) =
      searchLoop (fun i => wireHMsg i r msg) decodeHMsg fuel c := by
  apply run_search
  intro i raw
  rw [WidthAction.reply_other wots (by rw [queryTag_wireHMsg]; decide) (by rw [queryTag_wireHMsg]; decide)]

end ShrincsGolfCandidate.Bgs4.WidthProjected
