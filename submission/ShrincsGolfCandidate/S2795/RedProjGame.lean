import ShrincsGolfCandidate.S2795.RedProjRun
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2795.Security
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (Prm Adv Core emptyCore initSt ev_congr_S)
open ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Eager ShrincsGolfCandidate.S2795.Red
open ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Transfer
open ShrincsGolfCandidate.S2795.Budgets (Sizes95 extend tableDraw)
open ShrincsGolfCandidate.S2795.Cost (detGameO)
open scoped ENNReal
namespace Proj
noncomputable def cb {α : Type} : OracleComp FSpec α → ℕ :=
  OracleComp.construct (fun _ => 0) fun q _ next =>
    match q, next with
    | .inl (.inl n), next => max (n + 1) (1 + Finset.univ.sup fun x : Fin (n + 1) => next x)
    | .inl (.inr _), next => Finset.univ.sup fun x : BitVec 256 => next x
    | .inr _, next => Finset.univ.sup fun x : Option (Bytes Sizes95.signature) => next x
def tapeList (K : ℕ) : List (ℕ × ℕ) := (List.range K) ×ˢ (List.range K)
noncomputable def coinLaw (k : ℕ × ℕ) : ProbComp ℕ := (fun x : Fin (k.2 + 1) => x.val) <$> (query (spec := unifSpec) k.2 : ProbComp (Fin (k.2 + 1)))
noncomputable def TS (K : ℕ) : ProbComp Tape := sampleFnD (tapeList K) 0 coinLaw
theorem TS_absorb {K i n : ℕ} (hi : i < K) (hn : n < K) {γ : Type} (k : Tape → ProbComp γ) :
    𝒮[coinLaw (i, n) >>= fun v => TS K >>= fun tp => k (Function.update tp (i, n) v)] = 𝒮[TS K >>= k] :=
  sampleFnD_absorb (tapeList K) (List.nodup_range.product List.nodup_range) 0 coinLaw (i, n) (by unfold tapeList; simp [List.mem_product, hi, hn]) k
theorem coinOf_update (tp : Tape) (i n : ℕ) (x : Fin (n + 1)) : coinOf (Function.update tp (i, n) x.val) i n = x := by
  apply Fin.ext; simp [coinOf, Nat.mod_eq_of_lt x.isLt]
section
variable (w : Plant) (pm : MsgTab) (raw : CtrTab) (H : Hash)
theorem fixed_hash {β : Type} (q : Query) (k : BitVec 256 → OracleComp World β) :
    simulateQ (fixed H) ((liftM (World.query (.inr q)) : OracleComp World (BitVec 256)) >>= k) = simulateQ (fixed H) (k (H q)) := by
  simp only [simulateQ_bind, simulateQ_spec_query]; exact pure_bind _ _
end
noncomputable abbrev prog (adv : Adversary Sizes95) (w : Plant) : OracleComp FSpec Unit := withVerify adv (pkRootOf (w.av topRootSite))
end Proj
end ShrincsGolfCandidate.S2795.Security
