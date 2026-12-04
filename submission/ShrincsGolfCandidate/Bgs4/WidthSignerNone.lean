import ShrincsGolfCandidate.Bgs4.WidthPublic
namespace ShrincsGolfCandidate.Bgs4.WidthSigner
open ShrincsGolf OracleComp OracleSpec Wire Scheme Codebook
open WidthBudget (signLayers rawPlan)
open WidthPublic (signPlan)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

theorem erase_layers (h : Hash) (sk : BitVec 128) : ∀ n pos root acc flags,
    (evalWithAnswerFn h (signLayers signPlan sk n pos root (acc,flags))).map Prod.fst =
    evalWithAnswerFn h (signLayers rawPlan sk n pos root acc) := by
  intro n
  induction n with
  | zero => intros;rfl
  | succ n ih =>
    intro pos root acc flags
    let l := D_LAYERS-(n+1)
    let tr := pos/2^htHeight l
    let lf := pos%2^htHeight l
    simp only [signLayers,evalWithAnswerFn_bind,show signPlan.decode=WidthBook.decode from rfl,
      show rawPlan.decode=WidthBook.decode from rfl]
    cases z : evalWithAnswerFn h (searchLoop (fun c => wireHWots l tr lf c root) (WidthBook.decode l) (htMaxCtr l) 0) with
    | none => rfl
    | some x =>
      obtain ⟨c,d⟩ := x
      simp only [evalWithAnswerFn_bind]
      let res := evalWithAnswerFn h (rawPlan.tree sk l tr lf d)
      exact ih tr res.1 (rawPlan.add acc l c d res.2.2 res.2.1) (flags++WidthFlags.ht l d)

private theorem fail_of_state (h : Hash) (sk : BitVec 128) (rp : Nat) (r : BitVec 128)
    (f : Nat) (gd : GoodDigest) (root : Node) (acc : WidthBudget.Store) (flags : List Bool)
    (e : (evalWithAnswerFn h (signLayers rawPlan sk D_LAYERS rp root acc)).bind (rawPlan.finish r f gd) = none) :
    (evalWithAnswerFn h (signLayers signPlan sk D_LAYERS rp root (acc,flags))).bind (signPlan.finish r f gd) = none := by
  rw [←erase_layers h sk D_LAYERS rp root acc flags] at e
  cases z : evalWithAnswerFn h (signLayers signPlan sk D_LAYERS rp root (acc,flags)) with
  | none => rfl
  | some a => rw [z] at e;cases e

theorem none_of_raw (h : Hash) (sk : SecretKey) (msg : Message)
    (e : evalWithAnswerFn h (WidthProjected.sign (sk,msg))=none) :
    evalWithAnswerFn h (WidthPublic.sign (sk,msg))=none := by
  rw [WidthBudget.projected_sign_eq] at e
  simp only [WidthPublic.sign,WidthBudget.sign,evalWithAnswerFn_bind,evalWithAnswerFn_hQuery] at e ⊢
  let r := (h (wirePrfMsg (skPrfOf sk) msg)).extractLsb' 0 128
  cases fg : evalWithAnswerFn h (searchLoop (fun c => wireHMsg c r msg) decodeHMsg M_FTS 0) with
  | none => rfl
  | some x =>
    rw [fg] at e
    let z := evalWithAnswerFn h (rawPlan.forest (skSeedOf sk) x.2)
    have fs : evalWithAnswerFn h (signPlan.forest (skSeedOf sk) x.2) = (z.1,z.2,WidthFlags.forest x.2) := by
      simp only [signPlan,evalWithAnswerFn_bind,evalWithAnswerFn_pure];rfl
    cases x with | mk ctr gd =>
      simp only [evalWithAnswerFn_bind,evalWithAnswerFn_pure] at e ⊢
      rw [fs]
      exact fail_of_state h (skSeedOf sk) gd.pos.toNat r ctr gd _ _ (WidthFlags.forest gd) e

#print axioms none_of_raw
end ShrincsGolfCandidate.Bgs4.WidthSigner
