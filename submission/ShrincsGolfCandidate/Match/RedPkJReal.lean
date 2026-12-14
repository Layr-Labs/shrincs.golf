import ShrincsGolfCandidate.Match.RedPkJProj
import ShrincsGolfCandidate.Match.RedPkJFail

/-! The digest player sees only the initial salts, the digest table
and its fibers. Its signer can be reconstructed from these data. -/

namespace ShrincsGolfCandidate.S2769.Red.PkJ
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open S2769 S2769.Scheme S2769.Red S2769.SaltCore
open S2769.Security (alive)
open S2795.Security.Proj (Tape TS)
open S2795.Wire (wireHMsg)
open Bgs4.Ext2899.R97
open scoped ENNReal
noncomputable section

def signSalt (w : Plant) (raw : CtrTab) (r0 : Message → Salt) (H : Hash) : J4.Signer :=
  fun st m =>
    let r := toR (r0 m)
    signDone w raw st m
      ((firstV (fun i => dK w raw (H (wireHMsg (widen (rAtM r i)) m))) M_FTS 0).map
        fun y => (rAtM r y.1, y.2))

theorem signSalt_eq (w : Plant) (pm : MsgTab) (raw : CtrTab) (H : Hash) :
    signSalt w raw (r0Of pm) H = signV w pm raw H := by
  funext st m
  unfold signSalt r0Of
  rw [toR_ofR]
  rfl

def env (w : Plant) (raw : CtrTab) (fib : FibTab) (tp : Tape) : J7.Env where
  w := w
  raw := raw
  fib := fib
  tp := tp
  P := decPrm (dK w raw)
  fails := failsOf (wordsOf w.vals w.sr raw)
  key := isKey_decKey (fun _ => Nat.mod_lt _ (by decide)) fun _ => mem_alive
  skip := by
    intro s
    simp only [otherStep, decPrm, pure_bind, Bool.or_false]
  tabs := SR (dK w raw)
  absorbs := absorbs_SR _
  oracle g z := mergeH g fib z.T
  sign g z := signSalt w raw z.r0 (mergeH g fib z.T)

def penv (adv : Adversary Sizes69) : ProbComp J7.Env := do
  let w ← $ᵗ Plant
  let raw ← $ᵗ CtrTab
  let fib ← SF (dK w raw)
  let tp ← TS (cb (prog adv w))
  return env w raw fib tp

theorem failLaw_penv (adv : Adversary Sizes69) : Security.FailLaw (penv adv) J7.Env.fails := by
  have h := FailLaw.next (τ := fun x : Plant × CtrTab =>
      SF (dK x.1 x.2) >>= fun fib => TS (cb (prog adv x.1)) >>= fun tp =>
        pure (env x.1 x.2 fib tp)) (fails := J7.Env.fails) failLaw_raw fun x e he => by
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at he
    obtain ⟨fib, -, tp, -, rfl⟩ := he
    rfl
  simp only [bind_assoc, pure_bind] at h
  exact h

theorem real_link (w : Plant) (pm : MsgTab) (raw : CtrTab) {fib : FibTab}
    (hf : fib ∈ support (SF (dK w raw))) (g : Hash) {T : DigTab}
    (hT : T ∈ support (ST (dK w raw))) (Gd : Salt × Message → GoodDigest) :
    J4.Link openAns w raw fib (decPrm (dK w raw)) ⟨r0Of pm,T,Gd⟩ g (mergeH g fib T)
      (signV w pm raw (mergeH g fib T)) (J w pm raw T) := by
  have hc : ∀ r m, dK w raw (mergeH g fib T (wireHMsg (widen r) m)) = T (ofR r,m) :=
    fun r m => by rw [mergeH_hMsg]; exact dec_fib _ hf hT r m
  refine ⟨fun _ _ => ⟨_,rfl⟩, J.empty, fun j => j.win, fun j => j.sd,
    fun _ h => mergeH_other _ _ _ h, ?_, by intro st c j q r m h; exact openAns_hMsg h, ?_,
    fun j m => J.sign hc j m⟩
  · intro st c j xs
    exact ⟨j.tinv,j.msgs,j.signed,j.sigs⟩
  · intro st c j q r m h
    obtain rfl := wireHMsg_of_hMsgFrameM h
    obtain ⟨a,b⟩ := j.hash r m _ (hc r m)
    exact ⟨(mergeH_hMsg g fib T r m).trans
      (congrArg (fun o => fib ((r,m),o)) a.symm),b⟩

end
end ShrincsGolfCandidate.S2769.Red.PkJ
