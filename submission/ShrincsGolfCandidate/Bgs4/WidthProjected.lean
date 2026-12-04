import ShrincsGolfCandidate.Bgs4.WidthOverlay
import ShrincsGolfCandidate.Bgs4.WidthBook

namespace ShrincsGolfCandidate.Bgs4.WidthProjected
open ShrincsGolf OracleComp OracleSpec
open Wire Codebook Scheme Security.Circuit

/-- The native rejected-word sentinel replaces just the low 128 bits. -/
def reject (raw : BitVec 256) : BitVec 256 := raw.extractLsb' 128 128 ++ (BitVec.allOnes 128)

theorem decode_reject (l : Nat) (raw : BitVec 256) : decodeWots l (reject raw) = none := by
  have lo : (reject raw).extractLsb' 0 64 = (BitVec.allOnes 64) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [reject,BitVec.getLsbD_extractLsb',BitVec.getLsbD_append,BitVec.getLsbD_allOnes,Nat.zero_add,hi,show i < 128 by omega,decide_true, Bool.true_and,if_true]
  have bound : htW l ^ htL0 l ≤ (BitVec.allOnes 64).toNat := by
    match l with
    | 0 | 1 | 2 => decide
    | n + 3 => simp only [htW,htL0,htL]; decide
  unfold decodeWots
  rw [if_neg (fun h => (not_lt_of_ge bound) (lo ▸ h.1))]

def wots (l : Nat) (raw : BitVec 256) : BitVec 256 :=
  if WidthBook.minima l ≤ WidthBook.narrowCount l (extractWotsDigit l raw) then raw else reject raw

theorem decode_wots (l : Nat) (raw : BitVec 256) :
    decodeWots l (wots l raw) = WidthBook.decode l raw := by
  have deq : decodeWots l raw = none ∨ decodeWots l raw = some (extractWotsDigit l raw) := by
    unfold decodeWots
    split
    · dsimp only; split <;> simp
    · simp
  by_cases hc : WidthBook.minima l ≤ WidthBook.narrowCount l (extractWotsDigit l raw)
  · rw [wots,if_pos hc,WidthBook.decode]
    rcases deq with hn | hv
    · rw [hn]; rfl
    · rw [hv]; simp [Option.filter,hc]
  · rw [wots,if_neg hc,decode_reject,WidthBook.decode]
    rcases deq with hn | hv
    · rw [hn]; rfl
    · rw [hv]; simp [Option.filter,hc]

abbrev hash := WidthAction.hash wots
abbrev run {α : Type} (p : OracleComp HashSpec α) := WidthAction.run wots p
abbrev values := WidthAction.values
abbrev overlay := WidthAction.overlay

def keygen (sk : SecretKey) := run (keygenIdeal sk)
def sign (input : SecretKey × Message) := run (signIdeal input)
def verify (input : Message × PublicKey × Bytes S_BYTES) := run (verifyIdeal input)

theorem keygen_blocks (h : Hash) (sk : SecretKey) : compBlocks h (keygen sk) = 388607 := by
  rw [keygen,WidthAction.blocks_run,compBlocks_keygenIdeal]
  rfl

theorem verify_blocks (h : Hash) (input : Message × PublicKey × Bytes S_BYTES) :
    compBlocks h (verify input) ≤ 2441 := by
  rw [verify,WidthAction.blocks_run]
  exact compBlocks_verifyIdeal_le _ _

theorem honest_correct (h : Hash) (sk : SecretKey) (msg : Message) (pk : PublicKey) (sig : Bytes S_BYTES)
    (hkg : evalWithAnswerFn h (keygen sk) = some pk)
    (hsg : evalWithAnswerFn h (sign (sk,msg)) = some sig) :
    evalWithAnswerFn h (verify (msg,pk,sig)) = some () := by
  simp only [keygen,sign,verify,WidthAction.eval_run] at hkg hsg ⊢
  exact Scheme.honest_correct _ _ _ _ _ hkg hsg

theorem honest_keygen (base : Hash) (sk : SecretKey) (v : CircuitVals) :
    evalWithAnswerFn (overlay base (skSeedOf sk) v) (keygen sk) = some (nodeLo (v.nv topRootSite)) :=
  WidthAction.honest_keygen wots base sk v

theorem decode_hash_wots (h : Hash) (l : Fin D_LAYERS) (tr lf c : Nat) (nd : Node) :
    decodeWots l.val (hash h (wireHWots l.val tr lf c nd)) =
      WidthBook.decode l.val (h (wireHWots l.val tr lf c nd)) := by
  have hl : l.val < 16 := lt_trans l.isLt (by decide)
  rw [hash,WidthAction.hash,WidthAction.reply_wots,Nat.mod_eq_of_lt hl,decode_wots]

theorem hash_mdig (h : Hash) (c : Nat) (r : BitVec 128) (m : Message) :
    hash h (wireHMsg c r m) = h (wireHMsg c r m) :=
  WidthAction.reply_other wots (by rw [queryTag_wireHMsg]; decide) (by rw [queryTag_wireHMsg]; decide) _

theorem hash_prfmsg (h : Hash) (r : BitVec 128) (m : Message) :
    hash h (wirePrfMsg r m) = h (wirePrfMsg r m) :=
  WidthAction.reply_other wots (by rw [queryTag_wirePrfMsg]; decide) (by rw [queryTag_wirePrfMsg]; decide) _

theorem eval_search {α : Type} (h1 h2 : Hash) (mk : Nat → Query)
    (d1 d2 : BitVec 256 → Option α) (hd : ∀ c, d1 (h1 (mk c)) = d2 (h2 (mk c)))
    (fuel c : Nat) :
    evalWithAnswerFn h1 (searchLoop mk d1 fuel c) = evalWithAnswerFn h2 (searchLoop mk d2 fuel c) := by
  induction fuel generalizing c with
  | zero => rfl
  | succ n ih =>
    simp only [searchLoop,evalWithAnswerFn_bind,evalWithAnswerFn_hQuery,hd]
    cases d2 (h2 (mk c)) <;> first | rfl | exact ih _

theorem eval_search_wots (h : Hash) (l : Fin D_LAYERS) (tr lf : Nat) (nd : Node) (fuel c : Nat) :
    evalWithAnswerFn (hash h) (searchLoop (fun i => wireHWots l.val tr lf i nd) (decodeWots l.val) fuel c)
    = evalWithAnswerFn h (searchLoop (fun i => wireHWots l.val tr lf i nd) (WidthBook.decode l.val) fuel c) :=
  eval_search _ _ _ _ _ (fun i => decode_hash_wots h l tr lf i nd) _ _

theorem eval_search_mdig (h : Hash) (r : BitVec 128) (m : Message) (fuel c : Nat) :
    evalWithAnswerFn (hash h) (searchLoop (fun i => wireHMsg i r m) decodeHMsg fuel c)
    = evalWithAnswerFn h (searchLoop (fun i => wireHMsg i r m) decodeHMsg fuel c) :=
  eval_search _ _ _ _ _ (fun i => congrArg decodeHMsg (hash_mdig h i r m)) _ _

end ShrincsGolfCandidate.Bgs4.WidthProjected
