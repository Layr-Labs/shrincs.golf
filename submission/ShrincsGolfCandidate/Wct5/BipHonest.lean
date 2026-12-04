import ShrincsGolfCandidate.Wct5.Scheme

namespace ShrincsGolfCandidate.Wct5.BipHonest
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Wct5
open Scheme Codebook Wire
set_option backward.isDefEq.respectTransparency false

private def digits (v : WotsDigits) (ci : Nat) : Nat :=
  if h : ci < HT_L then (v ⟨ci,h⟩).val else 0

private theorem count_digits (v : WotsDigits) : oddPrefix (digits v) HT_L = wotsOddCount v := by
  unfold oddPrefix wotsOddCount HT_L
  apply Finset.card_bij (fun ci hci => ⟨ci, Finset.mem_range.mp (Finset.mem_filter.mp hci).1⟩)
  · intro ci hci
    have hm := Finset.mem_filter.mp hci
    have hlt : ci < 20 := Finset.mem_range.mp hm.1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simpa [digits,HT_L,hlt] using hm.2
  · intro a _ b _ heq; exact congrArg Fin.val heq
  · intro x hx
    refine ⟨x.val, ?_, Fin.eta x x.isLt⟩
    simp only [Finset.mem_filter, Finset.mem_range, x.isLt, true_and]
    simpa [digits,HT_L,x.isLt] using (Finset.mem_filter.mp hx).2

private theorem checked_zero (l : Nat) (low : l=0 ∨ l=1)
    (a : BitVec 256) (v : WotsDigits) (hi : BitVec HI_BITS)
    (ok : decodeWots l a = some v)
    (checked : checkHiZero hi (htChainHiBase l) (oddPrefix (digits v) HT_L) (htHiCap l) = true) :
    hi.getLsbD (htChainHiBase l+11) = false := by
  obtain ⟨_, _, _, sum, cap⟩ := (decodeWots_some_iff l a v).mp ok
  have par := wotsOddCount_mod_two v
  rw [sum] at par
  rw [count_digits] at checked
  apply (checkHiZero_iff ..).mp checked 11
  · unfold WOTS_MAX_OC at cap
    rcases low with rfl|rfl <;> norm_num [htV] at par <;> omega
  · rcases low with rfl|rfl <;> decide

private theorem path_zero (h : Hash) (p : ParsedSig) (t : Nat) (low : t=0 ∨ t=1)
    (n : Nat) (hn : n ≤ D_LAYERS) (ht : D_LAYERS-n ≤ t) (pos : Nat) (root ans : BitVec 256)
    (hit : evalWithAnswerFn h (verifyHtLoop p.nodeLo p.hiBits p.ctrsHt n pos root) = some ans) :
    p.hiBits.getLsbD (htChainHiBase t+11) = false := by
  induction n generalizing pos root with
  | zero =>
    unfold D_LAYERS at ht
    omega
  | succ n ih =>
    rw [verifyHtLoop,evalWithAnswerFn_bind,evalWithAnswerFn_hQuery] at hit
    let l := D_LAYERS-(n+1)
    let q := wireHWots l (pos / 2 ^ htHeight l) (pos % 2 ^ htHeight l)
      (p.ctrsHt ⟨l,by dsimp [l]; unfold D_LAYERS; omega⟩).toNat root
    cases rule : decodeWots l (h q) with
    | none => simp [l, q] at rule; rw [rule] at hit; simp [evalWithAnswerFn_pure] at hit
    | some v =>
      change decodeWots (D_LAYERS-(n+1)) _ = some v at rule
      rw [rule] at hit
      dsimp only at hit
      split_ifs at hit with checked
      · by_cases here : l=t
        · subst t
          exact checked_zero l low _ v _ rule checked
        · rw [evalWithAnswerFn_bind] at hit
          exact ih (by omega) (by dsimp only [l] at here; omega) _ _ hit
      · simp [evalWithAnswerFn_pure] at hit

theorem accepted_zero (h : Hash) (msg : Message) (pk : PublicKey) (raw : Bytes S_BYTES)
    (p : ParsedSig) (dec : decodeSig raw = some p)
    (accepted : evalWithAnswerFn h (verifyIdeal (msg,pk,raw)) = some ()) :
    p.hiBits.getLsbD 69 = false ∧ p.hiBits.getLsbD 81 = false := by
  unfold verifyIdeal at accepted
  dsimp only at accepted
  rw [dec] at accepted
  dsimp only at accepted
  rw [evalWithAnswerFn_bind,evalWithAnswerFn_hQuery] at accepted
  cases hm : decodeHMsg (h (wireHMsg p.ctrFts.toNat p.r msg)) with
  | none => rw [hm] at accepted; simp [evalWithAnswerFn_pure] at accepted
  | some x =>
    obtain ⟨pos,coords⟩ := x
    rw [hm] at accepted
    dsimp only at accepted
    rw [evalWithAnswerFn_bind] at accepted
    cases w : evalWithAnswerFn h (verifyWctLoop pos.toNat coords p.nodeLo p.hiBits WCT_K []) with
    | none => rw [w] at accepted; simp [evalWithAnswerFn_pure] at accepted
    | some roots =>
      rw [w] at accepted
      dsimp only at accepted
      rw [evalWithAnswerFn_bind,evalWithAnswerFn_hQuery,evalWithAnswerFn_bind] at accepted
      cases top : evalWithAnswerFn h (verifyHtLoop p.nodeLo p.hiBits p.ctrsHt D_LAYERS pos.toNat (h (wireForestRoot pos.toNat roots))) with
      | none => rw [top] at accepted; simp [evalWithAnswerFn_pure] at accepted
      | some answer =>
        exact ⟨path_zero h p 0 (Or.inl rfl) _ le_rfl (by simp) _ _ _ top,
          path_zero h p 1 (Or.inr rfl) _ le_rfl (by simp) _ _ _ top⟩

end ShrincsGolfCandidate.Wct5.BipHonest
